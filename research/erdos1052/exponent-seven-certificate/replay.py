"""Replay the exponent-seven certificate against pinned sources using a fresh Lean build directory."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess


def digest(path):
    return sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fc", type=Path, help="formal-conjectures checkout with its Mathlib cache")
    parser.add_argument("oma", type=Path, help="open-math-agents checkout containing the parent reductions")
    parser.add_argument("--plan", action="store_true", help="verify all sources and show the build order")
    parser.add_argument("--build", type=Path, help="unused directory for the fresh compilation")
    parser.add_argument("--lake", default="lake", help="Lake executable on PATH or an absolute Lake path")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    fc, oma = args.fc.resolve(), args.oma.resolve()
    data = json.loads((root / "certificate.json").read_text(encoding="utf8"))
    head = subprocess.check_output(["git", "-C", str(fc), "rev-parse", "HEAD"], text=True).strip()
    if head != data["formal_conjectures_commit"]:
        raise ValueError(f"Expected formal-conjectures {data['formal_conjectures_commit']}, got {head}")
    rows = data["build_order"]
    inputs = []
    for row in rows:
        owner = oma if row.get("upstream", False) else root
        path = owner / row["file"]
        if digest(path) != row["sha256_lf"]:
            raise ValueError(f"Different source for {row['name']}: {path}")
        inputs.append(path)
    if args.plan:
        print(f"Verified {len(rows)} inputs; root is {rows[-1]['name']}")
        print(" -> ".join(r["name"] for r in rows))
        return
    build = (args.build or root / ".replay").resolve()
    build.mkdir(parents=True, exist_ok=False)
    sources = build / "sources"
    binaries = build / "lib"
    binaries.mkdir()
    env = dict(os.environ, LEAN_PATH=str(binaries), LEAN_NUM_THREADS="1")
    subprocess.run([args.lake, "build", *data["base_imports"]], cwd=fc, env=env, check=True)
    for idx, (row, src) in enumerate(zip(rows, inputs), 1):
        relative = Path(*row["name"].split("."))
        staged = (sources / relative).with_suffix(".lean")
        binary = (binaries / relative).with_suffix(".olean")
        staged.parent.mkdir(exist_ok=True, parents=True)
        binary.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(src, staged)
        command = [args.lake, "env", "lean", "-R", str(sources), "-j1", "-o", str(binary), str(staged)]
        result = subprocess.run(command, cwd=fc, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, encoding="utf8")
        (build / (row["name"] + ".log")).write_text(result.stdout, encoding="utf8")
        if result.returncode:
            raise RuntimeError(f"{row['name']} failed; see its log in {build}")
        print(f"{idx}/{len(rows)} {row['name']}", flush=True)
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout)
    names = {name for name, _ in reports}
    if names != {"SevenSegments.exhaustive", "OMA.solution"}:
        raise ValueError("The final module did not report both expected theorems")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    if any(not {a.strip() for a in axioms.split(",")}.issubset(allowed) for _, axioms in reports):
        raise ValueError("The final proof reported unexpected axioms")
    print(result.stdout)


if __name__ == "__main__":
    main()
