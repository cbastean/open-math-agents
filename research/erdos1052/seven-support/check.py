"""Run from the pinned Left to Solve Lean project after building its ancestor
OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1:

    python /path/to/seven-support/check.py

Each certificate module runs in a new Lean process to bound peak memory.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

source_dir = Path(__file__).resolve().parent
build_dir = source_dir / ".build"
build_dir.mkdir(exist_ok=True)
environment = os.environ.copy()
query = "import os,shutil,json; print(json.dumps([shutil.which('lean'),os.environ['LEAN_PATH']]))"
compiler, library_path = json.loads(subprocess.check_output(["lake", "env", sys.executable, "-c", query], text=True))
environment["LEAN_PATH"] = os.pathsep.join([str(build_dir), library_path])
checked = set()


def check(module):
    if module in checked:
        return
    source = source_dir / (module + ".lean")
    imports = re.findall(r"^import ([\w.]+)$", source.read_text(encoding="utf-8-sig"), re.M)
    for name in imports:
        if (source_dir / (name + ".lean")).is_file():
            check(name)
    print("Checking", module, flush=True)
    subprocess.run([compiler, "-R", str(source_dir), "-j1", "-M5500",
                    "-DwarningAsError=true", "-o", str(build_dir / (module + ".olean")), str(source)],
                   check=True, env=environment)
    checked.add(module)


if __name__ == "__main__":
    check("SevenMore")
