"""Check the unitary-perfect certificate in a pinned formal-conjectures build."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import time

def peak_memory(process):
    if os.name!='nt': return 0
    import ctypes
    from ctypes import wintypes
    class Counters(ctypes.Structure):
        _fields_=[('cb',wintypes.DWORD),('faults',wintypes.DWORD),
                  ('peak',ctypes.c_size_t),('other',ctypes.c_size_t*7)]
    p=Counters()
    p.cb=ctypes.sizeof(p)
    ok=ctypes.windll.psapi.GetProcessMemoryInfo(wintypes.HANDLE(int(process._handle)),ctypes.byref(p),p.cb)
    return p.peak if ok else 0

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--fc',required=True,type=Path,help='pinned formal-conjectures checkout with the merged parent built')
parser.add_argument('--lean',type=Path,help='Lean executable for version 4.33.1; defaults to the checkout toolchain')
parser.add_argument('--packages',type=Path,help='optional matching formal-conjectures checkout containing package caches')
parser.add_argument('--build',type=Path,default=Path('.verified'))
parser.add_argument('--start',help='continue from this module after checking all earlier modules separately')
args=parser.parse_args()
root=Path(__file__).resolve().parent
fc=args.fc.resolve()
build=args.build.resolve()
packages=(args.packages or fc).resolve()
pin='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
actual=subprocess.check_output(['git','rev-parse','HEAD'],cwd=fc,text=True).strip()
if actual!=pin: raise SystemExit(f'Expected formal-conjectures {pin}; found {actual}')
if args.lean:
    lean=args.lean.resolve()
else:
    prefix=subprocess.check_output(['lake','env','lean','--print-prefix'],cwd=fc,text=True).strip()
    lean=Path(prefix)/'bin'/('lean.exe' if os.name=='nt' else 'lean')
version=subprocess.check_output([lean,'--version'],text=True).strip()
if 'version 4.33.1' not in version: raise SystemExit('Unexpected toolchain: '+version)
print(version,flush=True)
paths=[build,fc/'.lake/build/lib/lean',packages/'.lake/build/lib/lean']
manifest=json.loads((packages/'lake-manifest.json').read_text(encoding='utf8'))
paths.extend(packages/'.lake/packages'/p['name']/'.lake/build/lib/lean' for p in manifest['packages'])
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS='1')
names=(root/'modules.txt').read_text().splitlines()
if args.start:
    names=names[names.index(args.start):]
for name in names:
    filename=Path(*name.split('.'))
    obj=(build/filename).with_suffix('.olean')
    obj.parent.mkdir(parents=True,exist_ok=True)
    print(name,flush=True)
    started=time.monotonic()
    # Keep the inherited support lemmas verbatim. The two implicit binder
    # names in their final wrapper are warnings under this mathlib revision.
    options=[] if name=='SearchBase' else ['-DwarningAsError=true']
    peak=0
    with subprocess.Popen([lean,'-j','1',*options,'-o',obj,filename.with_suffix('.lean')],
                          cwd=root,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT) as proc:
        while True:
            try:
                output,_=proc.communicate(timeout=2)
                peak=max(peak,peak_memory(proc))
                break
            except subprocess.TimeoutExpired:
                peak=max(peak,peak_memory(proc))
        print(output,end='',flush=True)
        if proc.returncode: raise SystemExit(proc.returncode)
    if name=='Conclusion':
        expected="'E5HighFamily.no_high_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if expected not in output: raise SystemExit('Expected the final theorem axiom report')
    memory=f', {peak} peak resident bytes' if peak else ''
    print(f'OK {name} ({time.monotonic()-started:.1f}s{memory})',flush=True)
