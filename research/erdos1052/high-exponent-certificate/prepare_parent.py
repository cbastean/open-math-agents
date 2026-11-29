"""Stage the eight public reduction files in a dedicated formal-conjectures checkout."""
import argparse
from pathlib import Path
import re
import subprocess

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--fc',type=Path,required=True)
parser.add_argument('--oma',type=Path,required=True)
args=parser.parse_args()
fc=args.fc.resolve()
oma=args.oma.resolve()
pin='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
oma_commit='d69a3458774843f38d71477dfa0bc52f5a0024b1'
if subprocess.check_output(['git','rev-parse','HEAD'],cwd=fc,text=True).strip()!=pin:
    raise SystemExit('Incorrect formal-conjectures revision')
prefix='Erdos1052.erdos_1052.R1'
part=['','H2.R1','H1.R1','H1.R1','H1.R1','H1.R1','H3.R1','H2.R3']
folder=fc/'OMAReductions'
folder.mkdir(exist_ok=True)
for addition in part:
    if addition: prefix+='.'+addition
    source=subprocess.check_output(['git','show',oma_commit+':reductions/'+prefix+'.lean'],cwd=oma)
    mod='R_'+re.sub(r'[^A-Za-z0-9]','_',prefix)
    filename=folder/(mod+'.lean')
    if filename.exists() and filename.read_bytes()!=source:
        raise SystemExit('An existing reduction differs from the public pin: '+str(filename))
    filename.write_bytes(source)
lakefile=fc/'lakefile.toml'
if 'name = "OMAReductions"' not in lakefile.read_text(encoding='utf8'):
    with lakefile.open('a',encoding='utf8',newline='\n') as f:
        f.write('\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\n')
subprocess.run(['lake','build','OMAReductions.'+mod],cwd=fc,check=True)
