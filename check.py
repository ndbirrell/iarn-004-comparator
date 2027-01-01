"""Stage both sides in a clean directory. The default mode only inspects sources.
Explicit --out requests a fresh Linux comparison via Lake, which may download dependencies.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
mode = p.add_mutually_exclusive_group()
mode.add_argument('--out',type=Path,help='run the external tool and save a NEW report')
mode.add_argument('--inspect',type=Path,help='check a report without running the external tool')
p.add_argument('--negative',action='store_true',help='use the deliberately incorrect 4/6250 claim')
p.add_argument('--paranoid',action='store_true',help='request comparison by multiple kernels')
opt = p.parse_args()

def need(ok,text):
    if not ok:raise SystemExit(text)

def load(path):return path.read_text(encoding='utf-8')
def passed(result):return result.get('judgement')=='success'

need(not(opt.negative and opt.paranoid),'Run the negative control separately.')
if (root/'SHA256.txt').is_file():
    for row in load(root/'SHA256.txt').splitlines():
        if not row:continue
        expected,name=row.split('  ',1)
        path=(root/name).resolve()
        need(path.is_relative_to(root) and sha256(path.read_bytes()).hexdigest()==expected,
             'Unexpected file or digest for '+name)

cfg=json.loads(load(root/'comparator.json'))
need(cfg['challenge_module']=='Challenge' and cfg['solution_module']=='Bridge','Review entry points')
need(cfg['definition_names']==[] and set(cfg['permitted_axioms'])=={'propext','Quot.sound','Classical.choice'},
     'Review the definition or axiom policy')
expect=cfg['theorem_names']
need(len(expect)==len(set(expect))==12,'Review targets')
for f in ('Challenge.lean','Bridge.lean'):
    names=re.findall(r'^theorem (\S+)',load(root/f),re.M)
    need(['Readout.'+n for n in names]==expect,'Review declarations in '+f)
statement=load(root/'Challenge.lean')
need(statement.count('\n  sorry\n')==12,'Check theorem holes')
need(all(x.startswith('Mathlib.') for x in re.findall(r'^import (\S+)',statement,re.M)),
     'Review specification imports')
if opt.negative:
    claim='IsGreatest (levels (11/200) P Q) (3/6250)'
    need(statement.count(claim)==1,'Review negative control')
    statement=statement.replace(claim,claim.replace('3/6250','4/6250'))
print('Staging selection checked for 12 targets. Changed claim:',opt.negative,flush=True)
if opt.inspect:
    obj=json.loads(opt.inspect.read_bytes())
    print('Reading a supplied report only. Its provenance must be checked independently.')
    exit_code=None
else:
    with TemporaryDirectory(prefix='iarn004-') as tmp:
        fresh=Path(tmp)
        for f in ('Bridge.lean','Asymptotics.lean','Separation.lean','Solution.lean','Light.lean',
                 'comparator.json','lean-toolchain','lakefile.toml','lake-manifest.json'):
            shutil.copyfile(root/f,fresh/f)
        (fresh/'Challenge.lean').write_bytes(statement.encode('utf-8'))
        if not opt.out:
            print('Staged 10 files. No external command run.')
            sys.exit(0)
        need(sys.platform=='linux' and os.geteuid()!=0,'Use an unprivileged Linux account.')
        need(not opt.out.exists(),'Choose a new output path')
        need(all(shutil.which(x) for x in ('lake','git','bwrap','env','which')),'Missing comparison tools')
        cmd=['lake','comparator','--json']
        if opt.paranoid:cmd.append('--paranoid')
        env={k:v for k,v in os.environ.items() if not k.startswith(('LEAN_','LAKE_','COMPARATOR_','ELAN_TOOLCHAIN'))}
        ret=subprocess.run(cmd,cwd=fresh,env=env,stdout=subprocess.PIPE)
        with opt.out.open('xb') as out:out.write(ret.stdout)
        need(ret.stdout,'No report returned')
        obj=json.loads(ret.stdout)
        exit_code=ret.returncode

# Use the report format previously used for this series. Unexpected fields
# or stage results require inspection. No external status is inferred here.
detail=obj['report']
need(detail['config']==cfg and obj.get('sandboxed') is True,'Unexpected configuration or sandbox')
for k in ['resolve_dependencies','build_challenge','build_solution','export_challenge','export_solution']:
    need(passed(detail[k]),'Incomplete stage '+k)
cmp=detail['compare_statements']
if opt.negative:
    need(exit_code in (None,1) and obj['judgement']=='failure' and cmp['judgement']=='failure'
         and 'Readout.exact_gap' in json.dumps(cmp),'Expected a statement mismatch at Readout.exact_gap')
    print('Expected mismatch reported at Readout.exact_gap.')
else:
    need(exit_code in (None,0) and obj['judgement']=='accepted','Comparison not accepted')
    need(passed(cmp) and passed(detail['check_axioms']),'Statement or axiom check incomplete')
    ks=detail['kernel_reports']
    need('Lean default' in ks and all(passed(result) for result in ks.values()),'Review kernel results')
    if opt.paranoid:need(len(ks)>=6,'Expected the six kernels in the prior comparison workflow')
    print('Successful kernel checks listed in report:',', '.join(ks))
