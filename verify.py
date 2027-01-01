"""IARN-004 local verifier. Python 3.10+, no network or installation.
Run in the pinned Lake environment. This is not the external comparator."""
from pathlib import Path
import argparse, hashlib, json, os, re, shutil, subprocess, tempfile, time

root = Path(__file__).resolve().parent
ap = argparse.ArgumentParser(description=__doc__)
cache = ap.add_mutually_exclusive_group()
cache.add_argument('--reuse-iarn001',action='store_true',
    help='Trust prebuilt Light and Solution from LEAN_PATH')
cache.add_argument('--bridge-only',action='store_true',
    help='Trust prebuilt Light, Solution, Separation and Asymptotics from LEAN_PATH')
ap.add_argument('--out',type=Path,default=root/'local-run',help='log directory')
args = ap.parse_args()
comp = (root/'comparator.json').exists()
out = args.out.resolve()
out.mkdir(parents=True,exist_ok=True)
env = os.environ.copy()
env['LEAN_NUM_THREADS'] = '1'
allowed = {'propext','Classical.choice','Quot.sound'}
base = ['Light','Solution','Separation','Asymptotics','Bridge']
modules = base[4:] if args.bridge_only else base[2:] if args.reuse_iarn001 else base
source_files = [n+'.lean' for n in base+['Audit']]
if comp: source_files += ['Challenge.lean','comparator.json']
files = source_files+['lean-toolchain','lakefile.toml','lake-manifest.json','verify.py']
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def source(f):return (root/f).read_text(encoding='utf8')
def save(f,s):(out/f).write_bytes(s.encode('utf8'))
def require(ok,message):
    if not ok:raise SystemExit(message)
lines = []
def record(s):
    lines.append(s)
    save('verification.txt','\n'.join(lines)+'\n')
    print(s,flush=True)

def run(cmd,log,mode='normal'):
    t=time.monotonic()
    exe=shutil.which(cmd[0])
    require(exe,'Tool unavailable: '+cmd[0])
    ret=subprocess.run([exe,*cmd[1:]],cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    s=ret.stdout.decode('utf8','replace').replace('\r\n','\n')
    save(log,s)
    record(' '.join(cmd)+f' | exit {ret.returncode} | {time.monotonic()-t:.1f} s')
    if mode=='mismatch':
        require(ret.returncode==1 and 'error' in s and 'Readout.exact_gap' in s
                and '4 / 6250' in s and '3 / 6250' in s,'Negative control failed. See '+log)
    elif mode=='challenge':
        require(ret.returncode==0 and s.count('warning:')==12 and s.count('uses '+chr(96)+'sorry'+chr(96))==12,
                'Expected exactly 12 challenge holes. See '+log)
    else:
        require(ret.returncode==0 and not re.search(r'\b(error|warning):',s),'Check failed. See '+log)
    return s

def signatures(s):return re.findall(r'^theorem \S+.*? := by\n',s,re.M|re.S)
def target_names(s):return ['Readout.'+x for x in re.findall(r'^theorem (\S+)',s,re.M)]
def parse_axioms(s,names):
    used={n:{a.strip() for a in axs.split(',')} for n,axs in
          re.findall(r"'(\S+)' depends on axioms:\s*\[([^\]]*)\]",s)}
    for n in re.findall(r"'(\S+)' does not depend on any axioms",s): used[n]=set()
    require(set(used)==set(names),'Audit inventory mismatch: '+str(set(used)^set(names)))
    axs=set().union(*used.values())
    require(axs <= allowed,'Unexpected dependencies: '+str(axs-allowed))
    record(f'Checked {len(used)} public theorem statements. Dependencies: '+', '.join(sorted(axs)))

def comparison_source(negative):
    # Use a new namespace for the challenge's definitions. A proof application
    # must elaborate at each independently stated type with no challenge import.
    text=source('Challenge.lean')
    text='import Bridge\n\n'+text[text.index('set_option autoImplicit'):]
    text=text.replace('namespace Readout','namespace CheckReadout').replace('end Readout','end CheckReadout')
    if negative:
        term='IsGreatest (levels (11/200) P Q) (3/6250)'
        require(text.count(term)==1,'Review negative control')
        text=text.replace(term,term.replace('3/6250','4/6250'))
    args=[' he hc',' he h','','','',' he','',' he','','',' hn',' hn']
    for i,(s,name) in enumerate(zip(signatures(text),targets)):
        text=text.replace(s+'  sorry',s+'  exact '+name+args[i],1)
    require('sorry' not in text,'Unexpected hole in the direct applications')
    return text+'\n'+'\n'.join('#print axioms Check'+n for n in targets)+'\n'

if (root/'SHA256.txt').exists():
    for row in source('SHA256.txt').splitlines():
        if not row:continue
        digest,path=row.split('  ',1)
        p=(root/path).resolve()
        require(p.is_relative_to(root) and sha(p)==digest,'Archive mismatch: '+path)
hashes={f:sha(root/f) for f in files}
for name,digest in hashes.items():lines.append(digest+'  '+name)
record('Modules rebuilt and kernel-replayed: '+', '.join(modules))
record('Trusted project imports: '+(', '.join(m for m in base if m not in modules) or 'none'))
bridge=source('Bridge.lean')
targets=target_names(bridge)
require(len(set(targets))==len(targets)==12,'Expected 12 public bridge targets')
audit_names=re.findall(r'^#print axioms (\S+)',source('Audit.lean'),re.M)
count=sum(len(re.findall(r'^theorem ',source(n+'.lean'),re.M)) for n in base[2:])
require(count==len(set(audit_names))==len(audit_names)==256 and audit_names[-12:]==targets,'Incomplete audit')
for f in [x+'.lean' for x in base+['Audit']]:
    body=re.sub(r'/\-.*?\-/|--[^\n]*',' ',source(f),flags=re.S)
    require(not re.search(r'\b(unsafe|axiom|sorryAx|sorry|admit|native_decide|opaque)\b',body),
            'Inspect '+f)
if comp:
    cfg=json.loads(source('comparator.json'))
    ch=source('Challenge.lean')
    require(cfg['challenge_module']=='Challenge' and cfg['solution_module']=='Bridge','Wrong module names')
    require(cfg['theorem_names']==target_names(ch)==targets and cfg['definition_names']==[],'Wrong targets')
    require(set(cfg['permitted_axioms'])==allowed,'Unexpected comparator axioms')
    imports=re.findall(r'^import (\S+)',ch,re.M)
    require(imports and all(x.startswith('Mathlib.') for x in imports),'Project import in challenge')
    require(signatures(ch)==signatures(bridge) and len(signatures(ch))==12,'Different statement text')
    require(ch.count('\n  sorry\n')==12,'Unexpected challenge hole count')
    definitions=lambda s:s.split('namespace Readout\n',1)[1].split('theorem mean_criterion',1)[0]
    require(definitions(ch)==definitions(bridge),'Differing specifications')
    record('Direct statement and definition text comparison passed.')

with tempfile.TemporaryDirectory(prefix='lean-',dir=out) as td:
    work=Path(td)
    env['LEAN_PATH']=os.pathsep.join([str(work)]+[str(Path(s).resolve())
        for s in env.get('LEAN_PATH','').split(os.pathsep) if s])
    ver=run(['lean','--version'],'version.log').strip()
    require('version 4.37.0,' in ver,ver)
    record(ver)
    flags=['lean','-j1','-DautoImplicit=false']
    if comp:
        shutil.copyfile(root/'Challenge.lean',work/'Challenge.lean')
        run(flags+['Challenge.lean'],'Challenge.log','challenge')
    for m in modules:
        shutil.copyfile(root/(m+'.lean'),work/(m+'.lean'))
        run(flags+['-o',m+'.olean',m+'.lean'],m+'.log')
    shutil.copyfile(root/'Audit.lean',work/'Audit.lean')
    parse_axioms(run(flags+['Audit.lean'],'Audit.log'),audit_names)
    if comp:
        for neg in (False,True):
            n='Mismatch' if neg else 'Applications'
            (work/(n+'.lean')).write_bytes(comparison_source(neg).encode('utf8'))
            stdout=run(flags+[n+'.lean'],n+'.log','mismatch' if neg else 'normal')
            if not neg:parse_axioms(stdout,['Check'+n for n in targets])
        record('Positive applications checked. The deliberate 4/6250 claim was rejected as expected.')
    for m in reversed(modules):
        text=run(['leanchecker','-v',m],m+'-kernel.log')
        require('replaying '+m in text,'No replay marker for '+m)
    require(hashes=={f:sha(root/f) for f in files},'Source changed during verification')
    record('PASS. Local Lean kernel replay with imports trusted at each step. No external certification.')
