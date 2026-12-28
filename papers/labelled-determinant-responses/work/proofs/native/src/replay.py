"""From lean/ run lake env python3 ../src/replay.py. No prior project oleans are required."""
from pathlib import Path
import os,re,sys,subprocess,graphlib,concurrent.futures,tempfile,hashlib,json
base=Path(__file__).resolve().parents[1]
root=base/'lean'
if Path.cwd()!=root: sys.exit('Run inside lean/ with lake env python3 ../src/replay.py')
def read(kind):
    return set((base/'checks'/(kind+'-modules.txt')).read_text().splitlines())
new=read('new')
old=read('base')
src={'.'.join(f.relative_to(root).with_suffix('').parts):f.relative_to(root) for f in root.rglob('*.lean')
     if all(not x.startswith('.') for x in f.relative_to(root).parts)}
assert set(src)==new|old and not new & old
required=json.loads((base/'checks/dependencies.json').read_text())
def deps(n):
    names=re.findall(r'^ *(?:(?:public|private|meta) +)*import +(?:all +)?([.\w]+)',src[n].read_text(),re.M)
    assert names==required[n] and all(k in src or k.startswith("Mathlib.") for k in names)
    return [k for k in names if k in src]
def compile_one(n):
    f=src[n]
    o=out/f.with_suffix('.olean')
    o.parent.mkdir(exist_ok=True,parents=True)
    cmd=['lean','-j2']
    if n in new:cmd+=['-DwarningAsError=true']
    cmd+=[str(f),'-o',str(o)]
    v=subprocess.run(cmd,text=True,capture_output=True)
    if v.returncode or n=='WirtingerCheck':print(v.stdout+v.stderr,flush=True)
    if v.returncode:raise RuntimeError('compile failure in '+n)
    if n=='WirtingerCheck':
        runs=[l for l in v.stdout.splitlines() if 'depends on axioms:' in l]
        assert len(runs)==35 and all(l.endswith('[propext, Classical.choice, Quot.sound]') for l in runs)
    print(n,'PASS',flush=True)
graph=graphlib.TopologicalSorter({k:deps(k) for k in src});graph.prepare()
if '--plan' in sys.argv:
    print(len(src),'modules with a consistent dependency graph');sys.exit()
if '4.35.0' not in subprocess.check_output(['lean','--version'],text=True):sys.exit('Requires Lean 4.35.0')
with tempfile.TemporaryDirectory() as temp:
    out=Path(temp)
    os.environ['LEAN_PATH']=str(out)+os.pathsep+os.environ.get('LEAN_PATH','')
    with concurrent.futures.ThreadPoolExecutor(max_workers=int(os.environ.get('JOBS',1))) as pool:
        active={}
        while graph.is_active():
            for i in graph.get_ready():active[pool.submit(compile_one,i)]=i
            done,_=concurrent.futures.wait(active,return_when=concurrent.futures.FIRST_COMPLETED)
            for f in done:
                f.result()
                graph.done(active.pop(f))
    if os.environ.get('KERNEL','1')=='1':
        subprocess.run(['lean','-j1','../src/ProjectCheck.lean'],check=True)
    if os.environ.get('INDIVIDUAL','0')=='1':
        subprocess.run(['leanchecker','-v',*sorted(new)],check=True,env={**os.environ,'LEAN_NUM_THREADS':'1'})
