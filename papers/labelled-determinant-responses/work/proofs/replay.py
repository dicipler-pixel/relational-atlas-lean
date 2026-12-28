"""From native/lean use lake env python3 ../../replay.py.
Provide an optional NEW output directory to retain the build for inspection.
"""
import os,re,sys,graphlib,subprocess,hashlib,json,tempfile
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
base=Path(__file__).resolve().parent
N=base/'native'; L=N/'lean'; E=base/'extensions'
out=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(tempfile.mkdtemp())
if len(sys.argv)>1:out.mkdir()
assert '4.35.0' in subprocess.check_output(['lean','--version'],text=True)
subprocess.run(['sha256sum','-c','--quiet','SHA256SUMS'],cwd=N,check=True)
print('Build directory',out,flush=True)
D=json.loads((N/'checks/dependencies.json').read_text())
strict=set((N/'checks/new-modules.txt').read_text().splitlines())
native=set(D)
assert len(native)==199 and len(strict)==67
src={n:L/(n.replace('.','/')+'.lean') for n in D}
for p in sorted(E.glob('*.lean')):
    assert p.stem not in src
    src[p.stem]=p
    strict.add(p.stem)
for n,p in src.items():
    txt=p.read_text()
    imports=re.findall(r'^ *(?:(?:public|private|meta) +)*import +(?:all +)?([.\w]+)',txt,re.M)
    if n in native:assert imports==D[n]
    assert all(k in src or k.startswith('Mathlib.') for k in imports)
    body=re.sub(r'/-.*?-/|--[^\n]*','',txt,flags=re.S)
    assert not re.search(r'\b(sorry|admit|axiom|sorryAx|native_decide|unsafe|implemented_by|extern|run_tac|ofReduceBool)\b',body),n
    D[n]=[a for a in imports if a in src]
env={**os.environ,'LEAN_PATH':str(out)+os.pathsep+os.environ.get('LEAN_PATH','')}
def job(n):
    d=L if n in native else E
    rel=src[n].relative_to(d)
    o=out/rel.with_suffix('.olean')
    o.parent.mkdir(exist_ok=True,parents=True)
    cmd=['lean','-j2']+(['-DwarningAsError=true'] if n in strict else [])+[str(rel),'-o',str(o)]
    proc=subprocess.run(cmd,cwd=d,env=env,capture_output=True)
    log=proc.stdout+proc.stderr
    (out/(n+'.log')).write_bytes(log)
    print(n,proc.returncode,hashlib.sha256(src[n].read_bytes()).hexdigest(),flush=True)
    if proc.returncode:print(log.decode(),flush=True);proc.check_returncode()
    if n=='WirtingerCheck':
        ax=[s for s in log.decode().splitlines() if 'depends on axioms:' in s]
        assert len(ax)==35 and all(s.endswith('[propext, Classical.choice, Quot.sound]') for s in ax)
g=graphlib.TopologicalSorter(D);g.prepare()
with ThreadPoolExecutor(max_workers=int(os.getenv('JOBS','2'))) as pool:
    active={}
    while g.is_active():
        for n in g.get_ready():active[pool.submit(job,n)]=n
        for fut in wait(active,return_when=FIRST_COMPLETED)[0]:
            fut.result()
            g.done(active.pop(fut))
(out/'modules.txt').write_text('\n'.join(src)+'\n')
subprocess.run(['lean','-j1',str(base/'audit/Replay.lean')],env=env,cwd=out,check=True)
print('Clean combined replay passed',len(src))
