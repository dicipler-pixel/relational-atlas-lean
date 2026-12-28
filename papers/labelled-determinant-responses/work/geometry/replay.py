"""Build outside the checkout. Compare outputs byte for byte on the recorded stack."""
from pathlib import Path
import hashlib, os, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
base=Path(__file__).resolve().parent
steps=[
 [('origin/reconstruct','origin/replay.txt'),('sector/rays','sector/rays.txt'),
  ('sector/sector','sector/proof.txt'),('regular_check','regular_check.txt'),('regular_plot',None)],
 [('instrument/continuous','instrument/replay.txt'),('instrument/middle','instrument/middle.txt'),
  ('instrument/full-turn','instrument/full-turn.txt'),('windows','windows.txt')],
 [('jones','jones.out'),('angular/ranks','angular/receipt.txt'),('angular/halfway','angular/halfway.txt')],
 [('fox','fox.txt')]]
end=[('controls','controls.txt'),('marked','marked.txt'),('crosscheck','crosscheck.txt'),
     ('check_geometry','check_geometry.txt'),('figures',None)]
if not __debug__: raise RuntimeError('Enable assertions')
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(group):
    for script,log in group:
        env={**os.environ,'OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1','PYTHONHASHSEED':'0'}
        proc=subprocess.run([sys.executable,'-B',script+'.py'],cwd=temp,env=env,
                            stdout=subprocess.PIPE,check=True)
        if log:(temp/log).write_bytes(proc.stdout)
        print('ran',script,flush=True)
if __name__=='__main__':
    if (base/'SHA256SUMS').exists():
        for row in (base/'SHA256SUMS').read_text().splitlines():
            sha,p=row.split('  ',1)
            assert digest(base/p)==sha,p
    with tempfile.TemporaryDirectory() as path:
        temp=Path(path)
        for p in [*base.glob('*.py'),*base.glob('*/*.py'),base/'braids.json',
                  base/'nest/shape.raw',base/'sector/archive.json',base/'sector/input.json']:
            dst=temp/p.relative_to(base)
            dst.parent.mkdir(exist_ok=True)
            shutil.copyfile(p,dst)
        with ThreadPoolExecutor(max_workers=3) as pool:list(pool.map(run,steps))
        run(end)
        expected={p.relative_to(base) for p in base.rglob('*') if p.suffix in ('.csv','.txt','.pdf') and p.name!='geometry.pdf'}
        expected.add(Path('jones.out'))
        diffs=[]
        for p in sorted(expected):
            if not (temp/p).exists() or digest(temp/p)!=digest(base/p):
                diffs.append(p)
                print('MISMATCH',p)
                if p.suffix in {'.txt','.out'} and (temp/p).exists():
                    import difflib
                    print('\n'.join(list(difflib.unified_diff((base/p).read_text().splitlines(),
                                                (temp/p).read_text().splitlines()))[:15]))
        assert not diffs,diffs
        print('PASS',len(expected),'rebuilt outputs including all four plates')
