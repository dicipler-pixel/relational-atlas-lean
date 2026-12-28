"""Local declaration verifier for the two assertions. Run with the pinned Lean on PATH."""
import hashlib, json, os, pathlib, shutil, subprocess, tempfile
R=pathlib.Path(__file__).resolve().parent
def digest(data):return hashlib.sha256(data).hexdigest()
names=['PairCounts.contrast_change_of_margins','PairCounts.pooled_nonneg_iff']
frozen=(R/'Challenge.lean.in').read_bytes()
assert digest(frozen)=='09b1a99520c1722b5fc86b308e58c6f98060ca74a5d44093f999df6cbf88f51b'
expect=frozen.decode()
for key,name in zip(['FIRST','SECOND'],names):
 expect=expect.replace('@'+key+'@','by exact '+name+' '+('a b c d A B C D hr hs hc' if key=='FIRST' else 'a b c d e f g h x'))
expect=expect.replace('/--','/-')
for key in names:expect+='\n#check @'+key+'\n#print axioms '+key+'\n'
with tempfile.TemporaryDirectory()as wd:
 t=pathlib.Path(wd)
 env=dict(os.environ,LEAN_PATH='.')
 def run(*args,ok=True):
  r=subprocess.run(args,cwd=t,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
  if ok or not r.returncode:print(' '.join(args),r.stdout,flush=True)
  if ok:r.check_returncode()
  else:assert r.returncode!=0 and 'type mismatch' in r.stdout.lower(),r.stdout
  return r.stdout
 assert 'version 4.35.0,' in run('lean','--version')
 shutil.copy(R/'Solution.lean',t)
 print('solution SHA256',digest((t/'Solution.lean').read_bytes()))
 run('lean','-o','Solution.olean','Solution.lean')
 (t/'Challenge.lean').write_text(expect)
 s=run('lean','Challenge.lean')
 assert 'sorry' not in s and 'warning:' not in s
 import re
 deps=re.findall(r'depends on axioms: \[([^\]]*)\]',s)
 assert len(deps)==2 and all(set(x.split(', '))<={'propext','Quot.sound','Classical.choice'} for x in deps)
 for i,(a,b)in enumerate([('4 *','3 *'),('min e h','min e e')]):
  assert expect.count(a)==1
  (t/'False.lean').write_text(expect.replace(a,b))
  run('lean','False.lean',ok=False)
  print('Rejected mutation',i+1)
 run('leanchecker','-v','Solution')
 cfg=dict(export_file_path='proof.ndjson',permitted_axioms=['propext','Quot.sound','Classical.choice'],nat_extension=True,string_extension=True,unpermitted_axiom_hard_error=True)
 (t/'audit.json').write_text(json.dumps(cfg))
 with (t/'proof.ndjson').open('w') as out:
  subprocess.run(['leanexport','Solution','--',*names],stdout=out,cwd=t,env=env,check=True)
 raw=(t/'proof.ndjson').read_bytes()
 assert all(x.split('.')[-1].encode() in raw for x in names)
 print('export',len(raw),'bytes')
 run('nanoda_bin','audit.json')
 print('Local verification complete.')

