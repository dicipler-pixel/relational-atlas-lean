"""Check frozen reader bytes or required release-receipt bookkeeping; never certifies mathematics."""
from pathlib import Path
import argparse,hashlib,json,sys
root=Path(__file__).resolve().parents[1]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
p=argparse.ArgumentParser(); mode=p.add_mutually_exclusive_group(required=True);mode.add_argument('--snapshot',action='store_true');mode.add_argument('--release',action='store_true');a=p.parse_args()
for line in (root/'gate/SNAPSHOT.sha256').read_text().splitlines():
    dig,name=line.split('  ',1);target=root/name
    if not target.is_file() or sha(target)!=dig: print('SNAPSHOT FAIL',name);sys.exit(1)
print('Frozen manuscript, PDF and four figures match all six SHA-256 values.')
if a.release:
    gate=json.loads((root/'gate/RELEASE.json').read_text())
    missing=[]
    for g in gate['required']:
        receipt=g.get('receipt')
        if g['status']!='PASS' or not isinstance(receipt,dict):
            missing.append(g['id']);continue
        f=(root/receipt.get('path','')).resolve()
        if root not in f.parents or not f.is_file() or sha(f)!=receipt.get('sha256') or not receipt.get('checker') or not receipt.get('command') or receipt.get('exit')!=0:
            missing.append(g['id'])
    if missing or gate['state']!='PASS':
        print('RELEASE BLOCKED (required evidence pending):',', '.join(missing) or 'state not PASS');sys.exit(2)
    print('Release evidence bookkeeping populated; independent proof and owner review still required.')
