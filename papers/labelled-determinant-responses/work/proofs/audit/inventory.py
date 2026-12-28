"""Read Inspect.lean output from stdin. From audit/ write sorted declaration tables."""
import sys, re, hashlib
from pathlib import Path
from collections import defaultdict
here=Path(__file__).resolve().parent
root=here.parent
decl=defaultdict(list)
for line in sys.stdin:
    if not line.startswith("ENTRY\t"):continue
    _,module,name,kind,axioms,t=line.rstrip('\n').split('\t',5)
    assert set(re.findall(r"[\w.]+",axioms)) <= {'propext','Classical.choice','Quot.sound'}
    decl[module].append((name,kind,axioms,' '.join(t.split())))
assert set(decl) <= {p.stem for p in (root/'extensions').glob('*.lean')} | set(__import__('json').loads((root/'native/checks/dependencies.json').read_text()))
rows=['module\tfile\tsha256\tconstants\ttheorem_kind\tdeclarations\timports']
header='module\tname\tkind\taxioms\tpretty_type\n'
dest=here/'types'
dest.mkdir(exist_ok=True)
group,number=header,1
for module,arr in sorted(decl.items()):
    f=root/'extensions'/(module+'.lean')
    if not f.exists():f=root/'native/lean'/(module.replace('.','/')+'.lean')
    block=''.join('\t'.join((module,)+z)+'\n' for z in sorted(arr))
    if len((group+block).encode())>85000 and group!=header:
        (dest/f'part-{number:02}.tsv').write_text(group)
        number+=1
        group=header
    group+=block
    imports=re.findall(r'^ *(?:(?:public|private|meta) +)*import +(?:all +)?([.\w]+)',f.read_text(),re.M)
    rows.append('\t'.join([module,str(f.relative_to(root)),hashlib.sha256(f.read_bytes()).hexdigest(),str(len(arr)),str(sum(z[1]=='theorem' for z in arr)),f'types/part-{number:02}.tsv',' '.join(imports)]))
(dest/f'part-{number:02}.tsv').write_text(group)
(here/'modules.tsv').write_text('\n'.join(rows)+'\n')
print('Modules with declarations',len(decl),'constants',sum(map(len,decl.values())))
