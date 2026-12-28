"""Independent row and parity verification for the marked one-switch problem."""
import csv,sys,json,itertools
from collections import Counter,defaultdict
from pathlib import Path
P=Path(sys.argv[1] if len(sys.argv)>1 else '.')
def rows(name):
    with (P/(name+'.csv')).open() as h:
        yield from csv.DictReader(h)
words=json.loads((P/'braids.json').read_text())
verts={r['word']:r for r in rows('classes')}
cov={r['word']:r for r in rows('covers')}
neighbors={k:{i:set([i]) for i in range(len(w))} for k,w in words.items()}
for r in rows('fox'):
    if r['depth']=='tied':
        i,j=int(r['i'])-1,int(r['j'])-1
        adj=neighbors[r['word']]
        adj[i].add(j)
        adj[j].add(i)
counts=Counter()
for k,w in words.items():
    adj=neighbors[k]
    blocks=[]
    for i,links in adj.items():
        assert all(adj[j]==links for j in links)
        if min(links)==i: blocks.append(sorted(links))
    m=len(w)
    assert int(verts[k]['classes'])==len(blocks)
    codes=[int(x,16) for x in verts[k]['parity_masks_hex'].split()]
    t=len(codes)
    r=max(map(len,blocks))
    assert 2**t>=r and (not t or 2**(t-1)<r)
    queries={int(x)-1 for x in cov[k]['row_set'].split()}
    assert len(queries)==m-len(blocks)
    counts.update(words=1,rows=m,blocks=len(blocks),selected=len(queries),bit_tests=t)
    for bits in codes:
        assert 0<bits<2**m
    prefix=sum(1<<i for i,v in enumerate(w) if v>0)
    def measure(S):
        return tuple(bin(S&t).count('1')%2 for t in codes)
    def read(S):
        return tuple((S>>t)&1 for t in queries)
    for B in blocks:
        assert len(set(B)-queries)==1
        for i,j in itertools.combinations(B,2):
            assert w[i]==w[j]
            counts['pairs']+=1
            free=((1<<m)-1)^((1<<i)|(1<<j))
            s=free
            while True:
                a,b=prefix^s^(1<<i),prefix^s^(1<<j)
                assert measure(a)!=measure(b) and read(a)!=read(b)
                counts['contexts']+=1
                if s==0:break
                s=(s-1)&free
print(dict(counts))
assert counts==dict(words=249,rows=2579,blocks=1611,selected=968,bit_tests=414,pairs=1384,contexts=654558)
