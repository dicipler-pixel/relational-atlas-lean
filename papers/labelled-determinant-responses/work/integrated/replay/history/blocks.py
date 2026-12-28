"""Compute the two cycle partitions, including all ordered catalogue splices.

Run python3 blocks.py /path/to/geometry/braids.json. Only the Python standard
library and the adjoining replay/squares.py determinant evaluator are needed.
"""
from collections import defaultdict
from pathlib import Path
from itertools import combinations,product
import json,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from squares import value

def diagrams(w):
    # Each horizontal gap h is split precisely when letter h occurs.
    # A region between occurrences is named by the preceding letter position.
    current={abs(h):i for i,h in enumerate(w)}
    current[0]=-1
    current[max(current)+1]=-2
    graphs=([],[])
    for i,h in enumerate(map(abs,w)):
        graphs[h%2].append((current[h],i))
        graphs[1-h%2].append((current[h-1],current[h+1]))
        current[h]=i
    return graphs

def components(n,links):
    groups=[1<<i for i in range(n)]
    for i,j in links:
        g=groups[i]|groups[j]
        while g:
            k=g&-g
            groups[k.bit_length()-1]=groups[i]|groups[j]
            g-=k
    return set(groups)

def cycles(graph):
    # A spanning forest encoded by integer edge masks from root to vertex.
    def links():
        forest=defaultdict(list)
        for i,(u,v) in enumerate(graph):
            todo=[(u,None,0)]
            while todo:
                a,b,path=todo.pop()
                if a==v:
                    while path:
                        k=path&-path
                        yield (i,k.bit_length()-1)
                        path-=k
                    break
                todo.extend((t,a,path|mask) for t,mask in forest[a] if t!=b)
            else:
                forest[u].append((v,1<<i))
                forest[v].append((u,1<<i))
    return components(len(graph),links())

def response(w):
    d=value(w,0)
    E=[value(w,1<<i) for i in range(len(w))]
    links=[(i,j) for i,j in combinations(range(len(w)),2)
           if value(w,(1<<i)|(1<<j))*d!=E[i]*E[j]]
    blocks=components(len(w),links)
    assert all(cycles(g)==blocks for g in diagrams(w))
    return d,tuple(sorted(x.bit_count() for x in blocks)),len(links)

controls=[
    [1,1,1,2,2,2],
    [1,2,-2,1,1,2,2,2],
    [1,1,1,2,2,2,3]]
assert list(map(response,controls))==[(9,(3,3),6),(9,(8,),19),(9,(1,3,3),6)]
words=list(json.loads(Path(sys.argv[1]).read_text()).values())
rows=[response(w) for w in words]
assert len(words)==249 and all(r[1]==(len(w),) for w,r in zip(words,rows))
assert sum(r[2] for r in rows)==12193
cross=0
for left,right in product(words,repeat=2):
    h=max(map(abs,left))
    w=left+[t+h if t>0 else t-h for t in right]
    mask=(1<<len(left))-1
    want={mask,((1<<len(w))-1)^mask}
    assert all(cycles(g)==want for g in diagrams(w))
    cross+=len(left)*len(right)
assert cross==6651241
print("249 connected, 12193 edges, 62001 two-block splices, 6651241 cross pairs")
h=lambda t:t**4-6*t**3+9*t*t-6*t+1
assert (h(1),h(4),h(5))==(-1,-7,71)
d,e=954010192448243,5560378882949673
assert 2*(e-d)**2-(e+d)**2==3097915926946744
x,y=float(d),float(e)
assert 2*(y-x)*(y-x)==(y+x)*(y+x)
print("Root-bound fallback and binary64 boundary failures confirmed")
