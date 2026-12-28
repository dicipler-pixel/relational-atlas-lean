"""Find fixed-word reduction paths from scratch and independently exclude lower costs.
Supply geometry/braids.json. No private inputs, no installation.
"""
from collections import Counter,deque,defaultdict
from pathlib import Path
from itertools import combinations
from math import comb
import json,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from squares import value

def sign(a):return 1 if a>0 else -1
def cycle(w,i):return w[i:]+w[:i]
def normal(w):return min((cycle(w,i) for i in range(len(w))),default=())

def moves(w):
    top=max(map(abs,w))
    counts=Counter(map(abs,w))
    for i in range(len(w)):
        r=cycle(w,i)
        a=r[0]
        if abs(a) in (1,top) and counts[abs(a)]==1:
            u=r[1:]
            if abs(a)==1:u=tuple(k-sign(k) for k in u)
            yield i,"end",normal(u)
        if len(w)<2:continue
        b=r[1]
        if a==-b:yield i,"cancel",normal(r[2:])
        if abs(abs(a)-abs(b))>1:yield i,"commute",normal((b,a)+r[2:])
        if len(w)<3:continue
        c=r[2]
        if abs(c)==abs(a) and abs(abs(a)-abs(b))==1 and (a*b>0 or b*c>0):
            tri=sign(c)*abs(b),sign(b)*abs(a),sign(a)*abs(b)
            yield i,"braid",normal(tri+r[3:])

def solve(w,limit):
    w=normal(w)
    seen={w:None}
    todo=deque([w])
    while todo and () not in seen and len(seen)<limit:
        x=todo.popleft()
        for i,op,y in moves(x):
            if y in seen:continue
            seen[y]=(x,i,op)
            if len(y)<len(x):todo.appendleft(y)
            else:todo.append(y)
    if () not in seen:return
    path=[]
    x=()
    while x!=w:
        x,i,op=seen[x]
        path.append((i,op))
    path.reverse()
    for i,op in path:
        w,=[u for j,m,u in moves(w) if (j,m)==(i,op)]
    assert w==()
    return path

def jones(w):
    # Each smoothing produces a 2-regular graph with cap pairs at selected sites.
    n=max(map(abs,w))+1
    writhe=sum(map(sign,w))
    result=Counter()
    for mask in range(1<<len(w)):
        # Walk closed components via a seam between each pair of letters.
        links=defaultdict(list)
        exp=-2*writhe
        for i,a in enumerate(w):
            k=abs(a)
            j=(i+1)%len(w)
            for lane in range(n):
                if lane in (k-1,k) and mask>>i&1:
                    if lane==k-1:exp-=2*sign(a)
                    u=(i,k-1) if lane==k-1 else (j,k-1)
                    v=(i,k) if lane==k-1 else (j,k)
                else:u,v=(i,lane),(j,lane)
                links[u].append(v)
                links[v].append(u)
        loops=-1
        while links:
            loops+=1
            stack=[next(iter(links))]
            while stack:stack.extend(links.pop(stack.pop(),()))
        for k in range(loops+1):
            result[exp+4*k-2*loops]+=(-1)**((writhe+loops)%2)*comb(loops,k)
    return {k:int(v) for k,v in result.items() if v}

def classify(w):
    lower=[]
    for k in range(1+len(w)):
        refused=[]
        for pos in combinations(range(len(w)),k):
            if value(w,sum(1<<i for i in pos))!=1:continue
            u=tuple((-1 if i in pos else 1)*a for i,a in enumerate(w))
            path=solve(u,2500)
            if path:return k,dict(changes=pos,route=path,smaller=lower,retries=[p for p,_ in refused])
            refused.append((pos,u))
        for pos,u in refused:
            path=solve(u,55000)
            if path:return k,dict(changes=pos,route=path,smaller=lower,retries=[p for p,_ in refused])
            q=jones(u)
            assert q!={0:1},(w,pos)
            lower.append((pos,q))
    raise ValueError(w)

rows={}
costs=Counter()
total=0
for label,w in json.loads(Path(sys.argv[1]).read_text()).items():
    k,record=classify(w)
    total+=sum(comb(len(w),s) for s in range(k))
    rows[label]=record
    costs[k]+=1
assert total==4563 and sum(len(r['smaller']) for r in rows.values())==11
assert costs=={1:79,2:131,3:35,4:4}
print(json.dumps(rows,sort_keys=True,separators=(",",":")))
