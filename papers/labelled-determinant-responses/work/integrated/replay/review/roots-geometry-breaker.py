"""Independent adversarial checks. Run from the integrated directory with public data folders."""
from itertools import combinations
from collections import Counter
import math,csv,json
from pathlib import Path
import sympy as sy

d=Path('../geometry')
def read(f):
    with f.open() as a:return list(csv.DictReader(a))
V=[tuple(map(int,(r['knot_world_x'],r['knot_world_y'],r['knot_world_z']))) for r in read(d/'angular/faces.csv')]
assert len(set(V))==34
N=[tuple(map(int,(r['native_x'],r['native_y'],r['native_z']))) for r in read(d/'angular/faces.csv')]
H=sy.Matrix([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])
gaps=[sy.Matrix([int(i<=k<j) for k in range(4)]) for i,j in combinations(range(5),2)]
diff=[g-h for g,h in combinations(gaps,2) if min(g-h)<0<max(g-h)]
wall=diff+[g for g in gaps if sum(g)==1]
def prim(x):
    return tuple(t/math.gcd(*x) for t in x)
assert len(diff)==20
assert {prim(c*H.T*w) for w in wall for c in [-1,1]}==set(N)
print("All 34 primitive signed normals from gap differences")
# Exact rank certificates via evaluation in the field mod p with sqrt(2) mapped to 6 mod 17.
p=17
def rank_mod(rows):
    pivots={}
    for row in rows:
        for k in range(len(row)):
            if row[k]%p:
                if k in pivots:
                    row=[(a-row[k]*b)%p for a,b in zip(row,pivots[k])]
                else:
                    pivots[k]=[(a*pow(int(row[k]),-1,p))%p for a in row]
                    break
    return len(pivots)
def mon(r):
    x,y,z=r
    return [int(x**i*y**j*z**(6-i-j)) for i in range(7) for j in range(7-i)]
def P(r):
    x,y,z=r
    return x*z*(x*x-z*z)*(x*x+z*z-10*y*y)
V45=[(x+z,6*y,z-x) for x,y,z in V]
assert not any(P(r)%p for r in V+V45)
print("Sextic rank lower bounds",rank_mod(list(map(mon,V))),rank_mod(list(map(mon,V+V45))))
x,y,z,c,s=sy.symbols('x y z c s')
assert sum(sy.diff(P((x,y,z)),i,2) for i in [x,y,z]).expand()==0
assert V[4]==(-1,-1,-1)
assert sy.rem((P((-c-s,-1,s-c))+32*s*c*(c*c-s*s)).expand(),s*s+c*c-1,s)==0
print("Harmonic Laplacian, 22.5-degree test and yaw sign checked symbolically")
# For every pair reassess geometric test, power, cyclic, phase and ambiguity from signed rows.
w=json.loads((d/'braids.json').read_text())
pairs=read(d/'fox.csv')
ctx={(r['word'],int(r['i'])-1,int(r['j'])-1):r for r in read(Path('replay/fourier_context.csv'))}
def proof(a,i,j):
    k=abs(a[i])
    return a[i]==a[j] and (sum(abs(t)==k for t in a)==2 or any(all(abs(abs(v)-k)!=1 for v in arc) for arc in [a[i+1:j],a[j+1:]+a[:i]]))
def flips(a,b):
    return tuple(t*(-1 if b>>i&1 else 1) for i,t in enumerate(a))
def sign(a):
    return tuple(1 if t>0 else -1 for t in a)
def cyclic(a,b):
    return any(a==b[k:]+b[:k] for k in range(len(a)))
def power(a):
    return [sum(t*a[(k+j)%len(a)] for j,t in enumerate(a)) for k in range(len(a))]
def rem(a):
    return sy.Poly.from_list(list(a)[::-1],x,domain=sy.ZZ).rem(cyclo[len(a)])
cyclo={m:sy.Poly(sy.cyclotomic_poly(m,x),x) for m in range(2,15)}
tot=Counter()
for r in pairs:
    ku=r['word']; a=w[ku]; i,j=int(r['i'])-1,int(r['j'])-1; m=len(a)
    assert proof(a,i,j)==(r['depth']=='tied')
    if r['depth']!='tied': continue
    b,e=flips(a,1<<i),flips(a,1<<j)
    u,v=sign(b),sign(e)
    tot['persistent']+=1
    tot['contexts']+=2**(m-2)
    tot['cyclic generator']+=int(not cyclic(b,e))
    tot['all powers']+=int(power(u)!=power(v))
    tot['first power']+=int(rem(power(u))!=rem(power(v)))
    assert rem(u)!=rem(v)
    z=ctx[ku,i,j]
    robust=all((i-j)%(m//p)==0 for p in sy.factorint(m))
    assert robust==int(z['robust'])
    if robust:tot['independent identifiable']+=1
    else:
        tot['independent ambiguity']+=1
        h,k=int(z['left_context']),int(z['right_context'])
        assert ((h|k)&((1<<i)|(1<<j)))==0
        assert rem(sign(flips(b,h)))==rem(sign(flips(e,k)))
print('Pairs from public supplied determinant data',len(pairs))
print(tot)

