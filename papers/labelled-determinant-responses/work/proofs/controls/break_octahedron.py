"""Independent attacks on the exact six-site witness. Bits run from low to high."""
from itertools import combinations,product
from edge_audit import pack
import json

V = range(6)
X = range(64)
E = [(i,j) for i,j in combinations(V,2) if i//2!=j//2]
literal = [pack(c=='1' for c in row) for row in [
    '111010','110110','101110','011110','111001','110101','101101',
    '011101','101011','011011','100111','010111','111111']]
assert len(literal)==len(set(literal))==13
# Check against the literal kernel equations with every nonzero binary vector.
def singular(d):
    return any(all(((v>>i & 1)*(d>>i & 1)+sum(v>>j & 1 for j in V if j//2!=i//2))%2==0
                   for i in V) for v in range(1,64))
assert sorted(literal)==[d for d in X if not singular(d)]
def mag(x):
    a,b,c = [1-((x>>i)&3).bit_count() for i in (0,2,4)]
    return abs(1-4*(a*b+a*c+b*c))
def square(x,diags):
    p=[(x^d).bit_count() for d in diags]
    return sum((1,0,-1,0)[(a-b)%4] for a,b in product(p,repeat=2))
def code(d):
    return (((d if d%4==1 else -d)-1)//4)%4
def mixed(h,x,i,j):
    return (h[x^(1<<i)]+h[x^(1<<j)]-h[x]-h[x^(1<<i)^(1<<j)])%4
expected = [mag(x)**2 for x in X]
assert expected == [square(x,literal) for x in X]
h=[code(mag(x)) for x in X]
# Mixed measurements include every start, context and ordered pair.
def violations(H,flip=False):
    return sum(mixed(H,x^s,i,j)!=((1 if (min(i,j),max(i,j)) in E else 0)*
               (-1)**(((x>>i)^(x>>j)^flip)&1))%4
               for x,s,i,j in product(X,X,V,V) if i!=j and not s&((1<<i)|(1<<j)))
assert violations(h)==0
assert all(h[x^s]==h[x^s^63] for x,s in product(X,X))
omissions={str(d):[x for x in X if square(x,[a for a in literal if a!=d])!=expected[x]]
           for d in literal}
assert all(omissions.values())
assert all((h[s]-h[s^48])%2==0 for s in X)
assert mag(0)==11 and mag(48)==5
assert all(mixed(h,0,1,j)==mixed(h,48,1,j) for j in (2,3))
assert mixed(h,0,1,4)!=mixed(h,48,1,4)
out=dict(diagonals=sorted(literal), omitted_diagonal_bad_starts=omissions,
         wrong_sign_violations=violations(h,True),ordered_mixed_cases=64*30*16,
         raw_floor_code_violations=violations([(mag(x)-1)//4%4 for x in X]),
         no_switch_phase_violations=sum(expected[x^s]!=expected[x] for x,s in product(X,X)),
         global_phase_residue_violations=sum(
             sum((1,0,-1,0)[((x^d).bit_count()+1)%4] for d in literal)**2+
             sum((0,1,0,-1)[((x^d).bit_count()+1)%4] for d in literal)**2!=expected[x] for x in X),
         pair_collision=dict(root=0,starts=[0,48],baselines=[11,5],
                             bad_edges=[[1,2],[1,3]],good_edges=[[1,2],[1,4]]))
print(json.dumps(out,indent=2))
