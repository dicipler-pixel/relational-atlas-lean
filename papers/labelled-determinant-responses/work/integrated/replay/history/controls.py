"""Exact tests for the repaired four-site presentation and signed update."""
from itertools import permutations, product
from collections import Counter
import json

L=(0,1,4,2)
R=(3,6,7,5)
V=(1,0,1,1)
labels="xyzw"

def face_count(turn):
    side=[{i} for i in range(16)]
    def glue(l,a,r,b):
        i,j=(2*l+a)%16,(2*r+b)%16
        joined=side[i]|side[j]
        for k in joined:
            side[k]=joined
    for l,r,c in zip(L,R,turn):
        glue(l,c,r+1,c)
        glue(l,1-c,r,c)
        glue(l+1,c,r+1,1-c)
        glue(l+1,1-c,r,1-c)
    return len({min(z) for z in side})

def recover(turn):
    under=[r if v else l for l,r,v in zip(L,R,V)]
    over=[l if v else r for l,r,v in zip(L,R,V)]
    def arc(k):
        return min(range(4),key=lambda i:(k-under[i]-1)%8)
    triples=[]
    for i,(u,o,c,v) in enumerate(zip(under,over,turn,V)):
        a,d=(arc(u),i) if c^v else (i,arc(u))
        triples.append((arc(o),a,d))
    return triples

def equations(H):
    return [labels[b]+labels[a]+"="+labels[d]+labels[b] for b,a,d in H]

def cofactors(H):
    # Coefficients in ascending degree via Leibniz expansion.
    result=[]
    for r,c in product(range(4),repeat=2):
        rows=[triple for i,triple in enumerate(H) if i!=r]
        poly=[0]*4
        for cols in permutations([i for i in range(4) if i!=c]):
            s=(-1)**sum(j<k and cols[j]>cols[k] for j,k in product(range(3), repeat=2))
            factors=[(int(v==b)-int(v==d),int(v==a)-int(v==b)) for (b,a,d),v in zip(rows,cols)]
            for x,y,z in product(range(2),repeat=3):
                poly[x+y+z]+=s*factors[0][x]*factors[1][y]*factors[2][z]
        assert abs(sum(a*(-1)**i for i,a in enumerate(poly)))==5
        if next(a for a in poly if a)<0: poly=[-a for a in poly]
        result.append(tuple(poly))
    return sorted(set(result))

def mul(a,b):
    return tuple(a[i] for i in b)
def inv(a):
    return tuple(a.index(i) for i in range(5))
def checks(H,S):
    return [mul(S[b],S[a])==mul(S[d],S[b]) for b,a,d in H]
def riley(a,b):
    W=mul(mul(inv(a),b),mul(a,inv(b)))
    return W,mul(W,a),mul(b,W)

turns=list(product(range(2),repeat=4))
faces={"".join("FT"[x] for x in turn):face_count(turn) for turn in turns}
assert Counter(faces.values())=={2:4,4:10,6:2}
assert [k for k,v in faces.items() if v==6]==["FFFT","TTTF"]
H=recover(V)
P=recover((1,1,1,0))
assert equations(H)==["zx=yz","wy=zw","xz=wx","yw=xy"]
assert equations(P)==["zx=yz","wz=yw","xz=wx","yx=wy"]
assert cofactors(H)==[(1,-2,2,0)]
assert cofactors(P)==[(0,1,-3,1),(1,-3,1,0)]
S=[(3,1,4,2,0),(4,0,2,1,3),(0,2,3,4,1),(1,4,0,3,2)]
assert all(checks(H,S)) and sum(checks(P,S))==2
W,Wa,bW=riley(S[2],S[3])
assert Wa!=bW
D=[tuple((j-i)%5 for i in range(5)) for j in (0,1,3,2)]
assert all(checks(H,D)) and D[3]!=D[0]
n=f=0
for a,b in product(permutations(range(5)),repeat=2):
    y=mul(mul(inv(b),a),b)
    x=mul(mul(y,b),inv(y))
    if all(checks(H,(x,y,a,b))):
        n+=1
        _,u,v=riley(a,b)
        f+=int(u!=v)
assert (n,f)==(360,120)

def reduce(word):
    stack=[]
    for z in word:
        if stack and stack[-1]==-z: stack.pop()
        else: stack.append(z)
    return tuple(stack)
def opposite(word):
    return tuple(-z for z in word[::-1])
a,b=(1,),(2,)
W=opposite(a)+b+a+opposite(b)
rel=reduce(W+a+opposite(b+W))
y=b+a+opposite(b)
Z=[W+a,y,a,b]
words=[reduce(Z[k]+Z[i]+opposite(Z[k])+opposite(Z[j])) for k,i,j in P]
assert words==[(),(),rel,reduce(y+rel+opposite(y))]

G=((-3,4),(2,-1))
U=((0,1),(1,1),(-1,0))
V2=((0,1),(-1,-1),(0,1))
def changed(mask):
    def entry(i,j):
        return G[i][j]-2*sum(u[i]*v[j] for k,(u,v) in enumerate(zip(U,V2)) if (mask>>k)&1)
    return entry(0,0)*entry(1,1)-entry(0,1)*entry(1,0)
det=[changed(mask) for mask in range(8)]
code=[((1-d*d)//8)%4 for d in det]
third=sum(x*(-1)**(3-i.bit_count()) for i,x in enumerate(code))%4
assert det==[-5,1,-25,-23,-9,-3,-33,-31] and third==2
assert ((1-3**2)//8)%4!=((1-(-1)**2)//8)%4
print(json.dumps(dict(faces=faces,H=equations(H),P=equations(P),H_cofactors=cofactors(H),
    P_cofactors=cofactors(P),W=riley(S[2],S[3])[0],Wa=Wa,bW=bW,H_reps=n,
    H_violations=f,P_reduced_words=words,det=det,code=code,third=third),indent=2))
