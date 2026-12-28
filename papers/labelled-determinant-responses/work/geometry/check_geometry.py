"""Independent numerical check of certified event words and exact mesh actions."""
import numpy as np, csv,json,math
from fractions import Fraction as F
from pathlib import Path
P=Path(__file__).resolve().parent
G=json.loads((P/'nest/shape.raw').read_text().split('=',1)[1].strip(' ;\n'),parse_float=F)
v=list(map(tuple,G['vertices']))
f=G['faces']
def canonical(a):return min(tuple(a[i:]+a[:i]) for i in range(len(a)))
def action(shift,rev):
    b=[v.index(shift(x,y,z)) for x,y,z in v]
    assert all(b[t]!=t and b[b[t]]==t for t in range(58))
    faces=list(map(canonical,f))
    h=[faces.index(canonical([b[i] for i in (g[::-1] if rev else g)]))for g in f]
    assert all(h[t]!=t and h[h[t]]==t for t in range(34))
    return b,h
b,h=action(lambda x,y,z:(-x,-y,z),False)
assert b[0]==57 and h[:2]==[18,17]
print('Half-turn vertex pairs',len(b)//2,'face pairs',[(i+1,j+1) for i,j in enumerate(h) if i<j])
action(lambda x,y,z:(-x,-y,-z),True)
print('Inversion reverses face cycles')
V=np.array(v,float)[:,[2,1,0]]*[1,1,-1]
N=[]
for face in f:
    a,b,c=V[face[:3]]
    p=np.cross(b-a,c-a)
    N.append(p/(p@a))
N=np.array(N)
def rotor(u):
    c,s=math.cos(2*math.atan(u)),math.sin(2*math.atan(u))
    return np.array([[c,0,s],[0,1,0],[-s,0,c]])
def trefoil(t):
    r=1.32+.78*np.cos(3*t)
    return np.stack([r*np.cos(2*t),-r*np.sin(2*t),.78*np.sin(3*t)],axis=-1)
def walk(u):
    R=rotor(u)
    def evals(t):return (trefoil(t)@R)@N.T-.627
    T=np.linspace(0,2*np.pi,4097)
    inside=evals(T).max(axis=1)<=0
    out=[]
    for j in np.flatnonzero(inside[:-1]!=inside[1:]):
        lo,hi=T[j],T[j+1]
        for _ in range(48):
            t=(lo+hi)/2
            if (evals(t).max()<=0)==inside[j]:lo=t
            else:hi=t
        y=evals((lo+hi)/2)
        out.append((int(y.argmax()+1)*(-1 if inside[j] else 1),(lo+hi)/2,y))
    return out
for row in csv.DictReader((P/'marked_history.csv').open()):
    for k in 'AB':
        results=walk(float(F(row['u_'+k])))
        assert [x[0] for x in results]==list(map(int,row['word_'+k].split()))
        if row['step']=='15':
            a,b=N[26],N[29]
            d=-results[2][2][29]/np.linalg.norm(b-(a@b)/(a@a)*a)
            print('Run',k,'distance at frame 15',round(float(d),11))
            assert (d>.02287753160)==(k=='A')
print('Direct numerical agreement on 34 trefoil frames, 204 ordered hits.')
# The two patch frames are opposite. The same ambient rotation acts on both.
def collar(r,pole,sign,strand):
    c=np.array([pole,0,0]);e=np.array([0,pole,0]);z=np.array([0,0,1])
    th=-pole*sign*np.pi*r
    return (1+r[:,None])*(np.cos(.1)*c+strand*np.sin(.1)*(np.cos(th)[:,None]*e+np.sin(th)[:,None]*z))
def rotate(x,d):
    a,b=np.cos(d),np.sin(d)
    return np.c_[x[:,0],a*x[:,1]-b*x[:,2],a*x[:,2]+b*x[:,1]]
for sign in [-1,1]:
    r=np.linspace(0,1,1001)
    for pole in [-1,1]:
        for strand in [-1,1]:
            x=collar(r,pole,sign,strand)
            assert np.min(np.diff(np.linalg.norm(x[:,:2],axis=1)))>0
            assert np.all(-strand*np.diff(np.unwrap(np.arctan2(x[:,1],x[:,0])))>0)
            assert np.sign(x[500,2])==-pole*sign*strand
            d=-2*np.pi*sign*(1-r)
            target=collar(r,pole,-sign,strand)
            assert np.max(abs(rotate(x,d)-target))<2e-15
            if pole==-1:assert np.max(abs(rotate(x,pole*d)-target))>.1
print('Both signs, poles and strands tested. Independent local-axis control rejected.')
