"""Re-evaluate all original collision rays on the 96 stored inputs, including misses."""
import numpy as np,json,csv
from pathlib import Path
P=Path(__file__).resolve().parent
a=json.loads((P/'archive.json').read_text())
c=json.loads((P/'input.json').read_text())
def interval(z):return np.array([int(bool(z and z[0]<=k<z[1])) for k in range(4)])
W=np.array([interval(l)-interval(r) for l,r in c['wallTerms']])
H=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])/2
Q=W@H
def directions(f,s):
    th=np.arange(256)*np.pi/128
    xy=np.c_[np.cos(th),np.sin(th)]*(.75*f['r'])
    B=np.array(f['B'])
    q=1+xy@B.T
    assert np.min(q)>0
    n=np.array(f['n'])+2*s*f['r']*np.prod(q,axis=1)[:,None]**2*((1/q)@B)@f['A']
    return n/np.linalg.norm(n,axis=1)[:,None]
def times(g,ns):
    with np.errstate(divide='ignore'):
        d=ns@Q.T
        t=np.where(np.abs(d)>1e-12,-(W@g)/d,np.inf)
    return np.where(t>0,t,np.inf)
flat=np.array(c['normals'])
fans=[np.array([directions(f,s) for f in a['faces']]) for s in [.02,.08]]
rows=[]
for index,g in zip(a['index'],a['gaps']):
    BT=times(g,flat)
    baseline=np.unique(np.where(abs(BT-BT.min(axis=1)[:,None])<1e-8)[1])
    row=[index,*g]
    for fan in fans:
        T=times(g,fan)
        hits=T.argmin(-1)
        t=T.min(-1)
        assert t.min()>=BT.min()-1e-10
        unique=(np.partition(T,1,axis=-1)[...,1]-t)>1e-7
        unseen=unique&~np.isin(hits,baseline)
        local=unique&(np.take_along_axis(BT,hits,axis=1)>BT.min(axis=1)[:,None]+1e-8)
        row.extend([int(local.sum()),int(unseen.sum())])
        if unseen.any():
            assert g==[12,5,10,3] and np.unique(np.where(unseen)[0]).tolist()==[30]
            assert baseline.tolist()==c['w']['baseLabels']
            assert unseen[30].astype(int).tolist()==c['w']['indicator']
            assert np.all(hits[unseen]==14)
            j=c['w']['index']
            evt=np.r_[0,np.cumsum(g+t[30,j]*(H@fan[30,j]))]
            assert np.max(abs(evt-c['w']['eventMarks']))<1e-10
            print('FFT sample',j,'event marks',evt)
    rows.append(row)
digits=(np.array(rows)[:,5:]>0).sum(0)
print('rulers, ray count',len(rows),len(rows)*34*256*2)
print('local at 2%, new at 2%, local at 8%, new at 8%',digits)
assert len(rows)==96 and digits.tolist()[1:]==[0,69,1]
with (P/'all96.csv').open('w',newline='') as f:
    out=csv.writer(f)
    out.writerow(['index','g1','g2','g3','g4','2pct_local_rays','2pct_new_rays','8pct_local_rays','8pct_new_rays'])
    out.writerows(rows)
