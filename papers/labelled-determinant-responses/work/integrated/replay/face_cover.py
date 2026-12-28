"""Run with Python 3.11+ and mpmath. All face and depth decisions use intervals."""
from pathlib import Path
import json, hashlib, csv, math, itertools as it
from fractions import Fraction as F
from math import comb
from mpmath import iv
HERE=Path(__file__).resolve().parent
raw=(HERE.parents[1]/'geometry/nest/shape.raw').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='e279d79943f631a8f4fcb1dcf9ebcd8ccdd69623675186213ffa7221314e905d'
geo=json.loads(raw.split(b'=',1)[-1].strip().rstrip(b';'),parse_float=F)
verts=[(z,y,-x) for x,y,z in geo['vertices']]
def plane(face):
 p,b,c=[verts[i] for i in face[:3]]
 a,d,e=(x-y for x,y in zip(b,p))
 f,g,h=(x-y for x,y in zip(c,p))
 n=(d*h-e*g,e*f-a*h,a*g-d*f)
 H=sum(i*j for i,j in zip(n,p))
 return tuple(F(v,H) for v in n)
V=list(map(plane,geo['faces']))
assert len(V)==34 and len(verts)==58
assert all(sum(i*i for i in v)<F(1000001,1000000)**2 for v in V)
iv.dps=45
def rat(x):return iv.mpf(x.numerator)/x.denominator
def val(x):return float(x.mid)
B=[tuple(map(rat,v)) for v in V]
from itertools import combinations
from html import escape
iv.dps=44
def control():
 # Standardized supports for analytic exclusion of faces 8 and 25 on first sweep.
 for idx,ideal in {8:[577,577,-577],25:[-577,-577,577],4:[905,302,-302],21:[-905,-302,302],
  2:[707,707,0],18:[707,-707,0],19:[-707,-707,0],1:[-707,707,0],
  12:[0,707,-707],26:[0,707,707],9:[0,-707,-707],29:[0,-707,707]}.items():
  assert all(abs(v-F(n,1000))<F(1,1000) for v,n in zip(V[idx-1],ideal))
 assert all(V[i-1][0]==0 for i in [9,12,26,29])
 for j in range(8):
  t=(4*j+1)*iv.pi/16;x,y=iv.cos(t),iv.sin(t)
  if x>0 and y<0:assert x<.196 or x>.831
  if x<0 and y>0:assert -x<.196 or -x>.831
 assert 196**2+980**2<1000**2 and 578*196<128*980
 assert 2*(1000**2-831**2)<787**2 and 326*831>277*787
def evaluate(deg):
 # Common Z+90 has been applied before every positive tilt. Negative is independent after undo.
 ang=deg*iv.pi/180
 out=[]
 for j in range(8):
  t=(4*j+1)*iv.pi/16
  d=iv.cos(t),iv.sin(t)*iv.cos(ang),iv.sin(t)*iv.sin(ang)
  scores=[sum(x*y for x,y in zip(row,d)) for row in B]
  k=max(range(34),key=lambda i:val(scores[i]))
  assert all(scores[k]>x for i,x in enumerate(scores) if i!=k)
  sep=min(scores[k]-x for i,x in enumerate(scores) if i!=k)
  assert sep>0
  if val(sep)>.01466:assert sep>iv.mpf("0.01466")
  l=(j-2)%8 if deg>=0 else j
  old=('AB' if l%2==0 else 'BA')+str(l//2)
  new=('BA'+str((l//2-1)%4)) if l%2==0 else 'AB'+str(l//2)
  out.append([k+1,deg,old,new,val(sep),val(scores[k])])
 return out
control()
angles=list(range(0,181,10))+[-45]
allrows={deg:evaluate(deg) for deg in angles}
sets={a:set(x[0] for x in l) for a,l in allrows.items()}
missing=set(range(1,35))-set.union(*(sets[t] for t in angles[:-1]))
assert missing=={8,25} and missing<=sets[-45]
def choose():
 for n in range(5,len(angles)+1):
  valid=[]
  for seq in combinations(angles[:-1],n-1):
   menu=seq+(-45,)
   if len(set.union(*(sets[a] for a in menu)))<34:continue
   sel=[max((row for a in menu for row in allrows[a] if row[0]==f),key=lambda row:row[4]) for f in range(1,35)]
   valid.append((min(r[4] for r in sel),menu,sel))
  if valid:return max(valid),len(valid)
(gap,menu,sel),count=choose()
assert gap>.01466
assert count==40 and menu==(50,70,90,110,150,180,-45)
print('Missing',sorted(missing),'minimum',len(menu),'schedules',count,'selected',menu,'lead',gap)
import matplotlib.pyplot as plt
fig, ax=plt.subplots(figsize=(8.2,4.75))
for i in [8,25]:ax.axvspan(i-.5,i+.5,color="#fbe5c6",lw=0)
for j,theta in enumerate(angles):
    hit=sorted(sets[theta])
    ax.scatter(hit,[j]*len(hit),s=29,c=('#c6581f' if j==19 else '#007975' if theta in menu else '#bacbd6'),marker='s',lw=0)
ax.set(xticks=range(1,35),yticks=range(20),yticklabels=[str(y)+'°' for y in angles],xlim=(.5,34.5),ylim=(19.5,-.5))
ax.set_xlabel('Face reached by the extended bearing',labelpad=9)
ax.set_ylabel('Tilt about the x axis',labelpad=8)
ax.tick_params(length=0,pad=4,labelsize=8,colors='#18394b')
for t in ax.get_yticklabels():
    if t.get_text() in [str(y)+'°' for y in menu]:t.set_color('#007975' if t.get_text()!='-45°' else '#c6581f'); t.set_weight('bold')
for spine in ax.spines.values():spine.set_visible(False)
ax.axhline(18.5, color='#617d92', lw=.7)
fig.tight_layout()
fig.savefig(HERE.parent/'figures/face-cover.pdf',metadata={'CreationDate':None,'ModDate':None})
