"""Exact labelled graph and binary switch arrays from the independent phase sum."""
from pathlib import Path
import json,math,itertools
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap
import numpy as np

C=Path(__file__).resolve().parent
data=json.loads((C/'octahedron.json').read_text())
A=np.array(data['A'])
# The phase script used lexicographic tuples. Here site i has weight 2^i.
D=dict(zip(itertools.product(range(2),repeat=6),data['magnitudes']))
def low(x):
    d=D[tuple((x>>i)&1 for i in range(6))]
    return ((d-1)//4 if d%4==1 else -((d+1)//4))%2
v=21
picked={i for i in range(6) if (v>>i)&1}
tests=[np.array([low(s^x) for s in range(64)]).reshape(8,8) for x in (0,v)]
assert np.all(tests[0]+tests[1]==1) and tests[0].sum()==32
assert np.all(A[:,sorted(picked)].sum(axis=1)==2)
ink='#172f44';teal='#086565';gold='#af4e0c';muted='#475b6c'
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10})
fig=plt.figure(figsize=(9.2,3.34),dpi=200,facecolor='white')
ax=fig.add_axes([.01,.17,.326,.72])
xy={}
for j in range(3):
    a=math.pi/2+2*math.pi*j/3
    xy[2*j]=np.array([math.cos(a),math.sin(a)])
    xy[2*j+1]=-.285*xy[2*j]
cut=0
for i,j in itertools.combinations(range(6),2):
    if not A[i,j]:continue
    hit=(i in picked)!=(j in picked);cut+=hit
    ax.plot(*zip(xy[i],xy[j]),color=gold if hit else '#73909d',
        lw=1.85 if hit else 1.2,ls=(0,(3,1.6)) if hit else '-')
assert cut==6
for i,(x,y) in xy.items():
    ax.scatter([x],[y],s=300,facecolor=ink if i in picked else 'white',edgecolor=ink,lw=1.4,zorder=4)
    ax.text(x,y,str(i),ha='center',va='center',fontsize=10,weight='bold',
            color='white' if i in picked else ink,zorder=5)
ax.set(xlim=(-1.02,1.02),ylim=(-.65,1.15),aspect='equal')
ax.axis('off')
fig.text(.173,.94,'Shift on sites 0, 2, 4',ha='center',color=ink,weight='bold',fontsize=11)
fig.text(.173,.055,'6 cut edges (dashed)',ha='center',color=gold,weight='bold')
for l,X in enumerate(tests):
    mid=.51+.32*l
    a=fig.add_axes([mid-.118,.199,.236,.65])
    a.imshow(X,interpolation='none',vmin=0,vmax=1,cmap=ListedColormap(['#e5eff0',teal]))
    for i,j in itertools.product(range(8),repeat=2):
        a.text(j,i,str(X[i,j]),ha='center',va='center',color='white' if X[i,j] else muted,fontsize=8.8)
    a.set_xticks(range(8));a.set_yticks(range(8))
    a.tick_params(length=0,labelsize=8,pad=3,colors=muted)
    for spine in a.spines.values():spine.set_visible(False)
    fig.text(mid,.94,('Initial low record','After the shift')[l],ha='center',color=ink,weight='bold',fontsize=11)
fig.text(.66,.055,'Switch mask = 8 × row + column',ha='center',color=muted)
fig.savefig(C.parent/'octahedral-cut.png',metadata={'Software':'Matplotlib'})
