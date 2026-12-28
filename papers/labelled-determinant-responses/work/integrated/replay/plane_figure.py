"""Integral planar dictionary and the measured quarter-turn signs."""
from pathlib import Path
from runpy import run_path
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.patches import Circle
p=Path(__file__).resolve().parent
data=run_path(str(p/'review/tttf.py'))
fig,(a,b)=plt.subplots(1,2,figsize=(8.2,3.6),gridspec_kw={'width_ratios':[1,1.3]})
navy,sea,rust='#16334a','#007778','#c65024'
for j,path in enumerate(data['edges']):
    line=np.array(path)
    a.plot(*line.T,c=navy,lw=1.4,solid_capstyle='round')
    dif=np.diff(line,axis=0)
    k=np.argmax(np.sum(dif**2,axis=1))
    t=line[k]+.51*dif[k]
    a.annotate('',xy=t+.065*dif[k],xytext=t-.065*dif[k],arrowprops={'arrowstyle':'-|>','color':sea,'lw':1.4,'mutation_scale':11})
    v=np.array([-dif[k,1],dif[k,0]],float)
    off=[(0,-.8),(.5,.88),(-.8,0),(.4,.88),(-.66,-.4),(.84,.3),(-.34,-.91),(-.42,.68)][j]
    a.text(*(t+off),str(j),ha='center',va='center',color=sea,fontsize=9)
for i,n in enumerate("XYZW"):
    pt=np.array(data[n])
    a.scatter(*pt,s=27,color=sea if i<3 else rust,zorder=4)
    a.text(*(pt+np.array([(-.88,-.9),(.8,-.5),(.76,.86),(-.5,.96)][i])),n,ha='center',va='center',color=navy,weight='bold')
a.set(xlim=(-2,18),ylim=(-2,18),aspect='equal')
a.set_title('A    Planar edge order',loc='left',color=navy,fontsize=11,weight='bold')
a.axis('off')
for i,(n,r) in enumerate(zip('XYZW',[(0,3,7,2),(1,6,0,5),(4,7,3,6),(2,4,1,5)])):
    u,v=3*(i%2),2.55*(1-i//2)
    c=sea if i<3 else rust
    b.add_patch(Circle((u,v),.81,fc='#eff5f5',ec='#b6c9ce',lw=.7))
    for j,e in enumerate(r):
        dx,dy=np.round([np.cos(j*np.pi/2),np.sin(j*np.pi/2)],5)
        b.text(u+1.01*dx,v+1.01*dy,str(e),color=navy,ha='center',va='center',fontsize=9)
    for dx,dy,col in [(1,0,navy),(0,1 if i<3 else -1,c)]:
        b.annotate('',xy=(u+.82*dx,v+.82*dy),xytext=(u-.82*dx,v-.82*dy),arrowprops={'arrowstyle':'-|>','color':col,'lw':1.7,'mutation_scale':10})
    b.text(u-.96,v+.79,n+(' +' if i<3 else ' −'),color=c,weight='bold',fontsize=10,ha='center')
b.set(xlim=(-1.39,4.33),ylim=(-1.25,3.83),aspect='equal')
b.set_title('B    Turns after straightening',loc='left',color=navy,fontsize=11,weight='bold')
b.axis('off')
fig.tight_layout()
fig.savefig(p.parent/'figures/plane-dictionary.pdf',metadata={'CreationDate':None,'ModDate':None})

