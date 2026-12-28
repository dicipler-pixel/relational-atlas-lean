"""Exact formula of §6.2 sampled at 800 subintervals per unit, equal axis units."""
import numpy as np
import matplotlib.pyplot as plt
from pathlib import Path
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':9,'axes.linewidth':.5})
f,aa=plt.subplots(1,2,figsize=(7,5.4),facecolor="white")
colors=['#0b4171','#8a9caa','#008576','#a14b24']
u=np.linspace(0,1,801)
c=np.cos(np.pi*u)
for q,ax in zip((3,4),aa):
    for a in (-3,-2,-1,0,1,2,3):ax.axhline(a,c='#e6ebef',lw=.45,zorder=0)
    for a in range(4):ax.axvline(a,c='#e6ebef',lw=.45,zorder=0)
    for j in range(3):
        if j==0:
            D=np.cos(q*np.pi*u);A=-D;B=u*0-3
        else:
            B,L,U=(-2-c,-2+c,0*u+1) if j==1 else (-c,0*u-3,c)
            A,D=(L,U) if q%2==0 else (U,L)
        for k,y in enumerate([B,3+u*0,D,A]):
            ax.plot(j+u,y,lw=1.7,c=colors[k])
    d=u*(1-u)
    for x,y in [(3+d,2-c),(-d,2+c),(3+d,-2+(-1)**q*c),(-d,-2+c)]:
        ax.plot(x,y,c='#32435a',lw=1.5)
    for x,y in [(1.5,-2),(2.5,0)]+[((i+.5)/q,0) for i in range(q)]:
        ax.scatter([x],[y],s=22,c='#181e2b',edgecolors='white',linewidth=.55,zorder=5)
    for x,y,s in [(1.5,-2,'a'),(2.5,0,'b')]:
        ax.text(x+.01,y+.29,s,ha='center',fontsize=10,fontweight='bold')
    ax.annotate('',xy=(1.02,-3),xytext=(.65,-3),arrowprops={'arrowstyle':'->','color':colors[0],'lw':2})
    ax.scatter([0],[-3],s=26,edgecolor='#0b4171',facecolor='white',zorder=4)
    ax.set_aspect('equal');ax.set(xlim=(-.46,3.46),ylim=(-3.29,3.29),xticks=range(4),yticks=[-3,-2,-1,0,1,2,3])
    ax.tick_params(size=0,labelcolor='#5b6c7d')
    ax.spines[:].set_visible(False)
    ax.set_title(f'q = {q}     ·     {q+2} crossings',color='#0b3448',fontsize=11,fontweight='bold')
    ax.set_xlabel('a b '+ ' '.join(map(str,range(q))) + ('  a b  ' if q%2 else '  b a  ') + ' '.join(map(str,reversed(range(q)))),labelpad=9,color='#0b3448',fontfamily='DejaVu Sans Mono')
f.tight_layout(w_pad=2)
f.savefig(Path(__file__).resolve().parents[1]/'regular-plat.png',dpi=230,bbox_inches='tight')

