"""Rebuild the four-site closure figure from the equations in regular.tex."""
import datetime as dt
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.patches import Rectangle
from regular_check import masks

P=Path(__file__).resolve().parent
plt.rcParams.update({"font.family":"DejaVu Sans","font.size":9,"pdf.fonttype":42,
                     "axes.linewidth":.5,"axes.edgecolor":"#97a8b2",
                     "axes.titleweight":"normal","axes.titlesize":10,
                     "text.color":"#162d3c","xtick.color":"#486273","ytick.color":"#486273"})
ink,blue,orange,teal="#162d3c","#215ca3","#b14613","#12736e"
fig=plt.figure(figsize=(6.6,4.7))
c=13/96
x=np.linspace(-.5,.5,1601)
def blend(t):
    u=np.clip(t,0,1)
    return u*u*(3-2*u)
def strands(ax,xc,y,colors,width):
    for z,col in reversed(list(zip(y,colors))):
        ax.plot(xc,z,lw=width+1.8,color="white",clip_on=True)
        ax.plot(xc,z,lw=width,color=col,clip_on=True)
for k,sign in enumerate((1,0,-1)):
    ax=fig.add_axes([.053+.325*k,.585,.257,.36])
    strands(ax,x,[-x,x**3+sign*c*(1-4*x*x),x],[blue,orange,teal],1.6)
    ax.set(aspect="equal",xlim=(-.5,.5),ylim=(-.5,.5))
    ax.set_xticks([-.5,0,.5],["−½","0","½"])
    ax.set_yticks([-.5,0,.5],["−½","0","½"] if k==0 else ["","",""])
    ax.tick_params(length=2,pad=2)
    ax.set_title(["+13/96","0  ·  triple","−13/96"][k],pad=5)
    if k==0:
        for j,(color,yy) in enumerate([(blue,.38),(orange,-.155),(teal,-.39)]):
            ax.text(-.39 if j==1 else -.465,yy,"ABC"[j],color=color,weight="bold",va='center',size=8)
    ax.text(.5,-.20,["AB   AC   BC","AC, AB, BC coincide","BC   AC   AB"][k],
            transform=ax.transAxes,ha="center",size=8.4)
ax=fig.add_axes([.025,.054,.43,.34])
ax.set_title("One-component closure",pad=4)
ax.axis("off")
ax.set(aspect="equal",xlim=(-4.2,5.2),ylim=(-1.25,4.25))
# Paths and the unrounded collars on the c>0 side.
y=x**3+c*(1-4*x*x)*(1-blend(8*(abs(x)-.25)))
strands(ax,x,[-x,y,x],[blue,orange,teal],1.2)
for sg in [-1,1]:
    ax.plot(sg*np.array([.5,9/16,15/16,1]),[.5,9/16,1,1],color=blue if sg<0 else teal,lw=1.2)
    ax.plot(sg*np.array([.5,9/16,15/16,1]),sg*np.array([.125,11/64,0,0]),color=orange,lw=1.2)
    ax.plot(sg*np.array([.5,9/16,15/16,1]),[-.5,-9/16,-1,-1],color=teal if sg<0 else blue,lw=1.2)
t=np.linspace(0,1,301)
strands(ax,t+1,[1-blend(t),blend(t),-np.ones_like(t)],[teal,orange,blue],1.2)

for d in [1,2,3]:
    z=2-d
    ax.plot([2,2+d,2+d,-1-d,-1-d,-1],[z,z,1+d,1+d,z,z],color=ink,lw=1)
ax.annotate("E",xy=(1.5,.5),xytext=(1.83,1.36),arrowprops={'arrowstyle':'-','color':ink,'lw':.6},size=8.3)
ax=fig.add_axes([.49,.053,.495,.35])
ax.set_title("Determinant by switch mask",pad=4)
ax.set(xlim=(-1.3,8.1),ylim=(-.25,5.8))
ax.axis('off')
table=masks()
for offset in (0,8):
    h=5.4-(offset/8)*3
    ax.text(-.25,h,"m",ha="right",va="center",size=8.4)
    for r,lab in enumerate(["+","−"]):
        ax.text(-.25,h-r-.91,lab,weight="bold",ha="right",va="center")
    for j in range(8):
        m=j+offset
        ax.text(j+.5,h,str(m),ha="center",va="center",size=8.7)
        changed=table[m][0]!=table[m][1]
        for r in range(2):
            ax.add_patch(Rectangle((j+.02,h-r-1.36),.96,.9,
                                   fc="#ffe5ce" if changed else "#eaf1f5",ec="none"))
            ax.text(j+.5,h-r-.91,str(table[m][r]),ha="center",va="center",
                    weight="bold" if changed else "normal",color=orange if changed else ink)
fig.savefig(P/'regular.pdf',metadata={"CreationDate":dt.datetime(2026,12,28,tzinfo=dt.timezone.utc),
                                      "Title":"One cubic move and its labelled responses",
                                      "Author":"Jeromie Beasley, with AI assistance"})
