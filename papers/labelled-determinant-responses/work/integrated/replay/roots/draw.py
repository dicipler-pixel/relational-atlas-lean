"""Numerical visualization. Exact classification is in verify.py."""
from pathlib import Path
from ast import literal_eval
import argparse
import numpy as np
import matplotlib
matplotlib.use("Agg")
from matplotlib import pyplot as plt
from PIL import Image
from verify import source

def plot(folder,dest):
    names=['10_62','11n_76','13n_959']
    rows={k['name']:k for k in source(folder) if k['name'] in names}
    fig,axs=plt.subplots(1,3,figsize=(10,3.58))
    fig.subplots_adjust(bottom=.24,top=.76,left=.08,right=.985,wspace=.36)
    ink="#152d45"; line="#7492a4"; teal="#007767"; rust="#b74018"
    plt.rcParams['font.family']='DejaVu Sans'
    u=np.linspace(-.035,.035,321)
    x=1000*u
    for j,(name,ax) in enumerate(zip(names,axs)):
        a=rows[name]
        V=np.array(literal_eval(a["seifert_matrix"]))
        z=np.exp(1j*np.pi*(1/3+u))
        X=(1-z)[:,None,None]*V
        eig=np.linalg.eigvalsh(X+np.conjugate(X.transpose(0,2,1)))
        nu=[1,2,1][j]
        I=np.flatnonzero(abs(eig[len(u)//2])<1e-10)
        assert len(I)==nu
        take=eig[:,I].copy()
        if nu==2:
            # Join by opposite side of zero at this isolated transverse crossing.
            take[len(u)//2:]=take[len(u)//2:,::-1]
        ax.set_xlim(-35,35)
        ax.set_ylim([(-.002,.0115),(-.094,.094),(-.006,.001)][j])
        ax.axvline(0,color=line,lw=.9,linestyle=(0,(3,3)))
        ax.axhline(0,color=line,lw=1)
        ax.set_xticks([-30,0,30])
        for i in range(nu):
            color=rust if (j==2 or i==1) else teal
            ax.plot(x,take[:,i],lw=2.7,c=color)
        ax.scatter([0],[0],zorder=7,s=48,edgecolors=ink,linewidths=1.7,facecolors='white')
        for spine in ax.spines.values():spine.set_visible(False)
        ax.tick_params(labelsize=10,colors=ink,length=0)
        ax.set_title(name,fontsize=15,loc='left',pad=29,fontweight='bold',color=ink)
        lab=['positive touch','opposed crossings','negative touch'][j]
        ax.text(0,1.05,lab,transform=ax.transAxes,color=ink,fontsize=11.4,ha='left',va='bottom')
        ax.text(1,1.24,[r'$2,1,2$',r'$2,2,2$',r'$2,3,2$'][j],transform=ax.transAxes,color=ink,fontsize=14,ha='right',va='bottom')
        ax.grid(axis='y',color='#dbe5eb',lw=.7,zorder=0);ax.set_axisbelow(True)
    fig.text(.53,.04,r'$1000\,(\theta/\pi-1/3)$',ha='center',fontsize=13,color=ink)
    fig.text(.009,.49,r'$\lambda$',ha='center',va='center',fontsize=13,color=ink)
    fig.savefig(dest,dpi=180,facecolor="white")
    with Image.open(dest) as im:
        pal=im.convert("RGB").quantize(128)
    pal.save(dest,optimize=True)

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument('--subset',type=Path)
    ap.add_argument('--output',type=Path,default=Path("silent-roots.png"))
    args=ap.parse_args()
    plot(args.subset,args.output)

