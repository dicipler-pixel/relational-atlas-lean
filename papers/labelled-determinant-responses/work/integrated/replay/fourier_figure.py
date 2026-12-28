"""Render the calibrated six-row example and the exact catalogue partition."""
from pathlib import Path
import csv,sys,datetime,json,math,cmath
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
from collections import Counter

def make(geometry,archive,out):
    w = json.loads((geometry/'braids.json').read_text())['5_2']
    rows = list(csv.DictReader(archive.open()))
    record, = [e for e in rows if (e['word'],e['i'],e['j'])==('5_2','1','2')]
    assert record['left_context']=='24' and record['right_context']=='0'
    fg,teal,gold,slate='#15384B','#007C74','#C26921','#667E8B'
    plt.rcParams.update({'font.size':10,'font.family':'DejaVu Sans','text.color':fg,'axes.labelcolor':fg,
                         'xtick.color':slate,'ytick.color':slate,'pdf.fonttype':42,'mathtext.fontset':'dejavusans'})
    f,(a,b,c)=plt.subplots(1,3,figsize=(11.6,4.3),gridspec_kw={'width_ratios':[1.2,1.2,1.95]})
    f.subplots_adjust(left=.045,right=.985,top=.83,bottom=.18,wspace=.37)
    top=[('A','Shared background'),('B','Independent backgrounds'),('C','Persistent pairs by word length')]
    for ax,(letter,label) in zip((a,b,c),top):
        ax.set_title(letter+'    '+label,loc='left',fontweight='bold',color=fg,pad=12,fontsize=11)
    z=cmath.exp(-2j*math.pi/6)
    for ax,mask in ((a,0),(b,int(record['left_context']))):
        ax.set_aspect('equal'); ax.set_xlim(-1.52,1.52); ax.set_ylim(-1.85,1.78); ax.axis('off')
        ax.plot([math.cos(t/100) for t in range(630)],[math.sin(t/100) for t in range(630)],c='#C8D6DF',lw=1.2)
        ax.text(0,1.65,'positive rows only',ha='center',color=slate,fontsize=9)
        for i in range(6):
            r=z**i
            ax.plot([0,r.real],[0,r.imag],lw=.8,c='#D2DEE4',zorder=1)
            ax.text(1.26*r.real,1.26*r.imag,str(i+1),ha='center',va='center',fontsize=10)
        F=[]
        for dx,m,c1,label in [(-.012,1|mask,teal,'I'),(.012,2,gold,'II')]:
            sig=[(1 if v>0 else -1)*(-1 if (m>>i)&1 else 1) for i,v in enumerate(w)]
            ps=[i for i,x in enumerate(sig) if x>0]
            roots=[z**i * (1+dx) for i in ps]
            offset=complex(.02*dx,0)
            ax.plot([r.real for r in roots],[r.imag for r in roots],marker='o' if label=='I' else 's',
                    markersize=9 if label=='I' else 5,color=c1,lw=1.9,markeredgecolor='white',
                    markeredgewidth=.7,zorder=4 if label=='I' else 5,ls='-' if label=='I' else '--')
            F.append(sum(s*z**i for i,s in enumerate(sig)))
        assert abs(abs(F[0]-F[1])-(0 if mask else 2))<1.e-12
        text=r'$|F_1^{\rm I}-F_1^{\rm II}|='+('0' if mask else '2')+'$'
        ax.text(0,-1.69,text,ha='center',fontsize=12,color=fg)
    count=Counter((int(e['length']),int(e['robust'])) for e in rows)
    ms=list(range(3,15));k=[count[m,1] for m in ms];j=[count[m,0] for m in ms]
    assert sum(k)==539 and sum(j)==845
    c.spines[['top','right','left']].set_visible(False)
    c.spines['bottom'].set_color('#B3C6CF')
    c.grid(axis='y',lw=.7,c='#D4DFE4');c.set_axisbelow(True)
    c.tick_params(length=0,pad=5,labelsize=9)
    c.bar(ms,k,width=.76,color=teal,label='Identifiable (539)')
    c.bar(ms,j,bottom=k,width=.76,color=gold,label='Ambiguous (845)')
    c.set_xticks(ms);c.set_ylim(0,505);c.set_yticks([0,100,200,300,400,500]); c.set_xlim(2.3,14.7)
    c.legend(loc='upper left',fontsize=8.7,frameon=False)
    c.set_xlabel('Number of braid rows',labelpad=6)
    f.text(.052,.095,'●  I    Switch row 1',color=teal,fontweight='bold',fontsize=10)
    f.text(.269,.095,'▪  II    Switch row 2',color=gold,fontweight='bold',fontsize=10)
    f.savefig(out,metadata={'Creator':'Jeromie Beasley','CreationDate':None,'ModDate':None})
    plt.close(f)
if __name__=='__main__':
    make(*(Path(i) for i in sys.argv[1:]))
