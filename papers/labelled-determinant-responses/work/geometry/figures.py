"""Vector plates calculated from the equations in the geometry sections."""
import csv,json,datetime as dt
from fractions import Fraction
from pathlib import Path
import numpy as np
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon
from check_geometry import walk,V,N,f,collar,rotate
P=Path(__file__).resolve().parent
ink='#18364a';light='#d2e0e6';grey='#597181';jade='#037e79';gold='#bf5019';blue='#365ca3'
mpl.rcParams.update({'pdf.fonttype':42,'font.size':8.4,'axes.edgecolor':light,'axes.linewidth':.8,'axes.labelcolor':ink,'text.color':ink,'xtick.color':grey,'ytick.color':grey,'axes.spines.top':False,'axes.spines.right':False,'axes.titleweight':'bold','axes.titlesize':10,'axes.titlelocation':'left','axes.titlepad':10})
def data(x):
    with (P/x).open() as fp:return list(csv.DictReader(fp))
def save(fig,name):
    fig.savefig(P/(name+'.pdf'),bbox_inches='tight',pad_inches=.06,metadata={'CreationDate':dt.datetime(2026,12,28,tzinfo=dt.timezone.utc),'Author':'Jeromie Beasley, with AI assistance','Title':name})
    plt.close(fig)
def plate1():
    fig=plt.figure(figsize=(7.5,5.4))
    gs=fig.add_gridspec(2,2,width_ratios=[.94,1.22],height_ratios=[1.2,1],wspace=.32,hspace=.56)
    a=fig.add_subplot(gs[0,0]);a.set_title('A   The original shell')
    view=N[26]+N[29];view/=np.linalg.norm(view)
    right=np.cross([0,1,0],view);right/=np.linalg.norm(right)
    M=np.array([right,np.cross(view,right)]).T
    for j in np.argsort(N@view):
        if N[j]@view>0:
            col={26:jade,29:gold}.get(j,plt.cm.Blues(.12+.34*(N[j]@view)))
            a.add_patch(Polygon(.627*V[f[j]]@M,facecolor=col,edgecolor='white',lw=.9))
    for j in [26,29]:
        assert N[j]@view>0
        a.text(*(.627*V[f[j]].mean(0)@M),str(j+1),ha='center',va='center',color='white',weight='bold',fontsize=8)
    a.set_aspect(1);a.set(xlim=(-.77,.77),ylim=(-.72,.72));a.axis('off')
    a=fig.add_subplot(gs[0,1]);a.set_title('B   Same strand, different next entry')
    d=data('seam.csv')
    for face,c in [('27',jade),('30',gold)]:
        t=[r for r in d if r['next_face']==face]
        a.plot([float(Fraction(z['u'])) for z in t],[float(z['distance_approx']) for z in t],c=c,lw=2)
    a.axhline(.02287753160,ls='--',color=grey,lw=.9)
    hist=data('marked_history.csv')
    for k,c,dxy in [('A',jade,(-44,-2)),('B',gold,(8,0))]:
        u=float(Fraction(hist[15]['u_'+k]));hit=walk(u)[2];n,b=N[26],N[29]
        dist=-hit[2][29]/np.linalg.norm(b-b.dot(n)/n.dot(n)*n)
        a.scatter(u,dist,s=34,color=c,edgecolors='white',lw=.6,zorder=6)
        a.annotate(k+' → '+('27' if k=='A' else '30'),(u,dist),xytext=dxy,textcoords='offset points',color=c,weight='bold')
    a.set(xlabel='Current yaw coordinate  tan(θ / 2)',ylabel='In-face distance to edge',xlim=(.229,.264),ylim=(0,.05))
    a.text(.263,.046,'331 placements',ha='right',fontsize=8)
    a=fig.add_subplot(gs[1,:]);a.set_title('C   Ordered contacts from the same starting parameter')
    for j in range(6):
        for i,row in enumerate(hist):
            w1,w2=[r.split()[j] for r in [row['word_A'],row['word_B']]]
            a.add_patch(plt.Rectangle((i-.48,5-j-.44),.96,.87,fc=('#e0eef2' if int(w1)>0 else '#f0f3f4') if w1==w2 else '#fce5d6',ec='none'))
            a.text(i,5-j,(str(int(w1)) if w1==w2 else '27/30').replace('-','−'),ha='center',va='center',fontsize=7,weight='bold' if w1!=w2 else 'normal',color=gold if w1!=w2 else ink)
    a.set(xticks=range(17),yticks=range(6),yticklabels=['exit 6','entry 5','exit 4','entry 3','exit 2','entry 1'],xlim=(-.55,16.55),ylim=(-.6,5.55),xlabel='Frame    ·    positive numbers enter, negative numbers exit')
    a.spines[:].set_visible(False);a.tick_params(length=0)
    save(fig,'edge')
def plate2():
    fig,ax=plt.subplots(2,1,figsize=(7.4,4.3),gridspec_kw={'hspace':.74})
    a=ax[0];a.set_title('A   A hidden turn leaves the same horizontal sections')
    x=np.linspace(.212,.286,2001);v=np.clip(18*x-4,0,1);z=-x+2*v**3*(10-15*v+6*v**2)
    a.fill_between(x,-x,z,color='#e4f3f1')
    a.plot(x,-x,color=ink,lw=1.6);a.plot(x,z,color=jade,lw=2)
    for y in [0,1]:
        r=next(r for r in data('side_hits.csv') if r['curve']=='B' and int(r['level'])==y and int(r['sign'])==1)
        u=float(r['time_approx'])
        a.axhline(y,color=grey,ls=':',lw=.9)
        a.scatter(u,y,color=gold,s=27,zorder=3)
        a.annotate('%0.6f'%u,(u,y),xytext=(6,7) if y==0 else (6,-11),textcoords='offset points',color=gold)
    a.text(.218,.55,'B gains two turns',color=jade);a.text(.274,.15,'A',color=ink)
    a.set(ylabel='Lift (turns)',xlabel='Fraction of period, first ramp',xlim=(.212,.286),ylim=(-.5,1.96))
    a=ax[1];a.set_title('B   At 8% sag, 107 of 256 directions reach the extra wall first')
    d=json.loads((P/'sector/input.json').read_text())['w']
    theta=np.arange(256)*360/256
    a.axvspan(40.54251743299,190.16694438513,color='#e4f3f1')
    a.plot(theta,d['indicator'],'.',color=ink,ms=2.5)
    a.plot(theta,d['fftBack'],color=jade,lw=1.7)
    a.scatter(theta[82],1,c=gold,s=19,zorder=3)
    a.text(theta[82],.59,'115.3125°',ha='center',color=gold)
    a.text(348,.86,'Points   sampled bits\nLine   modes 0 through ±4',ha='right',va='top',color=jade)
    a.set(xlabel='Local azimuth on Inward Eye face 31 (degrees)',ylabel='First-hit indicator',xticks=np.arange(0,361,45),yticks=[0,1],ylim=(-.24,1.24),xlim=(0,360))
    save(fig,'windows')
def plate3():
    fig,ax=plt.subplots(2,2,figsize=(7.45,4.25),gridspec_kw={'hspace':.75,'wspace':.44})
    r=np.linspace(0,1,601)
    for a,t,label in zip(ax[0],[0,1],['A   Before the collar turn','B   After one full turn']):
        a.set_title(label)
        for pole in [1,-1]:
            strand=-1
            x=rotate(collar(r,pole,1,strand),-2*np.pi*t*(1-r))
            a.plot(1+r,x[:,2],c=jade if pole==1 else gold,lw=1.7,ls='-' if pole==1 else '--')
        a.set(ylabel='Outward height',xlabel='Spherical radius',xlim=(1,2),ylim=(-.206,.206),xticks=[1,1.5,2],yticks=[-.15,0,.15])
    a=ax[1,0];a.set_title('C   Same count, different timing')
    for y,col,l,h,s in [(1,jade,1/6,1/3,'+29  −12'),(0,gold,2/3,5/6,'+12  −29')]:
        a.plot([0,1],[y,y],color=light,lw=1)
        a.plot([l,h],[y,y],color=col,lw=9,solid_capstyle='butt');a.text((l+h)/2,y+.23,s,ha='center',color=col,fontsize=8)
    a.set(xlim=(0,1),ylim=(-.35,1.62),xticks=[0,.25,.5,.75,1],yticks=[0,1],yticklabels=['−','+'],xlabel='Row time in the moving reader')
    a=ax[1,1];a.set_title('D   Pairs still tied')
    d=data('marked.csv')
    for j,key in enumerate(['all_power','sign_cycle','slot_cycle',None]):
        count=sum(1-int(row[key]) for row in d) if key else 0
        a.barh(3-j,count,height=.55,color=blue)
        a.text(count+7,3-j,str(count),va='center')
    a.set(xlim=(0,305),yticks=range(4),yticklabels=['Phase kept','Cyclic slots','Cyclic sign','All power'],xlabel='Out of 1,384 pairs',xticks=[0,100,200,300])
    save(fig,'collar')
if __name__=='__main__':plate1();plate2();plate3()
