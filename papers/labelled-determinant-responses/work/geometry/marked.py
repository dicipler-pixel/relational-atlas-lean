"""Integer/rational tests of a moving 34-face gate on the 249 closed braids."""
import csv,json,itertools,math
from collections import Counter, defaultdict
from fractions import Fraction as F
from pathlib import Path
import sympy as sy
P=Path(__file__).resolve().parent
def read(f):
    with (P/f).open() as src:return list(csv.DictReader(src))
def store(f,items):
    with (P/f).open('w',newline='') as stream:
        w=csv.DictWriter(stream,fieldnames=list(items[0]),lineterminator='\n')
        w.writeheader();w.writerows(items)
def contacts():
    normals={int(r['knot_face']):tuple(int(r['native_'+k]) for k in 'xyz') for r in read('angular/faces.csv')}
    assert len(set(normals.values()))==34
    def at(x,y):
        on=[]
        for k,(a,b,c) in normals.items():
            d=a*x+b*y
            if d<=0:continue
            test=128*d*d-(a*a+b*b+c*c)
            if test>0:return None
            if test==0:on.append(k)
        return tuple(on)
    for h,v,l,u in [(F(1,4),0,F(3,16),F(5,16)),(F(1,8),F(1,2),F(1,6),F(1,3))]:
        assert at(l-F(1,4),(1-v)*l-h)==(29,) and at(u-F(1,4),(1-v)*u-h)==(12,)
        assert at(0,0)==()
        print('h,nu',h,v,'positive interval',l,u,'negative',1-u,1-l)
    assert at(0,-F(1,8))==(9,18,19,29) and at(0,-F(1,4)) is None
    assert {normals[k] for k in (9,12,26,29)}=={(a,b,0) for a in [-1,1] for b in [-1,1]}
    print('grazing contact',at(0,-F(1,8)),'outside',at(0,-F(1,4)))
def switch(w,i):return w[:i]+(-w[i],)+w[i+1:]
def signs(w):return tuple(1 if x>0 else -1 for x in w)
def cyclic(w):return min(w[k:]+w[:k] for k in range(len(w)))
def dihedral(w):return min(cyclic(w),cyclic(w[::-1]))
def corr(w):return tuple(sum(x*y for x,y in zip(w,w[i:]+w[:i])) for i in range(len(w)))
def gauss(w):
    # Follow each whole knot from leftmost slot at the marked seam.
    n=max(map(abs,w))+1
    pos=1;out=[];visited=set()
    while pos not in visited:
        visited.add(pos)
        for j,s in enumerate(w):
            k=abs(s)
            if pos in (k,k+1):
                out.append((j,1 if s>0 else -1,int((pos==k)==(s>0))))
                pos=2*k+1-pos
    assert len(visited)==n and pos==1 and len(out)==2*len(w)
    return tuple(out)
def renumber(w):
    seen={}
    return tuple((seen.setdefault(i,len(seen)),sign,top)for i,sign,top in w)
def canon(w):return min(renumber(w[i:]+w[:i])for i in range(len(w)))
def cover(m,edges):
    for k in range(m+1):
        for S in itertools.combinations(range(m),k):
            if all(i in S or j in S for i,j in edges):return S
def cases():
    data=json.loads((P/'braids.json').read_text())
    ties={(z['word'],int(z['i']),int(z['j'])) for z in read('fox.csv') if z['depth']=='tied'}
    J={(z['word'],int(z['i']),int(z['j'])):z for z in read('persistent.csv')}
    assert len(J)==1384 and set(J)==ties
    out=[];edges=defaultdict(list)
    t=sy.Symbol('t')
    powers={m:[sy.rem(t**k,sy.cyclotomic_poly(m,t),t) for k in range(m)] for m in set(map(len,data.values()))}
    for (name,I,Jj),jr in J.items():
        i,j=I-1,Jj-1;w=tuple(data[name]);m=len(w)
        assert i<j and w[i]==w[j]
        a,b=switch(w,i),switch(w,j)
        x,y=signs(a),signs(b)
        assert sorted(a)==sorted(b) and sorted(x)==sorted(y)
        assert [k for k in range(m) if x[k]!=y[k]]==[i,j]
        p,q=gauss(a),gauss(b)
        assert [v[0] for v in p]==[v[0] for v in q]
        first=next(l for l in range(2*m) if p[l]!=q[l])
        assert p[first][0] in (i,j)
        r,s=canon(p),canon(q)
        dx=tuple(u-v for u,v in zip(corr(x),corr(y)))
        f1power=sum(c*d for c,d in zip(dx,powers[m]))!=0
        assert powers[m][i]!=powers[m][j]
        vals=dict(word=name,i=I,j=Jj,slot=abs(w[i]),m=m,
                  first_row=I,first_moving_time=str(i+F(1,6)),first_stationary_time=str(i+F(3,16)),
                  early_side='L' if x[i]>0 else 'R',first_marked_visit=first+1,
                  sign_cycle=int(cyclic(x)!=cyclic(y)),sign_reversed_cycle=int(dihedral(x)!=dihedral(y)),
                  slot_cycle=int(cyclic(a)!=cyclic(b)),slot_reversed_cycle=int(dihedral(a)!=dihedral(b)),
                  visit_cycle=int(r!=s),visit_reversed_cycle=int(min(r,canon(p[::-1]))!=min(s,canon(q[::-1]))),
                  first_power=int(f1power),all_power=int(any(dx)),common_contexts=2**(m-2),
                  move=jr['certificate'])
        for f,v in [('signed_cyclic_split','slot_cycle'),('signed_dihedral_split','slot_reversed_cycle'),
                    ('sign_cyclic_split','sign_cycle'),('sign_dihedral_split','sign_reversed_cycle')]:
            assert int(jr[f])==vals[v]
        out.append(vals);edges[name].append((i,j))
    store('marked.csv',out)
    print('Splits from marked visits, marked early/late and marked complex first frequency',len(out))
    for k in ['sign_cycle','sign_reversed_cycle','slot_cycle','slot_reversed_cycle','visit_cycle',
              'visit_reversed_cycle','first_power','all_power','common_contexts']:
        print(k,sum(z[k] for z in out))
    print('first row',dict(sorted(Counter(z['i'] for z in out).items())))
    print('per slot',dict(sorted(Counter(z['slot'] for z in out).items())))
    print('max tied length',max(z['m'] for z in out))
    print('first complex separation lower bound',min(4*math.sin(math.pi*(z['j']-z['i'])/z['m']) for z in out))
    covers=[]
    for name,w in data.items():
        S=cover(len(w),edges[name])
        slots=sorted({abs(w[i]) for i,j in edges[name]})
        covers.append(dict(word=name,length=len(w),pairs=len(edges[name]),minimum_rows=len(S),
                           row_set=' '.join(str(k+1) for k in S),slots=' '.join(map(str,slots))))
    store('covers.csv',covers)
    print('minimum row counts',dict(sorted(Counter(z['minimum_rows'] for z in covers).items())))
    print('sum of minima / all rows',sum(z['minimum_rows'] for z in covers),sum(map(len,data.values())))
    print('tagged slots overall',sum(len(z['slots'].split()) for z in covers))
    for key in ['all_power','visit_reversed_cycle']:
        z=next(r for r in out if r[key]==0)
        print(key,'example miss',z['word'],z['i'],z['j'])
if __name__=='__main__':
    contacts();cases()

def orbits():
    words=json.loads((P/'braids.json').read_text())
    out=[]
    for cover_row in read('covers.csv'):
        name=cover_row['word']
        m=len(words[name])
        E=[{k} for k in range(m)]
        for r in paired[name]:
            i,j=int(r['i'])-1,int(r['j'])-1
            E[i].add(j); E[j].add(i)
        blocks=sorted(set(tuple(sorted(a)) for a in E))
        assert sum(map(len,blocks))==m
        assert int(cover_row['minimum_rows'])==m-len(blocks)
        bits=(max(map(len,blocks))-1).bit_length()
        masks=[sum(1<<idx for b in blocks for t,idx in enumerate(b) if (t>>j)&1) for j in range(bits)]
        for b in blocks:
            assert len(set(tuple((mask>>i)&1 for mask in masks) for i in b))==len(b)
        out.append(dict(word=name,m=m,classes=len(blocks),largest=max(map(len,blocks)),minimum_bits=bits,
                        blocks=';'.join(' '.join(str(i+1) for i in b)for b in blocks),
                        parity_masks_hex=' '.join(hex(r)for r in masks)))
    store('classes.csv',out)
    print('binary parity optima',dict(sorted(Counter(x['minimum_bits']for x in out).items())))
    print('sum',sum(x['minimum_bits']for x in out),'max block',max(x['largest'] for x in out))
if __name__=='__main__':
    paired=defaultdict(list)
    for z in read('marked.csv'):paired[z['word']].append(z)
    orbits()
