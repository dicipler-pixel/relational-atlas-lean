"""Exact independent check of silent determinant roots. See README.md.
The default path uses the pinned, publicly available KnotInfo snapshot.
A subset replay takes the two stated inputs, never the previous output labels.
"""
from ast import literal_eval
from collections import Counter
from functools import lru_cache
from itertools import pairwise
from pathlib import Path
from hashlib import sha256
from math import acos, gcd, pi, prod
import argparse, csv, json, re
from sympy import Matrix, Poly, Rational, Symbol, ZZ, diag, eye, zeros, cancel, I, sqrt
from sympy.matrices.normalforms import smith_normal_form

s, t = Symbol("s"), Symbol("t")
DB = "ed4447ff81dc50e2561764760d631356186c34e2dd35f89cc84e0a4d8fedd3d0"
SUB = "d64723c9aec249f2eaa40f118b1d0992a549f240a50f4267a678bb7e1d54e159"
PD = "85c2b02816128119b9f79bfa29b65fa7f1e1fcb0bde05816e11a590e2e9e181d"

def require_hash(path, expected):
    if sha256(path.read_bytes()).hexdigest()!=expected:
        raise ValueError(f"wrong source bytes {path}")

def source(folder):
    if folder:
        mat = folder / "roots/repeated_knots.json"
        pd = folder / "diagrams.csv"
        require_hash(mat, SUB)
        require_hash(pd, PD)
        diagrams = {r['name']:r['pd'] for r in csv.DictReader(pd.open())}
        # Only the PD code is read from the diagram table.
        for r in json.loads(mat.read_text()):
            r["pd_notation"]=diagrams.get(r["name"])
            yield r
    else:
        import database_knotinfo as db
        table = Path(db.__file__).parent / "csv_data/knotinfo_data_complete.csv"
        require_hash(table, DB)
        with table.open() as f:
            rows=csv.DictReader(f, delimiter='|')
            next(rows)
            for r in rows:
                if r["name"]!="0_1":
                    yield r

@lru_cache(None)
def walls(formula):
    assert re.fullmatch(r'[-+0-9* t^]+', formula)
    A=Poly(formula.replace("^","**"), t, domain=ZZ)
    assert abs(A.eval(1)) == 1 and A.all_coeffs()==A.all_coeffs()[::-1]
    if A.is_sqf:
        return []
    # Delta(t)/t^g is a polynomial in s=t+1/t. Work directly in s.
    c=A.all_coeffs()
    g=A.degree()//2
    p,q=2,s
    f=c[g]
    for j in range(1,g+1):
        f+=c[g-j]*q
        p,q=q,(s*q-p).expand()
    f=Poly(f,s,domain=ZZ)
    roots=[]
    for h,m in f.factor_list()[1]:
        for (a,b),e in h.intervals(inf=-2,sup=2,eps=Rational(1,10**18)):
            assert -2<a<=b<2 and e==1
            roots.append((a,b,h,m))
    if not any(row[-1]>1 for row in roots):return []
    roots.sort(key=lambda w:w[0], reverse=True)
    assert all(one[0]>two[1] for one,two in pairwise(roots))
    return roots

@lru_cache(None)
def vand(n):
    return Matrix([[(i+Rational(1,i))**j for j in range(n+1)] for i in range(1,n+2)]).inv()

def pencil(V):
    # Q(y,s)=det(yI+(1-t)V+(1-1/t)V^T) is reciprocal in t.
    # It has degree at most n in s. Sample t=1,...,n+1 using integer matrices.
    n=V.rows
    table=[]
    for k in range(1,n+2):
        A=(k-1)*(k*V-V.T)
        table.append([Rational(v,k**i) for i,v in enumerate(A.charpoly().all_coeffs())])
    M=vand(n)*Matrix(table)
    return [Poly.from_list(list(M[:,n-j])[::-1],s,domain=ZZ) for j in range(n+1)]

def side(p,h,a,b):
    if p.is_zero:return (0,0,0,None)
    m=0
    while p.rem(h).is_zero:
        m+=1
        p=p.diff()
    # A Taylor coefficient sign is constant on a small enough interval.
    while True:
        l=u=0
        for c in p.all_coeffs():
            products=(l*a,l*b,u*a,u*b)
            l,u=c+min(products),c+max(products)
        if l>0 or u<0:break
        a,b=h.refine_root(a,b,steps=24)
    sign=1 if l>0 else -1
    return sign,sign if m==0 else 0,sign*(-1)**m,m

def sig(values):
    vals=[x for x in values if x]
    neg=sum(bool(a*b<0) for a,b in pairwise(vals))
    null=next(j for j,x in enumerate(values) if x)
    return len(values)-1-null-2*neg,null

def smith(A):return [abs(int(d)) for d in smith_normal_form(A,domain=ZZ).diagonal()]

def fox(pd):
    # Arc-segment variables. Overstrand continuity, then Fox relation.
    A=zeros(2*len(pd))
    for k,(a,b,c,d) in enumerate(pd):
        for j,v in [(b,1),(d,-1)]:A[2*k,j-1]+=v
        for j,v in [(a,1),(c,1),(d,-2)]:A[2*k+1,j-1]+=v
    vals=smith(A)
    assert vals.count(0)==1
    return [x for x in vals if x>1]

def block(V):
    return (-V.T).row_join(-V).col_join(V.row_join(V-V.T))

def sixth(V,nu):
    T=block(V)
    vals=smith(T)
    assert vals.count(0)==2*nu
    M=prod(gcd(v,9) for v in vals)
    # Bound a full-rank minor in the nullity-one case.
    row_squares=sorted(sum(int(z)**2 for z in r) for r in T.tolist())
    H=prod(row_squares[2:])
    e=1
    while 3**(4*e)<=H:e+=1
    big=prod(gcd(v,3**e) for v in vals)
    assert (nu==1)==(big<3**(4*e))
    return M,e

def obstruction():
    # Both V(0) and V(m) agree modulo m. Check on a non-prime-power too.
    A=Matrix([[0,-1],[1,1]])
    assert A**3==-eye(2)
    J=diag(-1,1)
    assert J*A*J==Matrix([[0,1],[-1,1]])
    w=(1+I*sqrt(3))/2
    u=1/(1-t)
    assert cancel((u-w)*(t-1+w)-w*w*(u-1+w)*(t-w))==0
    c=Symbol("c")
    V=zeros(2).row_join(A).col_join((A.T-eye(2)).row_join(diag(c,0)))
    X=t*V-V.T
    assert (V-V.T).det()==1 and (X.det()-(t*t-t+1)**2).expand()==0
    assert block(V)[:4,:4].det()==1
    assert (X.extract([0,2,3],[0,2,3]).det()+c*(t-1)**3).expand()==0
    for m in [2,3,4,6,9,27,81,101]:
        for a in [0,m,-m]:
            B=block(V.subs(c,a))
            d=smith(B)
            assert d.count(0)==(2 if a else 4)
            assert prod(gcd(m,v) for v in d)==m**4

def audit(folder):
    allroots=Counter()
    classes=Counter()
    legacy=Counter()
    colours=Counter()
    failed=[]; by_e=Counter(); by_name={}
    loaded=0; tested=0; labels=0; records=[]; singular=0
    quads=Counter(); details=Counter(); jumps=Counter()
    for k in source(folder):
        loaded+=1
        roots=walls(k['alexander_polynomial'])
        if not roots: continue
        tested+=1
        name=k['name']
        V=Matrix(literal_eval(k["seifert_matrix"]))
        assert V.rows==V.cols and V.rows%2==0 and (V-V.T).det()==1
        Q=pencil(V)
        arc=0; values=[]; mults=[]
        for a,b,h,m in roots:
            coeff=[side(p,h,a,b) for p in Q]
            assert coeff[0][-1]==m
            left,mid,right=[sig([u[i] for u in coeff]) for i in range(3)]
            L,M,R,nu=left[0],mid[0],right[0],mid[1]
            assert arc==L and left[1]==right[1]==0
            arc=R
            allroots[m]+=1
            assert (R-L-2*m)%4==0
            if m==4 and L==R:quads[nu,coeff[1][-1] if nu==2 else 0]+=1
            mults.append(m)
            values.append((L,M,R,nu))
        final=sig([p.eval(-2) for p in Q])
        assert final==(arc,0)
        infinite=any(x[2] for x in values)
        order=k["algebraic_concordance_order"]
        if order:
            labels+=1
            assert (order=="infty")==infinite
        signs=literal_eval(k["signature_function"])
        assert int(k['signature'])==arc and len(values)==len(signs)
        # Only now compare the printed labels and signatures.
        for (a,b,h,m),(theta,vu,r),obs in zip(roots,signs,values):
            assert abs(acos(float(a+b)/4)/pi-theta)<5.1e-11 and obs==(*vu,r)
        if 2 not in mults:continue
        F=fox(literal_eval(k["pd_notation"]))
        assert F==[v for v in smith(V+V.T) if v>1]
        fox3=3*prod(gcd(3,v) for v in F)
        by_name[name]=(k["alexander_polynomial"],F,values,k['second_alexander_polynomial'])
        for j,(L,M,R,nu) in enumerate(values):
            if mults[j]!=2:continue
            d=(2*sum(mults[:j])-M)%4
            assert d==(arc+2*sum(mults[j+1:])-M)%4
            assert d==(L-M)%4==(R-M)%4
            assert (d in [1,3])==(nu==1)
            assert (d==2)==(L!=R)
            singular+=int(V.det(method="domain-ge")==0)
            group='controls' if d==2 else 'historical' if order=='infty' else 'additional' if infinite else 'finite'
            details[group,bool(order),d]+=1
            jumps[R-L]+=1
            classes[group,d]+=1
            records.append((name,j+1,group,d,nu))
            if not roots[j][2].eval(1)==0:continue
            predicted=1 if fox3==9 else 2
            if predicted!=nu:failed.append(name)
            count,e=sixth(V,nu)
            assert (count==729)==(predicted!=nu)
            by_e[e]+=1
            assert (count<6561)==(nu==1)
            colours[count,nu,L!=R]+=1
            if group=='historical':legacy[count]+=1
    assert tested==697 and labels==163
    assert allroots=={1:450,2:575,3:98,4:23,5:8}
    assert singular==377 and len(by_name)==568
    assert jumps=={0:494,-4:73,4:8}
    assert quads=={(1,0):14,(2,1):3,(2,2):2}
    assert [details['finite',True,d] for d in (1,3,0)]==[22,22,21]
    assert classes=={('historical',1):35,('historical',3):10,('historical',0):16,
                     ('additional',1):102,('additional',3):67,('additional',0):40,
                     ('finite',1):96,('finite',3):66,('finite',0):62,('controls',2):81}
    assert legacy=={81:36,729:3,6561:16}
    assert colours=={(81,1,False):313,(729,1,False):18,(6561,2,False):115,(6561,2,True):78}
    assert len(failed)==18
    trio=[by_name[s] for s in ['10_62','11n_76','13n_959']]
    assert len(set(t[0] for t in trio))==1
    assert all(x[2]==[(0,1,2,1),(2,c,2,r),(2,3,4,1)] for x,c,r in zip(trio,[1,2,3],[1,2,1]))
    assert [t[2][1][1] for t in trio]==[1,2,3] and trio[0][3]==trio[2][3]=='1'
    twins=[by_name[s] for s in ['8_18','12n_388','11n_164']]
    assert len(set(t[0] for t in twins))==1 and all(t[1]==[3,15] for t in twins)
    assert [x[2] for x in twins]==[[(0,0,0,2)],[(0,-1,0,1)],[(0,-2,-4,2)]]
    assert by_name['12a_878'][2]==[(0,1,0,1),(0,1,2,1),(2,1,2,1)]
    print('Rows read',loaded,'repeated-root knots',tested,'PD checks',len(by_name))
    print('Orders',sorted(allroots.items()),'silent fours (nullity, next order)',sorted(quads.items()))
    print('Groups by residue',sorted(classes.items()),'singular doubles',singular)
    print('Knots by group',[(g,len(set(x[0] for x in records if x[2]==g))) for g in ['historical','additional','finite','controls']])
    print('Sixth-root test',sorted(colours.items()),'historic',sorted(legacy.items()))
    print('Ordinary colour misses',sorted(failed))
    print('Precision e by count',sorted(by_e.items()))
    print('Counterexample to any fixed-modulus converse checked symbolically')

if __name__=='__main__':
    if not __debug__:raise SystemExit("Re-enable assertions")
    ap=argparse.ArgumentParser()
    ap.add_argument('--subset',type=Path)
    args=ap.parse_args()
    obstruction()
    audit(args.subset)

