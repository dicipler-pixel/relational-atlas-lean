"""Integer countertables with both marginals fixed. Python standard library, no float sign tests.
Usage: python3 swap.py SOURCE_ARCS_CSV UNUSED_OUTPUT_FOLDER
"""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import csv,sys
if not __debug__:raise ValueError('Run with assertions enabled')
D=Path(sys.argv[2]);D.mkdir(parents=True,exist_ok=False)
with Path(sys.argv[1]).open()as src:data=list(csv.DictReader(src))
assert [int(a['arc'])for a in data]==list(range(34))
f,g=([int(a[key])for a in data]for key in ('N1','N2'))
a,b=sum(f),sum(g)
assert (a,b)==(135116,114003)
s=[t+u for t,u in zip(f,g)]
# Machin's identity and alternating series bounds.
def arct(q):
 t=sum(Q((-1)**j,(2*j+1)*q**(2*j+1))for j in range(26))
 return t,t+Q(1,53*q**53)
x,y=arct(5);u,v=arct(239)
low=16*x-4*v; high=16*y-4*u
p=Q(3141592653589793238462643,10**24)
assert p<low<high<p+Q(1,10**24)
S=10**22
# Reduce by pi via an exact sign. Taylor through degree 52 and sine's unit Lipschitz bound.
assert Q(4**53,factorial(53))+Q(1,10**24)<Q(1,S)
def sin_floor(k):
 k%=34
 t=(k%17)*p/17
 r=sum((-1)**i*t**(2*i+1)/factorial(2*i+1) for i in range(26))
 return (r*(1 if k<17 else -1)*S)//1
sn=[sin_floor(r)for r in range(34)]
# sn/S is within 2/S of the true sine, allowing for floor.
d=[sum(s[k]*sn[(k-j)%34] for k in range(34))for j in range(34)]
err=2*(a+b)
order=sorted(range(34),key=d.__getitem__)
assert all(d[j]-d[i]>2*err for i,j in zip(order,order[1:]))
def interval(z):
 assert all(0<=t<=n for t,n in zip(z,s))and sum(z)==a
 w=sum(e*k for e,k in zip(z,d))
 return w-a*err,w+a*err
def accept(z):return interval(z)[0]>0
def crossed(z):return interval(z)[1]<0
assert accept(f)
# Greedily minimize by moving one unit from a highest available coefficient
# to a lowest coefficient while exchanging the other port label in the opposite direction.
z=f[:];steps=[];n=0
while accept(z):
 i=next(j for j in reversed(order)if z[j])
 k=next(j for j in order if z[j]<s[j])
 assert d[i]>d[k]
 before=z[:];z[i]-=1;z[k]+=1;n+=1
 if steps and steps[-1][:2]==[i,k]:steps[-1][2]+=1
 else:steps.append([i,k,1])
assert accept(before)and crossed(z)
assert sum(abs(x-y)for x,y in zip(f,z))==2*n
def save(name,head,rows):
 with (D/(name+'.csv')).open('w',newline='')as fp:
  w=csv.writer(fp);w.writerow(head.split());w.writerows(rows)
save('exchanges','from_arc_port1 to_arc_port1 paired_exchanges',steps)
save('countertables','arc pooled original_port1 original_port2 before_port1 before_port2 after_port1 after_port2 score_coeff_lower_scaled score_coeff_upper_scaled',[[i,s[i],f[i],g[i],before[i],s[i]-before[i],z[i],s[i]-z[i],d[i]-err,d[i]+err]for i in range(34)])
save('bounds','state paired_exchanges lower_scaled upper_scaled denominator',[[k,l,*interval(vec),S]for k,l,vec in [('observed',0,f),('last_positive',n-1,before),('first_negative',n,z)]])
print('first negative after',n,'paired exchanges',steps)

# Independent lower bound for ANY sequence within the budget of n-1 exchanges.
# For the net change, the t units removed fit inside f, and t additions fit inside g.
# Sum upper bounds on removals and lower bounds on additions in sorted order.
def stream(idx,cap):
 for j in idx:
  for _ in range(cap[j]):yield j
hi=stream(reversed(order),f);lo=stream(order,g)
lower=interval(f)[0];cert=[['zero',0,lower,S]]
for m in range(1,n):
 i,k=next(hi),next(lo)
 lower-=max(0,(d[i]+err)-(d[k]-err))
 assert lower>0
cert.append(['at_most',n-1,lower,S])
save('universal','case budget lower_scaled denominator',cert)

