"""Independent upper bound on decreases through size 5070, and a 5071 witness.
No sorting. Fixed cutoffs give a dual bound on all choices simultaneously.
This auxiliary cross-check uses mpmath intervals. See swap for the rational certificate.
"""
import csv,sys
from mpmath import iv as I
I.dps=40
A,B=zip(*[(int(v['N1']),int(v['N2']))for v in csv.DictReader(open(sys.argv[1]))])
assert len(A)==34 and sum(A)==135116 and sum(B)==114003
w=[sum((a+b)*I.sin(2*I.pi*(k-j)/34)for k,(a,b)in enumerate(zip(A,B)))for j in range(34)]
def val(X):return sum(x*y for x,y in zip(X,w))
# thresholds can be set arbitrarily with hi >= lo. Zero crossings at ties are enclosed.
hi,lo=w[6],w[23]
def pos(t):return (t+abs(t))/2
bound=5070*(hi-lo)+sum(a*pos(y-hi)+b*pos(lo-y)for a,b,y in zip(A,B,w))
assert hi>lo and val(A)-bound>64158
V=list(A)
for s,t,n in [(7,24,3756),(7,23,895),(6,23,420)]:
 V[s]-=n;V[t]+=n
assert sum(V)==sum(A) and sum(abs(v-a)for v,a in zip(V,A))==2*5071
assert all(0<=v<=a+b for v,a,b in zip(V,A,B))
assert val(V)<-4245
print('Original signed numerator',val(A))
print('Universal lower bound, through 5070',val(A)-bound)
print('Constructed witness, 5071',val(V))

