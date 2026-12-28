"""Independent rational checks of derivatives at joins and event parameters.
All sine/cosine arguments are integer multiples of π/2 in this test. We record
vertical velocities divided by π. This finite check does not exclude unlisted
double points, which is the role of the analytic collision proof."""
from fractions import Fraction as F
from collections import Counter
import json

def cells(q):
    even = q % 2 == 0
    return [
        (0,1,0,-3,0,1,False),(1,1,0,-2,-1,1,False),(2,1,0,0,-1,1,False),
        (3,1,-1,2,-1,1,False),(3,-1,0,3,0,1,False),(2,-1,0,3,0,1,False),
        (1,-1,0,3,0,1,False),(0,-1,1,2,1,1,False),(0,1,0,0,1,q,False),
        (1,1,0,1,0,1,False) if even else (1,1,0,-2,1,1,False),
        (2,1,0,0,1,1,False) if even else (2,1,0,-3,0,1,False),
        (3,1,-1,-2,1 if even else -1,1,False),
        (3,-1,0,-3,0,1,True) if even else (3,-1,0,0,1,1,True),
        (2,-1,0,-2,1,1,True) if even else (2,-1,0,1,0,1,True),
        (1,-1,0,0,-1,q,True),(0,-1,1,-2,1,1,False)]

def jet(cell,u):
    x,v,a,y,w,n,rev = cell
    k = 2*n*(1-u if rev else u)
    assert k == int(k)
    C,S = [(1,0),(0,1),(-1,0),(0,-1)][int(k) % 4]
    return (x+v*u+a*u*u,y+w*C), (v+2*a*u, -w*n*S*(-1 if rev else 1))

def test(q,mut=''):
    A = cells(q)
    if mut == 'flip_cap': A[11] = (*A[11][:4],-A[11][4],1,False)
    for j in range(16):
        assert jet(A[j],1) == jet(A[(j+1)%16],0), 'join'
        assert jet(A[j],1)[1] != (0,0), 'stationary'
    # Independent construction. Enumerate all half-integer phase points of
    # non-constant-height cells, then match events by exact planar equality.
    events = {}
    for j,cell in enumerate(A):
        if cell[4] == 0: continue
        n = cell[5]
        for i in range(n):
            u = F(2*i+1,2*n)
            p,v = jet(cell,u)
            events.setdefault(p,[]).append((j+u,v))
    assert Counter(map(len,events.values())) == {1:4,2:q+2}, 'wrong multiplicity'
    order = sorted((t,p,v) for p,a in events.items() if len(a)>1 for t,v in a)
    labels = [(F(3,2),-2),(F(5,2),0)] + [(F(2*i+1,2*q),0) for i in range(q)]
    other = labels[:2] if bool(q%2) != (mut == 'flip_parity') else labels[1::-1]
    tail = labels[2:] if mut == 'no_reverse' else labels[:1:-1]
    assert [p for t,p,v in order] == labels + other + tail, 'wrong visit rank'
    times = [(F(3,2), F(19 if q%2 else 27,2)),(F(5,2),F(25 if q%2 else 21,2))]
    times += [(8+x,15-x) for x,_ in labels[2:]]
    assert len({t for t,_,_ in order}) == 2*q+4 and 0 < order[0][0] < order[-1][0] < 16, 'bad seam'
    for j,p in enumerate(labels):
        (s,(a,b)),(t,(c,d)) = events[p]
        assert (s,t) == times[j], 'wrong clock'
        det = (a*d-b*c) * (1 if mut != 'flip_orientation' else -1)
        assert abs(det) == 2 * (1 if j<2 else q), 'bad absolute determinant'
        bit = ((q+1)%2 if j<2 else 0)
        assert ((j+bit)%2==1) == (det>0), 'wrong orientation'
    return len(labels)

qs = list(range(1,129))+[255,256,511,512,1009,1024,4095,4096]
checks = {'q':qs,'site_pairs':sum(test(q) for q in qs),'jet_joins':16*len(qs),'countertests':{}}
for mut in ['flip_cap','flip_parity','no_reverse','flip_orientation']:
    caught = Counter()
    for q in range(1,13):
        try: test(q,mut)
        except AssertionError as ex: caught[str(ex)] += 1
        else: caught['unchanged'] += 1
    checks['countertests'][mut] = caught
print(json.dumps(checks,indent=2))
