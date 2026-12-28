"""Two determinant-81 diagrams with different pinned profile counts."""
from itertools import product
def fixed(w,m):
    width=max(map(abs,w))+1
    n=0
    for c in product(range(m),repeat=width-1):
        x=list(c)+[0]
        for a in w:
            j=abs(a)-1
            u,v=x[j:j+2]
            x[j:j+2]=[(2*u-v)%m,u] if a>0 else [v,(2*v-u)%m]
        n+=x==list(c)+[0]
    return n
for key,w,expect in [
    ("10_75",[1,-2,1,-2,3,-2,-2,4,-3,2,4,3],27),
    ("10_99",[-1,-1,2,-1,-1,2,2,-1,2,2],81)]:
    result=[fixed(w,m) for m in (3,9)]
    assert result==[9,expect]
    print(key,result)
