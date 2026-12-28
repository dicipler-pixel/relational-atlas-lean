"""All sign assignments. Integer Fox transfers at -1, independent of Jones states."""
from pathlib import Path
import csv,itertools,json
from collections import Counter
root=Path(__file__).resolve().parent
def det(M):
    # Bareiss, row pivots. Only absolute values are needed.
    p=1
    for j in range(len(M)-1):
        k=next((i for i in range(j,len(M)) if M[i][j]),None)
        if k is None:return 0
        M[j],M[k]=M[k],M[j]
        q=M[j][j]
        for i in range(j+1,len(M)):
            for h in range(j+1,len(M)):
                a=M[i][h]*q-M[i][j]*M[j][h]
                assert a%p==0
                M[i][h]=a//p
        p=q
    return abs(M[-1][-1])
def fox(w):
    n=max(map(abs,w))+1
    I=[tuple(int(i==j) for j in range(n-1)) for i in range(n)]
    out=[0]*(1<<len(w))
    def step(j,A,bits):
        if j==len(w):
            out[bits]=det([[a-b for a,b in zip(r,t)] for r,t in zip(A[:-1],I)])
            assert out[bits]%2
            return
        h=abs(w[j])-1
        a,b=A[h:h+2]
        for u in [0,1]:
            v=A.copy()
            if (w[j]>0)^bool(u):
                v[h:h+2]=[tuple(2*x-y for x,y in zip(a,b)),a]
            else:
                v[h:h+2]=[b,tuple(2*y-x for x,y in zip(a,b))]
            step(j+1,v,bits+(u<<j))
    step(0,I,0)
    return out
def main():
    data=json.loads((root/'braids.json').read_text())
    totals=Counter()
    with open(root/'fox.csv','w',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(['word','i','j','base','left','right','depth','common_contexts'])
        for key,w in data.items():
            D=fox(w)
            if key=='3_1':assert D[0]==3
            if key=='4_1':assert D[0]==5
            m=len(w)
            totals['assignments']+=len(D)
            for i,j in itertools.combinations(range(m),2):
                a,b=1<<i,1<<j
                count=1<<(m-2)
                totals['contexts']+=count
                if D[a]!=D[b]:status='0'
                elif any(D[a^(1<<k)]!=D[b^(1<<k)] for k in range(m) if k not in [i,j]):status='1'
                else:
                    assert all(D[a|c]==D[b|c] for c in range(1<<m) if c&(a|b)==0)
                    totals['tied_contexts']+=count
                    status='tied'
                totals[status]+=1
                writer.writerow([key,i+1,j+1,D[0],D[a],D[b],status,count])
    print(dict(totals))
    assert [totals[k] for k in ['0','1','tied','tied_contexts']]==[9943,1044,1384,654558]
if __name__=='__main__': main()
