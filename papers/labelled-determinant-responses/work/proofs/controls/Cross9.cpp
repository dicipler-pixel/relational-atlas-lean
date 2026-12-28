// Link the matching and completion predicates from Presented.cpp with larger storage.
// See README.md for build instructions.
#include "Predicates.inc"
#include <cassert>
#include <fstream>
#include <unordered_map>
#include <vector>
#include <string>
using namespace std;
struct Claim { int number,delta,witness,tables; };
int main(){
    ifstream f("orbit9-exceptions.csv");
    string header;getline(f,header);
    unordered_map<int,Claim> expected;
    char sep; int k,m; Claim row;
    while(f>>k>>sep>>m>>sep>>row.number>>sep>>row.delta>>sep>>row.witness>>sep>>row.tables)
        if(k==9)assert(expected.emplace(m,row).second);
    assert(!expected.empty());
    n=9;N=512;
    const int T=1<<28;
    vector<bool> reached(T);
    int L[7]={},H[7]={};
    auto pos=[](int i,int j){return 1<<(i*(i-1)/2+j);};
    for(int i=0;i<7;i++){
        for(int j=0;j<i;j++)L[i]|=pos(i,j);
        for(int j=i+2;j<8;j++)H[i]|=pos(j,i);
    }
    int seen=0,graphs=0,c=0,p=0,d[2]={},exc=0;
    vector<int> orbit;
    for(int z=0;z<T;z++){
        if(reached[z])continue;
        graphs++;
        reached[z]=true;
        orbit.clear();orbit.push_back(z);
        for(size_t j=0;j<orbit.size();j++){
            int x=orbit[j];
            for(int i=0;i<7;i++){
                // Swap vertices i and i+1 in the triangular bit representation.
                int a=(x^(x>>i))&L[i],b=(x^(x>>1))&H[i];
                int y=x^a^(a<<i)^b^(b<<1);
                assert(y>=0&&y<T);
                if(!reached[y])reached[y]=true,orbit.push_back(y);
            }
        }
        int size=orbit.size();seen+=size;
        fill(A,A+n,0);
        for(int i=0;i<8;i++)for(int j=0;j<i;j++)if(z&pos(i,j))A[i]|=1<<j,A[j]|=1<<i;
        for(int i=0;i<8;i++)if(wt(A[i])%2)A[8]|=1<<i,A[i]|=256;
        bool comp=completion(), valid=presented()==0;
        c+=comp*size;p+=valid*size;
        assert(!comp||valid);
        if(!valid||comp)continue;
        exc++;
        int K=0,lo=0,blocks=0;
        for(int x=0;x<N;x++){
            int cut=0;
            bool ker=true;
            for(int i=0;i<9;i++){
                if(wt(A[i]&x)%2)ker=false;
                if(x>>i&1)cut+=wt(A[i]&~x);
            }
            if(!cut)blocks++;
            if(ker){
                K++;
                assert(((h[x]^h[0])&1)==((cut>>1)&1));
                if(!((h[x]^h[0])&1))lo++;
            }
        }
        int delta=K!=lo;
        assert(K==(lo<<delta)&&lo%blocks==0);
        d[delta]+=size;
        int found=0;
        for(int id:orbit)if(expected.count(id)){
            found++;auto q=expected.at(id);
            assert(q.number==size&&q.delta==delta&&q.tables==lo/blocks);
            if(!delta)assert(q.witness==-1);
            else{
                int g[9]={};
                for(int i=0;i<8;i++)for(int j=0;j<i;j++)if(id&pos(i,j))g[i]|=1<<j,g[j]|=1<<i;
                for(int i=0;i<8;i++)if(wt(g[i])%2)g[i]|=256,g[8]|=1<<i;
                int cut=0;assert(q.witness>=0&&q.witness<512);
                for(int i=0;i<9;i++){
                    assert(wt(g[i]&q.witness)%2==0);
                    if(q.witness>>i&1)cut+=wt(g[i]&~q.witness);
                }
                assert(cut%4==2);
            }
            expected.erase(id);
        }
        assert(found==1);
    }
    assert(expected.empty()&&seen==T);
    printf("9,%d,%d,%d,%d,%d,%d,%d\n",graphs,seen,c,p,d[0],d[1],exc);
}
