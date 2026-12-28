// Exhaust even graphs on nine labelled sites via orbits fixing the last site.
// g++ -std=c++17 -Wall -Wextra -O3 Orbit9.cpp -o /tmp/orbit9
// /tmp/orbit9 > orbit9.csv 2> orbit9-exceptions.csv
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using Graph = array<int,9>;
int wt(int x){return __builtin_popcount(unsigned(x));}
int bit(int x,int i){return (x>>i)&1;}
int indexOf(int i,int j){return i*(i-1)/2+j;} // i>j
Graph decode(int mask,int k){
    Graph a{};
    for(int i=0;i<k;++i) for(int j=0;j<i;++j)
        if(bit(mask,indexOf(i,j))){a[i]|=1<<j; a[j]|=1<<i;}
    return a;
}
// Sort by degree. Minimize within all equal-degree blocks, count minimizers.
// The number of labelings that give the canonical matrix is |Aut(G)|.
pair<int,int> canon(Graph a,int k){
    assert(k>=1 && k<=8);
    vector<int> p(k);
    iota(p.begin(),p.end(),0);
    sort(p.begin(),p.end(),[&](int i,int j){return wt(a[i])<wt(a[j]);});
    int best=1<<28, ways=0;
    auto visit=[&](auto self,int i)->void {
        if(i==k){
            int z=0;
            for(int u=1;u<k;u++) for(int v=0;v<u;v++)
                z|=bit(a[p[u]],p[v])<<indexOf(u,v);
            if(z<best)best=z,ways=0;
            if(z==best)++ways;
            return;
        }
        int j=i+1; while(j<k && wt(a[p[j]])==wt(a[p[i]]))j++;
        sort(p.begin()+i,p.begin()+j);
        do self(self,j);while(next_permutation(p.begin()+i,p.begin()+j));
    };
    visit(visit,0);
    return {best,ways};
}
int rank2(Graph a,int n){
    int piv[9]={},r=0;
    for(int i=0;i<n;i++){
        int w=a[i];
        while(w){
            int j=__builtin_ctz(unsigned(w));
            if(!piv[j]){piv[j]=w;r++;break;}
            w^=piv[j];
        }
    }
    return r;
}
struct Result {bool completed=false,valid=false;int defect=0,witness=-1,per=0;};
Result test(Graph a,int n){
    const int t=1<<n;
    Result m;
    vector<int> mag(t),h(t),b(t),diags;
    for(int d=0;d<t;d++){
        Graph g=a;
        for(int i=0;i<n;i++)g[i]|=d&(1<<i);
        if(rank2(g,n)==n)diags.push_back(d);
        bool eq=true;
        for(int i=0;i<n && eq;i++){
            int z=0;
            for(int j=0;j<n;j++)if(bit(g[i],j))z^=g[j];
            eq=z==g[i];
        }
        m.completed|=eq;
    }
    for(int x=0;x<t;x++){
        int phase[4]={};
        for(int d:diags)++phase[wt(d^x)&3];
        int u=phase[0]-phase[2],v=phase[1]-phase[3],s=u*u+v*v;
        int d=1;
        while(d*d<s)d+=2;
        if(d*d!=s)return m;
        mag[x]=d;
        h[x]=(((d%4==1?d:-d)-1)/4+1024)%4;
        b[x]=h[x]%2;
    }
    for(int x=0;x<t;x++){
        if(h[x]!=h[t-1-x])return m;
        for(int i=1;i<n;i++)for(int j=0;j<i;j++){
            int mix=h[x^(1<<i)]+h[x^(1<<j)]-h[x]-h[x^(1<<i)^(1<<j)];
            int sign=bit(x,i)==bit(x,j)?1:-1;
            if((mix-sign*bit(a[i],j))%4)return m;
        }
    }
    m.valid=true;
    int blocks=0,kernel=0,per=0;
    map<vector<int>,int> ids;
    vector<int> label;
    for(int x=0;x<t;x++){
        bool ker=true,lp=true;
        int cut=0;
        for(int i=0;i<n;i++){
            if(wt(a[i]&x)%2)ker=false;
            if(bit(x,i))cut+=wt(a[i]&~x);
        }
        vector<int> row(t);
        for(int y=0;y<t;y++){
            row[y]=mag[x^y];
            lp&=b[x^y]==b[y];
        }
        assert((cut==0)==(row==mag));
        label.push_back(ids.emplace(row,int(ids.size())).first->second);
        assert(cut%2==0 && lp==(ker && cut%4==0));
        if(cut==0)blocks++;
        if(ker && cut%4 && !m.defect)m.defect=1,m.witness=x;
        per+=lp;kernel+=ker;
    }
    assert(kernel==(1<<(n-rank2(a,n))) && per*(1<<m.defect)==kernel);
    // Orthogonality test. The baseline sign cancels in the square.
    int gap=t-2*accumulate(b.begin(),b.end(),0);
    assert(gap*gap==(m.defect?0:t*kernel));
    assert(!m.completed||!m.defect);
    assert(per%blocks==0);
    m.per=per/blocks;
    for(int r=0;r<n;r++){
        vector<int> probes;
        for(int s=0;s<t;s++)if(!bit(s,r)&&wt(s)<=2)probes.push_back(s);
        map<unsigned long long,set<int>> bins;
        for(int x=0;x<t;x++){
            unsigned long long key=0;
            for(int s:probes)key=2*key+b[x^s];
            bins[key].insert(label[x]);
        }
        assert(int(bins.size())*per==t);
        for(auto &kv:bins)assert(int(kv.second.size())==m.per);
    }
    return m;
}
int main(){
    int fact=1;
    map<int,int> previous{{0,1}};
    puts("sites,rooted_orbits,even,completion,presented,P_only_delta0,P_only_delta1,exception_orbits");
    fprintf(stderr,"sites,canonical_mask,multiplicity,delta,witness_or_minus_one,tables_per_record\n");
    for(int k=1;k<=8;k++){
        fact*=k;
        map<int,int> orbits;
        for(auto base:previous)for(int u=0;u<(1<<(k-1));u++){
            auto key=canon(decode(base.first|(u<<indexOf(k-1,0)),k),k);
            auto z=orbits.emplace(key);
            assert(z.first->second==key.second);
        }
        previous=orbits;
        int all=0,c=0,p=0,x[2]={},exc=0;
        for(auto kv:orbits){
            auto a=decode(kv.first,k);
            for(int i=0;i<k;i++)if(wt(a[i])%2)a[i]|=1<<k,a[k]|=1<<i;
            assert(fact%kv.second==0);
            int w=fact/kv.second;
            auto m=test(a,k+1);
            all+=w;c+=m.completed*w;p+=m.valid*w;
            assert(!m.completed||m.valid);
            if(m.valid&&!m.completed){
                exc++;x[m.defect]+=w;
                fprintf(stderr,"%d,%d,%d,%d,%d,%d\n",k+1,kv.first,w,m.defect,m.witness,m.per);
            }
        }
        assert(all==(1<<(k*(k-1)/2)));
        printf("%d,%zu,%d,%d,%d,%d,%d,%d\n",k+1,orbits.size(),all,c,p,x[0],x[1],exc);
        fflush(stdout);
    }
}
