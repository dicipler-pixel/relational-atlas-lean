// Independent check by rooted permutation orbits and binary row elimination.
// Optional first argument names the parent search's discrepancy list.
// Use g++ -std=c++17 -O2 G7Audit.cpp -o G7Audit && ./G7Audit exceptions.csv
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <tuple>
#include <vector>
#include <numeric>
using namespace std;
using M=array<int,8>;
int n,tot;
int wt(int x){return __builtin_popcount((unsigned)x);}
int get(int x,int i){return (x>>i)&1;}
int idx(int i,int j){if(i<j)swap(i,j);return i*(i-1)/2+j;}
int rank2(M A){
    int r=0;
    for(int j=0;j<n;j++){
        int i=r;
        while(i<n&&!get(A[i],j))++i;
        if(i==n)continue;
        swap(A[i],A[r]);
        for(i=r+1;i<n;i++)if(get(A[i],j))A[i]^=A[r];
        ++r;
    }
    return r;
}
// Idempotence by literal binary multiplication of A+diag(d).
bool idempotent(M B){
    for(int i=0;i<n;i++){
        int t=0;
        for(int j=0;j<n;j++)if(get(B[i],j))t^=B[j];
        if(t!=B[i])return false;
    }
    return true;
}
struct Result{bool completion=false,presented=false;int delta=0;};
Result check(M A){
    Result m;
    vector<int> reg;
    for(int d=0;d<tot;d++){
        M B=A;
        for(int i=0;i<n;i++)B[i]|=d&(1<<i);
        if(idempotent(B))m.completion=true;
        if(rank2(B)==n)reg.push_back(d);
    }
    vector<int>D(tot),h(tot),low(tot);
    for(int x=0;x<tot;x++){
        int count[4]={};
        for(int d:reg)count[wt(x^d)%4]++;
        // Ordered pairs from equal phase classes give +1, opposite classes -1.
        int sq=0;
        for(int j=0;j<4;j++)sq+=count[j]*(count[j]-count[(j+2)%4]);
        int t=1;
        while(t*t<sq)t+=2;
        assert(t*t==sq);
        D[x]=t;
        int normalized=(t%4==1?t:-t);
        h[x]=((normalized-1)/4+256)%4;
        low[x]=h[x]%2;
    }
    // The full mixed rule at every base follows by flipping the two queried bits.
    // Check the quadratic normal form at x=0 instead, differing from the direct check.
    for(int x=0;x<tot;x++){
        if(h[x]!=h[x^(tot-1)])return m;
        int predicted=h[0];
        for(int i=0;i<n;i++)if(get(x,i)){
            predicted+=h[1<<i]-h[0];
            for(int j=0;j<i;j++)if(get(x,j))predicted-=get(A[i],j);
        }
        if((predicted-h[x])%4!=0)return m;
    }
    m.presented=true;
    // Compute actual full table periods and all omitted-site low-record fibres.
    int blocks=0, radical=0, lowPeriod=0;
    for(int x=0;x<tot;x++){
        bool fixed=true,ker=true; int cut=0;
        for(int i=0;i<n;i++){
            ker &= wt(A[i]&x)%2==0;
            if(get(x,i))cut+=wt(A[i]&~x);
        }
        for(int s=0;s<tot;s++)fixed&=D[x^s]==D[s];
        assert(fixed==(cut==0));
        assert(cut%2==0 && (low[x]^low[0])==((cut/2)%2));
        if(fixed)blocks++;
        if(ker){
            radical++;
            if(low[x]!=low[0])m.delta=1;
            else lowPeriod++;
        }
    }
    assert(radical==(1<<(n-rank2(A))));
    assert(lowPeriod*(1<<m.delta)==radical);
    assert(!m.completion || m.delta==0);
    for(int r=0;r<n;r++){
        map<vector<int>,set<vector<int>>> fibres;
        for(int x=0;x<tot;x++){
            vector<int> rec,whole;
            for(int s=0;s<tot;s++){
                if(!get(s,r)&&wt(s)<=2)rec.push_back(low[x^s]);
                whole.push_back(D[x^s]);
            }
            fibres[rec].insert(whole);
        }
        for(auto &kv:fibres)assert((int)kv.second.size()*blocks==lowPeriod);
    }
    return m;
}
int main(int argc,char**argv){
    set<tuple<int,int,int,int>> previous;
    if(argc>1){
        ifstream f(argv[1]); assert(f.good());
        char sep;int k,z,c,p;
        while(f>>k>>sep>>z>>sep>>c>>sep>>p)assert(previous.emplace(k,z,c,p).second);
    }
    cout<<"n,rooted_orbits,even,completion,presented,P_only_delta0,P_only_delta1,first_delta0,first_delta1\n";
    for(n=0;n<=8;n++){
        int k=max(0,n-1);
        tot=1<<n;
        int N=1<<(k*(k-1)/2);
        vector<bool> seen(N);
        int C=0,P=0,orbits=0,d[2]={},first[2]={-1,-1};
        for(int z=0;z<N;z++)if(!seen[z]){
            ++orbits;
            M A{};
            for(int i=0;i<k;i++)for(int j=0;j<i;j++)if(get(z,idx(i,j))){
                A[i]^=1<<j; A[j]^=1<<i;
            }
            for(int i=0;i<k;i++)if(wt(A[i])%2){
                A[k]^=1<<i; A[i]^=1<<k;
            }
            auto r=check(A);
            assert(!r.completion||r.presented);
            vector<int> pi(k);iota(pi.begin(),pi.end(),0);
            do{
                int w=0;
                for(int i=0;i<k;i++)for(int j=0;j<i;j++)if(get(A[i],j))w|=1<<idx(pi[i],pi[j]);
                if(seen[w])continue;
                seen[w]=true;C+=r.completion;P+=r.presented;
                if(r.presented&&!r.completion){
                    d[r.delta]++;
                    if(first[r.delta]<0)first[r.delta]=w;
                    if(argc>1)assert(previous.erase({n,w,0,0})==1);
                }
            }while(next_permutation(pi.begin(),pi.end()));
        }
        cout<<n<<","<<orbits<<","<<N<<","<<C<<","<<P<<","<<d[0]<<","<<d[1]<<","<<first[0]<<","<<first[1]<<endl;
    }
    assert(previous.empty());
}
