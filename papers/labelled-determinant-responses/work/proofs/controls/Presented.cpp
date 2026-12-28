// Complete labelled search. Even degrees determine the last vertex.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
using namespace std;
static int n, N, A[8], re[256], im[256], h[256];
int wt(int x){return __builtin_popcount((unsigned)x);}
int edge(int i,int j){return (A[i]>>j)&1;}
bool completion(){
  int v[8]; fill(v,v+n,-1);
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)
    if(!edge(i,j) && wt(A[i]&A[j])%2)return false;
  for(int i=0;i<n;i++)if(v[i]<0){
    int Q[8],end=1;Q[0]=i;v[i]=0;
    for(int b=0;b<end;b++){
      int u=Q[b];
      for(int j=0;j<n;j++)if(edge(u,j)){
        int p=v[u]^1^(wt(A[u]&A[j])%2);
        if(v[j]<0){v[j]=p;Q[end++]=j;}
        else if(v[j]!=p)return false;
      }
    }
  }
  return true;
}
// The determinant mod 2 is the parity of perfect matchings including loops.
// Longer cycles cancel by reversing the first long cycle.
int presented(){
  re[0]=1;fill(im,im+N,0);
  for(int m=1;m<N;m++){
    int i=__builtin_ctz(m),t=m^(1<<i),s=0;
    for(int j=t&A[i];j;j&=j-1)s^=re[t^(j&-j)];
    re[m]=s;
  }
  reverse(re,re+N);
  for(int b=1;b<N;b*=2)for(int u=0;u<N;u+=2*b)
    for(int j=u;j<u+b;j++)re[j+b]^=re[j];
  // Tensor product of [[1,i],[i,1]] over Gaussian integers.
  for(int b=1;b<N;b*=2)for(int u=0;u<N;u+=2*b)
    for(int j=u;j<u+b;j++){
      int a=re[j],c=im[j],f=re[j+b],g=im[j+b];
      re[j]=a-g;im[j]=c+f;re[j+b]=f-c;im[j+b]=g+a;
    }
  for(int x=0;x<N;x++){
    int z=re[x]*re[x]+im[x]*im[x],r=(int)sqrt(z);
    while((r+1)*(r+1)<=z)r++;
    while(r*r>z)r--;
    if(r*r!=z)return 1;
    h[x]=(r%4==1?(r-1)/4:-(r+1)/4)&3;
  }
  for(int x=0;x<N;x++)if(h[x]!=h[N-1-x])return 2;
  for(int x=0;x<N;x++)for(int i=0;i<n;i++)for(int j=0;j<i;j++){
    int a=1<<i,b=1<<j,s=edge(i,j)*(((x>>i)^(x>>j))&1?-1:1);
    if((h[x^a]+h[x^b]-h[x]-h[x^a^b]-s)%4)return 3;
  }
  return 0;
}
int main(int argc,char**argv){
  int maxn=argc>1?atoi(argv[1]):7;
  if(maxn<0||maxn>8)return 2;
  puts("n,all_loopless,even,completion,presented,nonsquare,mirror_fail,mixed_fail,P_only,C_only");
  for(n=0;n<=maxn;n++){
    N=1<<n;int count=n<2?1:1<<((n-1)*(n-2)/2);
    int c=0,r[4]={},po=0,co=0;
    for(int z=0;z<count;z++){
      fill(A,A+n,0);int k=0;
      for(int i=0;i<n-1;i++)for(int j=0;j<i;j++)if((z>>k++)&1){
        A[i]|=1<<j;A[j]|=1<<i;
      }
      for(int i=0;i<n-1;i++)if(wt(A[i])%2){
        A[i]|=1<<(n-1);A[n-1]|=1<<i;
      }
      bool b=completion();int p=presented();c+=b;r[p]++;
      if(b!=(p==0)){
        po+=!b;co+=b;fprintf(stderr,"%d,%d,%d,%d\n",n,z,b,p);
      }
    }
    printf("%d,%d,%d,%d,%d,%d,%d,%d,%d,%d\n",n,1<<(n*(n-1)/2),count,c,r[0],r[1],r[2],r[3],po,co);fflush(stdout);
  }
}
