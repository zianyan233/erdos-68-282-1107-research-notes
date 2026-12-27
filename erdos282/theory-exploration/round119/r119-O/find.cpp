// SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
// Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using ll=long long;
int N; vector<int> lf;
struct Row{
 int g[4];int j;
};
ll trials=0,tested=0,triples=0,candidates=0;
int ord(int x){return __builtin_ctz(x);}
int odd(int x){return x>>ord(x);}
bool wheel(int x,int y,int z,int f,int g){
 if(y%2==0) return (ll(x)*z*f*g+1)%(y%4?4:8)==0;
 return true;
}
int mul(ll a,ll b,int p){return a*b%p;}
int sq(ll a,int p){return mul(a,a,p);}
int cube(int a,int p){return mul(sq(a,p),a,p);}
bool gate(int x, int u,int v,int w,int g){
 for(int z=odd(x);z>1;){
  int p=lf[z],q=1;
  do{q*=p;z/=p;}while(z%p==0);
  int a=u%q,b=v%q,c=w%q;
  // b^2(b^2-4ac)^2+256 g a^5 c OR c^3+16 g a b^2
  if((cube(c,q)+16LL*g*mul(a,sq(b,q),q))%q==0) continue;
  if((mul(sq(b,q),sq(sq(b,q)-4LL*mul(a,c,q),q),q)+
      256LL*g*mul(mul(sq(a,q),cube(a,q),q),c,q))%q) return false;
 }
 return true;
}
void scan(Row r){
 int f=r.g[0],h=r.g[1],j=r.g[2],k=r.g[3];int G=f*h*j*k;
 int k1=f,k2=f*h,k3=f*h*j;
 vector<vector<vector<int>>> dict(N+1);
 vector<vector<int>> inv(N+1);
 for(int D=2;D<=N;D++)if(gcd(D,G)==1){
   int p=lf[odd(D)];
   if(p>1&&dict[p].empty()){
    auto &L=dict[p];L.resize(p);
    inv[p].resize(p);inv[p][1]=1;
    for(int v=2;v<p;v++)inv[p][v]=p-mul(p/v,inv[p][p%v],p);
    for(int t=1;t<p;t++){
     int t2=sq(t,p);
     for(int w=1;w<p;w++){
      if((mul(t2,sq(t2-4*w,p),p)+256LL*G*w)%p==0 ||
           (cube(w,p)+16LL*G*t2)%p==0)L[t].push_back(w);
     }
    }
   }
   int amin=max(2,D*k3/8+1),amax=min(N,(2*D-1)/k);
   for(int A=amin;A<=amax;A++)if((A+D)%2&&gcd(A,G*D)==1){
    int in=1,sc=1;
    if(p>1){in=mul(k1,inv[p][A%p],p);sc=mul(A,inv[p][k2%p],p);}
    int low=max(2,D*h*j/4+1),high=min(N,(2*A-1)/f);
    if((low+D)%2)low++;
    for(int B=low;B<=high;B+=2){
     if((B%4==0&&D%4==0)||!wheel(D,A,B,k,f))continue;
     if(p>1&&dict[p][mul(B,in,p)].empty())continue;
     if(gcd(B,A*G)!=1||gcd(B,odd(D))!=1)continue;
     triples++;
     int ca=max(2,D*j/2+1),cb=min(N,(2*B-1)/h);
     auto visit=[&](int u){
      int C=ca+(u-ca%p+p)%p;
      if((C+D)%2==0)C+=p;
      for(;C<=cb;C+=2*p){
       if((C%4==0&&A%4==0)||!wheel(A,B,C,f,h)||!wheel(B,C,D,h,j)||!wheel(C,D,A,j,k))continue;
       trials++;
       if(gcd(C,odd(A))!=1||gcd(C,B*G)!=1||gcd(C,D)!=1)continue;
       tested++;
       // Lift row heads to remove fees, with fourth return scaled by G.
       if(!gate(C,k3*D,G*A,G*k1*B,G))continue;
       if(!gate(B,k2*C,k3*D,G*A,G))continue;
       if(!gate(A,k1*B,k2*C,k3*D,G))continue;
       if(!gate(D,A,k1*B,k2*C,G))continue;
       cout<<A<<" "<<B<<" "<<C<<" "<<D<<" "<<f<<" "<<h<<" "<<j<<" "<<k<<"\n";candidates++;
      }
     };
     if(p>1)for(int w:dict[p][mul(B,in,p)])visit(mul(w,sc,p));else visit(0);
    }
   }
 }
}
int main(int argc,char**argv){
 N=atoi(argv[1]);lf.assign(N+1,1);
 for(int p=3;p<=N;p+=2)if(lf[p]==1)for(int j=p;j<=N;j+=p)lf[j]=p;
 for(int g:{3,5,7,9,11,13,15})scan({{1,1,1,g},0});
 for(int h:{3,5}){
  scan({{3,1,1,h},0});scan({{1,3,1,h},1});scan({{1,1,3,h},2});
 }
 cerr<<triples<<" "<<trials<<" "<<tested<<" "<<candidates<<"\n";
}
