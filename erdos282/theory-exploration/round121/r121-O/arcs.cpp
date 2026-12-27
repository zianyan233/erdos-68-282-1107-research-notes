// SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
// Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
#include <algorithm>
#include <iostream>
#include <numeric>
#include <vector>
#include <cstdint>
using namespace std;
using ll=long long;
int N,maxL;
vector<vector<int>> I,QR;
vector<vector<pair<int,int>>> pr;
int odd(int x){return x>>__builtin_ctz(x);}
bool can(int a,int b,int c){
 return c>1&&gcd(c,odd(a))==1&&gcd(b,c)==1&&
 ((b&1)||((a*c+1)%(b%4?4:8)==0));
}
int prod(ll a,ll b,int q){return int(a*b%q);}
int sq(ll a,int q){return prod(a,a,q);}
int rho(int a,int b,int c,int q){
 int t=prod(-b%q,sq(b,q),q);
 return (prod(t,I[q][sq(4*a,q)],q)+q)%q;
}
int rho3(int a,int b,int c,int q){
 int t=prod(sq(b,q),sq(b*b-4*a*c,q),q);
 return (q-prod(t,I[q][prod(sq(sq(4*a,q),q),c,q)],q))%q;
}
bool pre(int a,int b,int c,int p){
 return QR[p][(sq(b,p)-prod(2*a,c,p)+p)%p];
}
int V[300];ll starts=0,calls=0,cycles=0;
void dfs(int h){
 calls++;
 int a=V[h-4],b=V[h-3],c=V[h-2],d=V[h-1];
 int mod=(d&1)?2:(d%4?4:8);
 int L[1024]={0},sz=1;
 if(!(d&1))L[0]=mod-c%mod;
 for(auto pair:pr[d]){int p=pair.first,q=pair.second;
  int x=-1,y=-1;
  if(pre(a,b,c,p)) x=rho(b,c,d,q);
  if(a%p&&(h==4||pre(V[h-5],a,b,p))) y=rho3(a,b,c,q);
  if(y==0||y==x)y=-1;
  if(x<0)swap(x,y);
  if(x<0)return;
  for(int j=0;j<sz;j++){
   int l=L[j];
   auto lift=[&](int r){return l+mod*prod((r-l%q+q)%q,I[q][mod%q],q);};
   L[j]=lift(x);
   if(y>=0)L[j+sz]=lift(y);
  }
  if(y>=0)sz*=2;
  mod*=q;
 }
 for(int j=0;j<sz;j++){
  for(int e=L[j];e<2*d&&e<=N;e+=mod){
   if(e<V[0]||!can(c,d,e))continue;
   V[h]=e;
   if(h>=maxL&&e!=V[h-maxL])continue;
   if(h==maxL+3){
    cycles++;
    if(cycles<10000){
     for(int l=0;l<h-3;l++)cout<<(l?" ":"")<<V[l];
     cout<<"\n";
    }
    continue;
   }
   if(h+1<maxL+4)dfs(h+1);
  }
 }
}
int main(int argc,char**argv){
 N=atoi(argv[1]);maxL=atoi(argv[2]);
 I.assign(N+1,vector<int>(N+1));QR=I;pr.resize(N+1);
 for(int i=3;i<=N;i+=2)for(int j=1;j<i;j++){
  for(int k=1;k<i;k++)if(j*k%i==1)I[i][j]=k;
  QR[i][j*j%i]=1;QR[i][0]=1;
 }
 for(int x=2;x<=N;x++){
  int v=odd(x);
  for(int p=3;v>1;p+=2)if(v%p==0){int q=1;while(v%p==0){q*=p;v/=p;}pr[x].push_back({p,q});}
 }
 for(int a=2;a<=N;a++)for(int b=a+1;b<2*a&&b<=N;b+=2)if(gcd(a,b)==1){
  for(int c=a;c<2*b&&c<=N;c+=2)if(can(a,b,c))
   for(int d=a+1;d<2*c&&d<=N;d+=2)if(can(b,c,d)){
    V[0]=a;V[1]=b;V[2]=c;V[3]=d;starts++;dfs(4);
   }
 }
 cerr<<N<<" "<<starts<<" "<<calls<<" "<<cycles<<"\n";
}
