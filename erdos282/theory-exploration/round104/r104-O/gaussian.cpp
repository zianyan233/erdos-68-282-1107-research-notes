// SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
// Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
#include <algorithm>
#include <cmath>
#include <numeric>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;
using ll=long long;
using V=vector<int>;
int inv(int a,int b){int s=1,t=0,m=b;while(b){int q=a/b;a-=b*q;swap(a,b);s-=q*t;swap(s,t);}return (s%m+m)%m;}
struct Factor{int p,w;};
struct Head{
 int u=0,dy=0;
 vector<Factor> fac;
 V oddiv;
};
vector<Head> H;int N,H0,K;
struct State{
 int x,t,n;
 bool operator==(const State& o) const{return x==o.x&&t==o.t&&n==o.n;}
};
struct Hash{
 size_t operator()(const State& s) const{return 1000003ULL*(s.n*10331ULL+s.t)+s.x;}
};
struct Mark {State s;int g,r;};
vector<Mark> path;
unordered_set<State,Hash> live;
bool split(int d,int p){
 if(!d)return false;
 while(d%p==0){d/=p;if(d%p)return false;d/=p;}
 int a=(d%p+p)%p,r=1;
 for(int k=p/2;k;k/=2,a=a*a%p)if(k&1)r=r*a%p;
 return r==1;
}
int residue(int x,int t,int n){
 auto &h=H[x];int d=t*t-4*n;ll r=0;
 for(auto F:h.fac){
   int p=F.p,b=t%p;if(b<0)b+=p;
   if(n%p==0){if(n%(p*p)||!b)return -1;}
   else {if(d%(p*p))return -1;if(b&1)b+=p;b>>=1;}
   if(!split(d,p))return -1;
   r+=(ll)(p-b)*F.w;
 }
 return int(r%h.u);
}
ll checks=0,viable=0,hits=0,starts=0;
int mxdep=0;
bool angular(int a,int g,int y,int r){
 int v=-int((ll)a*g*r%(8*y));
 if(y%2==0&&(v-1)%gcd(2*y,8))return false;
 for(auto F:H[y].fac)if(!split(v,F.p))return false;
 return true;
}
void print(){
 ++hits;
 printf("cycle");
 for(auto m:path)printf(" %d:%d:%d:%d",m.s.x,m.s.t,m.s.n,m.g);
 puts("");
}
void rec(State s){
 ++checks;
 int x=s.x,t=s.t,n=s.n,d=t*t-4*n;
 int a=residue(x,t,n);if(a<0)return;
 ++viable;mxdep=max(mxdep,(int)path.size());
 if(!path.empty() && path[0].s==s){
    auto m=path.back();if(path.size()>2&&angular(m.s.x,m.g,x,path[0].r))print();
    return;
 }
 if((int)path.size()>=K||!live.insert(s).second)return;
 if((a+x)%2==0)a+=H[x].u;
 for(int r=a;r<2*x;r+=2*H[x].u){
  if(r<=0||t+r==0)continue;
  if(!path.empty()){auto m=path.back();if(!angular(m.s.x,m.g,x,r))continue;}
  ll A=(ll)t*(t+r)-2*n,B=(ll)n*(n+r*t+r*r);
  for(int g:H[r].oddiv){
    int y=r/g;if(y<2||y>N||!H[y].u||((y&1)?y<H0:y*2<=H0))continue;
    ll z=(ll)x*g;
    if(A%z||B%(z*z))continue;
    ll u=A/z,v=B/(z*z);
    if(v<=0||v>=16*y*y||u>=4*y||u*u>=4*v)continue;
    path.push_back({s,g,r});rec({y,(int)u,(int)v});path.pop_back();
  }
 }
 live.erase(s);
}
void init(){
 H.resize(2*N+2);
 for(int i=1;i<=2*N;i++){
   int t=i;while(!(t&1))t/=2;
   int a=i/t;if(a>4)continue;
   H[i].dy=a;H[i].u=t;int rem=t;
   for(int p=3;p<=rem;p+=2)if(rem%p==0){
      rem/=p;if(rem%p==0){H[i].u=0;break;}
      H[i].fac.push_back({p,(t/p)*inv(t/p,p)});
   }
 }
 for(int g=1;g<=2*N;g+=2)for(int r=g;r<=2*N;r+=g)H[r].oddiv.push_back(g);
}
void anchor(int x){
 H0=x;
 for(int r=2;r<2*x;r+=2){
   if(gcd(r,x)!=1)continue;
   bool ok=false;
   for(int g:H[r].oddiv)if(r/g<=N&&H[r/g].u&&2*(r/g)>x)ok=true;
   if(!ok)continue;
   for(int X:H[x].oddiv){
      int A=x/X;int a2=A*A;
  
      // t == -r (X) and -2r (A)
      int first=(-r-X*((ll)r*inv(X%A,A)%A))%x;
      if(first<0)first+=x;
      for(int t=first-8*x;t<4*x;t+=x){
        // n multiple X^2, 4n == t*t mod A^2
        int n0=(ll)t*t%a2*inv((4LL*X*X)%a2,a2)%a2*X*X;
        for(int n=n0;n<16*x*x;n+=x*x){
          if(4*n<=t*t)continue;
          ++starts;rec({x,t,n});
        }
      }
   }
 }
}
int main(int argc,char**argv){
 int L=atoi(argv[1]),R=atoi(argv[2]);N=atoi(argv[3]);K=atoi(argv[4]);init();
 for(int x=L|1;x<=R;x+=2)if(H[x].u)anchor(x);
 fprintf(stderr,"anchors %lld checks %lld viable %lld depth %d hits %lld\n",starts,checks,viable,mxdep,hits);
}
