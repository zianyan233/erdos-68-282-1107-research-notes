// SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
// Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
using I=long long;
struct Part{int p,z;};
int N;
vector<vector<Part>> ps;
int v2(int n){return __builtin_ctz(n);}
int odd(int n){return n>>v2(n);}
int pw(I b,int e,int m){
 I a=1;b%=m;
 for(;e;e>>=1,b=b*b%m)if(e&1)a=a*b%m;
 return int(a>=0?a:a+m);
}
bool square(int x,int n){
 for(const Part& t:ps[n])if(pw(x,t.p/2,t.p)!=1)return false;
 return true;
}
struct Arm{int b;vector<int>A;};
struct Gate{
 I m,c,d,ic,id,i4;
 int p,phi;
 I inv(int x)const{return pw(x,phi-1,m);}
 Gate(int cc,int dd,Part f):m(f.z*f.z),c(cc),d(dd),p(f.p),phi((m/p)*(p-1)){
   ic=inv(c);id=inv(d);i4=inv(4);
 }
 array<I,4> centers(I e)const{
   I a=((m-d*d%m)*ic%m*i4)%m;
   a=a*(a+e)%m*id%m;
   I b=((m-e*e%m)*id%m*i4)%m;
   I ie=inv(e);
   a=a*(a+d)%m*ie%m;
   b=b*(b+d)%m*ie%m;
   I g=((m-d*d%m)*ie%m*i4)%m;
   return {a*(a+c)%m*id%m,b*(b+c)%m*id%m,g*(g+c)%m*id%m,(m-c*c%m)*id%m*i4%m};
 }
 bool test(I b,I a,const array<I,4>&cs)const{
   for(I u:cs){
    if(u%p==0)continue;
    I r=u*(u+b)%m*ic%m;
    if((r+a)%p)continue;
    I w=r*(r+a)%m;
    if((w-b*u)%m==0 || (w+b*u)%m==0)return true;
   }
   return false;
 }
};
bool all(int a,int b,int c,int d,int e){
 for(auto f:ps[b]){
  // If p also divides e this particular formula is not a gate.
  if(e%f.p==0)continue;
  Gate t(c,d,f);
  if(!t.test(b,a,t.centers(e)))return false;
 }
 return true;
}
I ct[5];
bool hit(int c,int b,int a,int d,Part f){
 int p=f.p;
 if(a%p==0)return false;
 I m=1LL*p*p;
 auto inv=[&](int x){return pw(x,p*(p-1)-1,m);};
 I ib=inv(b),ia=inv(a),i4=inv(4);
 I y=(m-1LL*a*a%m)*ib%m*i4%m;
 y=y*(y+b)%m*ia%m;
 I z=(m-1LL*b*b%m)*ia%m*i4%m;
 for(I u:{y,z}){
  I r=u*(u+c)%m*ib%m;
  if((r+d)%p==0)return true;
 }
 return false;
}
bool center_ok(int c,int b,int a,int d,int e){
 for(auto f:ps[c])if(!hit(c,b,a,d,f)&&!hit(c,d,e,b,f))return false;
 return true;
}
bool apex_ok(int a,int b,int c,int d,int e){
 for(auto f:ps[a]){
  int p=f.p;
  if(c%p==0||d%p==0||e%p==0)continue;
  int H[]={a,b,c,d,e,d,c,b,a};bool good=false;
  // A critical center just after this hit and before the next.
  for(int j=1;j<=6&&!good;++j){
    I y=(p-H[j+1]%p)*pw(2,p-2,p)%p;
    for(int k=j;k<=7;++k)y=y*(y+H[k+1])%p*pw(H[k],p-2,p)%p;
    good=((y+b)%p==0);
  }
  if(!good)return false;
 }
 return true;
}
void scan(int c){
 vector<Arm> L;
 for(int b=(c/2+2)/2*2;b<=N&&b<2*c;b+=2){
  if(gcd(b,c)!=1)continue;
  vector<int>A;
  for(int a=5;a<=N&&a<2*b;a+=4){
    if(b>=2*a||(a*c+1)%gcd(8,2*b)||!square(-1,a)||!square(-a*c,b))continue;
    A.push_back(a);
  }
  if(!A.empty())L.push_back({b,A});
 }
 for(auto &B:L)for(auto &D:L){
  int b=B.b,d=D.b;
  if(odd(b)<odd(d)||gcd(odd(b),d)!=1||!square(-b*d,c))continue;
  if(v2(b)>1&&v2(d)>1&&(v2(b)>2||v2(d)>2))continue;
  for(int e:D.A){
    vector<Gate>G;vector<array<I,4>>U;
    for(Part f:ps[b])if(e%f.p!=0){
      G.emplace_back(c,d,f);U.push_back(G.back().centers(e));
    }
    for(int a:B.A){
      ++ct[0];
      bool good=true;
      for(int j=0;j<(int)G.size();j++)if(!G[j].test(b,a,U[j])){good=false;break;}
      if(!good)continue;
      ++ct[1];
      if(!all(e,d,c,b,a))continue;
      ++ct[2];
      if(!center_ok(c,b,a,d,e))continue;
      ++ct[3];
      if(!apex_ok(a,b,c,d,e)||!apex_ok(e,d,c,b,a))continue;
      ++ct[4];
      printf("%d %d %d %d %d\n",a,b,c,d,e);
    }
  }
 }
}
int main(int argc,char**argv){
 N=atoi(argv[1]);assert(5<=N&&N<=4000);
 ps.resize(N+1);
 for(int n=2;n<=N;n++){
  int u=odd(n);
  for(int p=3;p<=u;p+=2)if(u%p==0){
    int z=1;while(u%p==0){u/=p;z*=p;}
    ps[n].push_back({p,z});
  }
  reverse(ps[n].begin(),ps[n].end());
 }
 for(int c=3;c<=N;c+=4)scan(c);
 for(I v:ct)fprintf(stderr,"%lld ",v);fprintf(stderr,"\n");
}
