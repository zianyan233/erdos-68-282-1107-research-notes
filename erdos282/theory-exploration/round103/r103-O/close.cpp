// SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
// Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <set>
#include <tuple>
#include <vector>
#include <unordered_map>
#include <string>
using namespace std;
using ll=long long;
using VI=vector<int>;
int inv(int a,int b){int s=1,t=0,m=b;while(b){int q=a/b;a-=b*q;swap(a,b);s-=q*t;swap(s,t);}return (s%m+m)%m;}
int qpart(int n,int p){int q=1;while(n%p==0){q*=p;n/=p;}return q;}
struct Edge{int x,r,y,g;VI adj;};
vector<Edge> rows;
struct hashv{
 size_t operator()(const VI& k) const{size_t z=1; for(int x:k)z^=x+0x9e3779b97f4a7c15ULL+(z<<6)+(z>>2);return z;}
};
struct Prime{
 int p,cap;map<int,int> starts;
 vector<VI> lists;
 unordered_map<VI,int,hashv> index;
 unordered_map<ll,int> cache;
 Prime(int pr,int K):p(pr),cap(K){
   put(VI{});VI start,reset;
   for(int i=1;i<p;i++) {start.push_back(i); reset.push_back(p+i);}
   if(pr==2){start.clear();for(int i=1;i<K;i+=2)start.push_back(i+K);}
   put(start);put(reset);
   for(int d=p;d<K;d*=p){
      VI u;for(int j=1;j<K/d;j++)if(j%p)u.push_back(K/d+j);
      starts[d]=put(std::move(u));
   }
 }
 int put(VI list){
   sort(list.begin(),list.end());list.erase(unique(list.begin(),list.end()),list.end());
   auto e=index.emplace(list,lists.size()); if(e.second) lists.push_back(std::move(list));return e.first->second;
 }
 int go(int id,int e){
   ll key=((ll)e<<32)|id;
   auto it=cache.find(key);if(it!=cache.end())return it->second;
   auto &E=rows[e];int q=qpart(E.x,p);
   VI out;
   for(int w:lists[id]){
     if(w<p){
       if(q>1){if((w+E.r)%p==0){cache[key]=starts[q];return starts[q];}}
       else if((w+E.r)%p)out.push_back((ll)w*(w+E.r)%p*inv(E.x*E.g%p,p)%p);
       continue;
     }
     int m=p;while((ll)m*p<=w)m*=p;int a=w-m;
     if(m<=q||(a+E.r)%q)continue;
     int r=(m/q)*min((ll)gcd(2*a+E.r,m), (ll)cap/(m/q));
     if(p==2&&(2*a+E.r)%(2*m)==m)r=min(2*r,cap);
     int z=(ll)a*(a+E.r)/q%r*inv((ll)(E.x/q)*E.g%r,r)%r;
     if(z%p)out.push_back(z+r);
   }
   int n=put(std::move(out));if(cache.size()<2000000)cache.emplace(key,n);return n;
 }
};
vector<Prime> P;
int N;
bool square(int u,int y){
 if(y%2==0 && (u-1)%gcd(2*y,8))return false;
 for(auto &a:P)if(a.p!=2&&y%a.p==0){int p=a.p,r=(u%p+p)%p;int k=1;while(k<p&&k*k%p!=r)++k;if(k==p)return false;}
 return true;
}
void build(){
 vector<int> supported(2*N,1);
 vector<VI> from(N+1);
 for(int i=1;i<2*N;i++){
   int g=i/qpart(i,2);for(auto &a:P)g/=qpart(g,a.p);supported[i]=g;
 }
 for(int x=2;x<=N;x++)if(supported[x]==1){
   bool valid=true;for(auto &a:P)if(qpart(x,a.p)>=a.cap)valid=false;
   if(!valid)continue;
   for(int r=1+x%2;r<2*x;r+=2)if(gcd(r,x)==1){
     int g=supported[r],y=r/g;if(y<2||y>N)continue;
     from[x].push_back(rows.size());rows.push_back({x,r,y,g,{}});
   }
 }
 for(auto &e:rows)for(int j:from[e.y]){
    auto &f=rows[j]; if(square(-int((ll)e.x*e.g*f.r%(8*e.y)),e.y))e.adj.push_back(j);
 }
 // Repeated removal of sinks.
 bool ch=true;while(ch){ch=false;
 for(auto &e:rows)if(!e.adj.empty()){
   auto &v=e.adj;v.erase(remove_if(v.begin(),v.end(),[](int i){return rows[i].adj.empty();}),v.end());if(v.empty())ch=true;
 }}
}
unordered_map<VI,int,hashv> visited;
int best=0;ll capnodes=0;
VI traj,bw;
int search(VI s){
 auto res=visited.emplace(s,traj.size());
 if(!res.second){
   if(res.first->second<0)return 0;
   printf("CYCLE %d %d\n",res.first->second,(int)traj.size());
   for(int i=res.first->second;i<(int)traj.size();i++){auto &e=rows[traj[i]];printf("%d:%d ",e.x,e.g);}puts("");return 1;
 }
 if((ll)visited.size()>capnodes || traj.size()>=1800)return 2;
 if((int)traj.size()>best){best=traj.size();bw=traj;}
 int t=s.back();traj.push_back(t);
 VI ns=s;bool ok=true;
 for(int i=0;i<(int)P.size();++i){ns[i]=P[i].go(s[i],t);if(!ns[i]){ok=false;break;}}
 if(ok)for(int j:rows[t].adj){
   ns.back()=j;int r=search(ns);if(r)return r;
 }
 traj.pop_back();visited[s]=-1;return 0;
}
int main(int argc,char**argv){
 N=atoi(argv[1]);capnodes=atoll(argv[2]);int cap=atoi(argv[3]);
 P.emplace_back(2,256);
 for(int i=4;i<argc;i++){
   int p=atoi(argv[i]),K=p*p;while((ll)K*p<=cap&&K<100)K*=p;P.emplace_back(p,K);
 }
 build();
 VI s(P.size()+1,1);int outcome=0;
 for(int t=0;t<(int)rows.size();t++)if(!rows[t].adj.empty()&&rows[t].x%P.back().p==0){
   s.back()=t;outcome=search(s);if(outcome)break;
 }
 printf("result %d, edges %zu nodes %zu depth %d, sets",outcome,rows.size(),visited.size(),best);
 for(auto &p:P)printf(" %zu",p.lists.size());puts("");for(int r:bw)printf(" %d:%d",rows[r].x,rows[r].g);puts("");
}
