// SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
// Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
// Head-turn characters in a compressed directed graph.
#include <array>
#include <cassert>
#include <numeric>
#include <iostream>
#include <vector>
#include <algorithm>
#include <functional>
using namespace std;
constexpr int L=64;
struct Edge {int a,b,s;};
int N;
vector<int> primes;
vector<vector<int>> fac;
vector<vector<vector<Edge>>> pairE;
vector<vector<int>> V;
vector<int> ix,low;
vector<char> on;
int leg(int z,int p){
    int u=(z%p+p)%p,e=(p-1)/2,r=1;
    while(e){
        if(e%2)r=r*u%p;
        u=u*u%p;e/=2;
    }
    assert(r==1||r==p-1);
    return r==1?0:1;
}
int mask(int x,int z){
    int n=0;
    for(int p:fac[x])n=n*2+leg(z,p);
    if(x%2==0){
        int m=gcd(2*x,8);
        n=(m/2)*n+((z%m+m)%m-1)/2;
    }
    assert(n>=0&&n<L);
    return L*x+n;
}
void prep(){
    fac.resize(N+1);
    for(int p=3;p<=N;p+=2)if(fac[p].empty()){
        primes.push_back(p);
        for(int i=p;i<=N;i+=p)fac[i].push_back(p);
    }
    pairE.resize(N+1,vector<vector<Edge>>(N+1));
    for(int x=2;x<=N;x++)for(int y=2;y<=N&&y<2*x;y++){
        if((x+y)%2==0||gcd(x,y)>1)continue;
        for(int s=1;s*y<2*x;s+=2){
            if(gcd(s,x*y)!=1)continue;
            bool sqfree=true;
            for(int p:fac[s])if(s%(p*p)==0)sqfree=false;
            if(!sqfree)continue;
            pairE[x][y].push_back({mask(x,y*s),mask(y,-x*s),s});
        }
    }
    V.resize((N+1)*L);ix.resize(V.size());low.resize(V.size());on.resize(V.size());
}
bool feasible(vector<int> S){
    vector<int> H(1,1),T={2};
    int d=1;
    for(int p:S){
        T.push_back(p);
        if(p*p>=N)d*=p;
    }
    for(int p:T){
        int n=(int)H.size();
        for(int i=0;i<n;i++)for(int x=H[i]*p;x<=N;x*=p)H.push_back(x);
    }
    H.erase(H.begin());
    vector<int> active;
    for(int x:H)for(int y:H)for(Edge e:pairE[x][y])if(gcd(e.s,d)==1){
        if(V[e.a].empty())active.push_back(e.a);
        V[e.a].push_back(e.b);
    }
    vector<int> stack,visited;
    bool live=false;
    function<void(int)> visit=[&](int u){
        visited.push_back(u);ix[u]=low[u]=visited.size();stack.push_back(u);on[u]=1;
        for(int v:V[u]){
            if(!ix[v]){visit(v);low[u]=min(low[u],low[v]);}
            else if(on[v])low[u]=min(low[u],ix[v]);
        }
        if(low[u]==ix[u]){
            int count=0,c=0,v;
            do{
                v=stack.back();stack.pop_back();on[v]=0;count++;
                for(unsigned j=0;j<S.size();j++)if((v/L)%S[j]==0)c|=1<<j;
            }while(v!=u);
            if(count>1&&c==(1<<S.size())-1)live=true;
        }
    };
    for(int x:active)if(!ix[x])visit(x);
    for(int x:visited)ix[x]=0;
    for(int x:active)V[x].clear();
    return live;
}
int main(int argc,char**argv){
    N=argc>1?atoi(argv[1]):400;
    if(N<3||N>1000)return 1;
    prep();
    int good[4]={};
    vector<int>S;
    function<void(int)> loop=[&](int i){
        if(!S.empty()&&feasible(S)){
            good[S.size()]++;
            for(int p:S)cout<<p<<" ";
            cout<<"\n";
        }
        if(S.size()==3)return;
        for(int j=i;j<int(primes.size());j++){
            S.push_back(primes[j]);loop(j+1);S.pop_back();
        }
    };
    loop(0);
    cerr<<good[1]<<" "<<good[2]<<" "<<good[3]<<"\n";
}
