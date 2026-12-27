// SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
// Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
// Independent first-stage implementation: direct modular squares, actual
// arbitrary fees, Kosaraju SCCs instead of Legendre symbols/squarefree arcs/Tarjan.
#include <algorithm>
#include <array>
#include <cassert>
#include <functional>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
constexpr int N=400,B=16;
struct E {int a,b,g;};
vector<int> prime,mod(N+1);
vector<E> arcs[N+1][N+1];
vector<int> out[(N+1)*B],in[(N+1)*B];
int cls[N+1][2*N],seen[(N+1)*B];
void fill(){
    for(int x=2;x<=N;x++){
        bool pr=true;
        for(int j=2;j<x;j++)if(x%j==0)pr=false;
        if(pr&&x%2)prime.push_back(x);
        int m=mod[x]=(x%2?x:2*x),ct=0;
        vector<int> squares;
        for(int j=1;j<m;j++)if(gcd(j,m)==1)squares.push_back(j*j%m);
        for(int j=1;j<m;j++)if(gcd(j,m)==1&&!cls[x][j]){
            assert(ct<B);
            int k=x*B+ct++;
            for(int z:squares)cls[x][j*z%m]=k;
        }
    }
    for(int x=2;x<=N;x++)for(int y=2;y<=N;y++){
        if((x+y)%2==0||gcd(x,y)>1)continue;
        for(int g=1;g*y<2*x;g+=2){
            int s=g;
            for(int k=1;k*k<=g;k++)if(g%(k*k)==0)s=g/(k*k);
            if(gcd(x,g)!=1||gcd(y,s)!=1)continue;
            int a=cls[x][g*y%mod[x]],b=cls[y][(mod[y]-x*s%mod[y])%mod[y]];
            assert(a&&b);
            arcs[x][y].push_back({a,b,g});
        }
    }
}
bool check(vector<int> S){
    vector<int> H,touch,order;
    for(int x=2;x<=N;x++){
        int y=x;
        while(y%2==0)y/=2;
        for(int p:S)while(y%p==0)y/=p;
        if(y==1)H.push_back(x);
    }
    for(int x:H)for(int y:H)for(auto e:arcs[x][y]){
        bool ok=true;
        for(int p:S)if(p*p>=N&&e.g%p==0)ok=false;
        if(!ok)continue;
        if(out[e.a].empty()&&in[e.a].empty())touch.push_back(e.a);
        if(out[e.b].empty()&&in[e.b].empty())touch.push_back(e.b);
        out[e.a].push_back(e.b);in[e.b].push_back(e.a);
    }
    auto first=[&](auto&& self,int x)->void{
        if(seen[x])return;
        seen[x]=1;
        for(int u:out[x])self(self,u);
        order.push_back(x);
    };
    for(int x:touch)first(first,x);
    reverse(order.begin(),order.end());
    bool live=false;
    for(int x:order)if(seen[x]){
        vector<int> todo={x};
        seen[x]=0;
        int m=1;
        for(unsigned j=0;j<todo.size();j++){
            int y=todo[j];
            m=lcm(m,gcd(y/B,accumulate(S.begin(),S.end(),1,multiplies<int>())));
            for(int u:in[y])if(seen[u]){
                seen[u]=0;
                todo.push_back(u);
            }
        }
        if(todo.size()>=2&&m==accumulate(S.begin(),S.end(),1,multiplies<int>()))live=true;
    }
    for(int x:touch){out[x].clear();in[x].clear();}
    return live;
}
int main(){
    fill();assert(prime.size()==77);
    for(int p:prime){
        if(check({p}))cout<<p<<" \n";
        for(int q:prime)if(q>p){
            if(check({p,q}))cout<<p<<" "<<q<<" \n";
            for(int r:prime)if(r>q&&check({p,q,r}))cout<<p<<" "<<q<<" "<<r<<" \n";
        }
    }
}
