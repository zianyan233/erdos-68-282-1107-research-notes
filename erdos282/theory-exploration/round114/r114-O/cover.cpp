// SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
// Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
// Candidate search only. Keep all raw gap children of the low-precision dyadic cylinder.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using ll=long long;
using VI=vector<int>;
struct Row{int x,r,g,y;};
struct Option{VI child;};
struct Graph {
    int N,H,V;
    VI P;
    vector<Row>E;
    vector<vector<Option>> opt;
    VI alive;
    int external(int n)const{
        while(!(n%2))n/=2;
        for(int p:P)while(n%p==0)n/=p;
        return n;
    }
    bool allowed(int n)const{
        if(n<2||n>N||external(n)!=1||n%(1<<(V+1))==0)return false;
        for(int p:P){int q=p;while((ll)q*p<=H/p)q*=p;if(n%(q*p)==0)return false;}
        return true;
    }
    bool angle(int k,int y)const{
        if(y%2==0)return (k-1)%gcd(8,2*y)==0;
        for(int p:P)if(y%p==0){
            int z=(k%p+p)%p;
            int j=1;while(j<p&&j*j%p!=z)j++;
            if(j==p)return false;
        }
        return true;
    }
    void build(){
        vector<VI> indx(N+1);
        for(int x=2;x<=N;x++)if(allowed(x)){
            indx[x].assign(2*x,-1);
            for(int r=1+x%2;r<2*x;r+=2)if(gcd(x,r)==1){
                int g=external(r),y=r/g;
                if(!allowed(y))continue;
                indx[x][r]=int(E.size());E.push_back({x,r,g,y});
            }
        }
        opt.resize(E.size());
        for(int i=0;i<int(E.size());i++){
            auto [x,r,g,y]=E[i];
            int step=2*y;
            while(!(step%16))step/=2;
            for(int u=1+y%2;u<step;u+=2)if(gcd(y,u)==1 && angle(-int((ll)x*g*u%(8*y)),y)){
                VI a;
                for(int b=u;b<2*y;b+=step){
                    int e=indx[y][b];if(e<0){a.clear();break;}a.push_back(e);
                }
                if(!a.empty())opt[i].push_back({std::move(a)});
            }
        }
        alive.resize(E.size()); iota(alive.begin(),alive.end(),0);
    }
    void trim(){
        VI incoming(E.size());
        bool changed=true;
        while(changed){
            changed=false;
            for(int i:alive){
                auto &v=opt[i];
                v.erase(remove_if(v.begin(),v.end(),[&](auto &a){
                    for(int j:a.child)if(opt[j].empty())return true;
                    return false;
                }),v.end());
            }
            for(int i:alive)incoming[i]=0;
            for(int i:alive)for(auto &a:opt[i])for(int j:a.child)incoming[j]++;
            for(int i:alive)if(!incoming[i])opt[i].clear();
            size_t old=alive.size();
            alive.erase(remove_if(alive.begin(),alive.end(),[&](int i){return opt[i].empty();}),alive.end());
            changed=old!=alive.size();
        }
    }
    void stats(){
        size_t arcs=0,branches=0;
        for(int i:alive)for(auto &a:opt[i]){arcs++;branches+=a.child.size()>1;}
        cout<<alive.size()<<"/"<<arcs<<"/"<<branches<<" ";
    }
    static int inverse(int a,int m){
        int x=1,y=0,d=m;
        while(d){int q=a/d;a-=q*d;swap(a,d);x-=q*y;swap(x,y);}
        assert(a==1);return (x%m+m)%m;
    }
    int step(const Row &e,int p,int w,int maxmod){
        int m=p;while((ll)m*p<=w)m*=p;
        int a=w-m,q=1;while(!(e.x%(q*p)))q*=p;
        if(m<=q||(a+e.r)%q)return -1;
        int h=min((ll)maxmod,(ll)m/q*gcd(2*a+e.r,m));
        int b=(ll)a*(a+e.r)/q%h*inverse((ll)e.x/q*e.g%h,h)%h;
        return b%p?b+h:-1;
    }
    bool project(int p){
        int m=p*p;while((ll)m*p<=H)m*=p;
        VI all;
        for(int h=p;h<=m;h*=p)for(int a=1;a<h;a++)if(a%p)all.push_back(a+h);
        VI id(2*m,-1);for(int i=0;i<int(all.size());i++)id[all[i]]=i;
        vector<VI> f(E.size());
        vector<vector<unsigned char>> ok(E.size());
        for(int i:alive){
            f[i].reserve(all.size());
            for(int w:all){int b=step(E[i],p,w,m);f[i].push_back(b<0?-1:id[b]);}
            ok[i].assign(all.size(),1);
        }
        bool changed=true,ever=false;
        while(changed){
            changed=false;
            for(int i:alive){
                vector<unsigned char> now(all.size());
                auto &v=opt[i];
                int n=v.size();
                v.erase(remove_if(v.begin(),v.end(),[&](auto &a){
                    bool any=false;
                    for(int k=0;k<int(all.size());k++)if(ok[i][k]){
                        bool accept=true;
                        for(int j:a.child){
                            int l=f[j][k];
                            if(l<0||!ok[j][l]){accept=false;break;}
                        }
                        if(accept)any=now[k]=1;
                    }
                    return !any;
                }),v.end());
                ever|=int(v.size())!=n;
                if(now!=ok[i]){changed=true;ok[i].swap(now);}
            }
        }
        return ever;
    }
};
#include <unordered_map>
struct KeyHash{
    size_t operator()(const VI& v)const{
        size_t h=1;for(auto x:v)h=(h^(x+0x9e3779b9))*0x100000001b3ULL;
        return h;
    }
};
struct Image{
    Graph &G;
    int p,m,full=-1;
    vector<VI> dom;
    unordered_map<VI,int,KeyHash> ids;
    unordered_map<ll,int> cache;
    int add(VI a){
        sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());
        auto t=ids.emplace(a,dom.size());
        if(t.second)dom.push_back(std::move(a));
        return t.first->second;
    }
    Image(Graph&g,int prime):G(g),p(prime),m(p*p){
        while((ll)m*p<=G.H)m*=p;
        add({});
        VI a;
        if(m==p*p){
            for(int w=1;w<p;w++)a.push_back(w);
            add(a);
            for(int&w:a)w+=p;
            full=add(a);
        }else{
            for(int w=1;w<m;w++)if(w%p)a.push_back(m+w);
            add(a);
        }
    }
    int go(int i,int e){
        ll key=((ll)e<<32)|i;
        auto hit=cache.find(key);if(hit!=cache.end())return hit->second;
        VI out;
        const auto &R=G.E[e];
        for(int w:dom[i]){
            if(w<p){
                if(R.x%p==0){
                    if(!( (w+R.r)%p)){out=dom[full];break;}
                    continue;
                }
                if(!( (w+R.r)%p))continue;
                int z=G.step(R,p,w+p,m);
                if(z<2*p)z-=p;
                out.push_back(z);continue;
            }
            int z=G.step(R,p,w,m);
            if(z>=0)out.push_back(z);
        }
        int a=add(std::move(out));
        if(cache.size()<300000)cache.emplace(key,a);
        return a;
    }
};
struct Search{
    Graph &G;
    vector<Image> P;
    unordered_map<VI,int,KeyHash> seen;
    VI path;
    int maxnodes,depth=0;
    Search(Graph &g,int cap):G(g),maxnodes(cap){for(int p:g.P)P.emplace_back(g,p);}
    int dfs(const VI&a){
        auto t=seen.emplace(a,path.size());
        if(!t.second){
            int k=t.first->second;if(k<0)return 0;
            cout<<"candidate "<<k<<"/"<<path.size()<<" ";
            for(int i=k;i<int(path.size());i++){Row r=G.E[path[i]];cout<<r.x<<":"<<r.g<<" ";}
            cout<<endl;
            return 1;
        }
        if(int(seen.size())>=maxnodes||path.size()>=1200)return 2;
        depth=max(depth,(int)path.size());
        VI next=a;
        for(auto &o:G.opt[a.back()]){
            int e=*min_element(o.child.begin(),o.child.end(),[&](int i,int j){return G.E[i].y<G.E[j].y;});
            next.back()=e;bool good=true;
            for(int h=0;h<int(P.size());h++){
                next[h]=P[h].go(a[h],e);if(!next[h]){good=false;break;}
            }
            if(!good)continue;
            path.push_back(e);int v=dfs(next);if(v)return v;path.pop_back();
        }
        seen[a]=-1;return 0;
    }
    void run(){
        VI init(P.size()+1,1);
        int result=0;
        for(int i:G.alive)if(G.E[i].y%8==0){
            init.back()=i;result=dfs(init);if(result)break;
        }
        cout<<"status "<<result<<" states "<<seen.size()<<" depth "<<depth<<endl;
    }
};
int main(int argc,char**argv){
    assert(argc>6);
    Graph G;G.N=atoi(argv[1]);G.H=atoi(argv[2]);G.V=atoi(argv[3]);
    for(int j=6;j<argc;j++)G.P.push_back(atoi(argv[j]));
    G.build();G.trim();cout<<"base ";G.stats();
    bool change=atoi(argv[5]);
    while(change&&!G.alive.empty()){
        change=false;
        for(int p:G.P){
            if(G.project(p)){change=true;G.trim();if(G.alive.empty())break;}
        }
    }
    cout<<"trim ";G.stats();cout<<flush;
    Search s(G,atoi(argv[4]));s.run();
}
