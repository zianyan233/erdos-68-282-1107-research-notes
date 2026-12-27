// SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
// Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
// Jacobi wheel and single-place lifts for the near-doubling strip.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
#include <tuple>
#include <array>
#include <map>
using namespace std;

struct Arc{ int x,a,u,v;
    bool operator<(const Arc& t) const{return tie(x,a,u,v)<tie(t.x,t.a,t.u,t.v);}
};
struct Edge{ int r,s,id; };
using Graph=vector<Arc>;
constexpr int K=16,M=120120;
const vector<int>P={3,5,7,11,13};
int jac(int a,int b){
    int t=1;
    while(a){
        if(a%2==0){
            a/=2;
            if(b%8==3||b%8==5)t=-t;
        }else{
            if(a%4==3&&b%4==3)t=-t;
            b%=a;swap(a,b);
        }
    }
    return b==1?t:0;
}
int mod(int a,int m){
    a%=m;
    return a<0?a+m:a;
}
int z(Arc e){return mod(4*(e.x-e.u)-e.v,M);}
int start(Arc e){return (e.x/2)*8+e.a/2;}
int stop(Arc e){return (z(e)/2)*8+e.v/2;}

Graph initial(int mask){
    int twist[17]={};
    twist[1]=1;
    vector<int> bases={2};
    bases.insert(bases.end(),P.begin(),P.end());
    for(int i=2;i<=K;i++){
        for(int j=0;j<(int)bases.size();j++)if(i%bases[j]==0){
            twist[i]=twist[i/bases[j]]*((mask>>j&1)?-1:1);
            break;
        }
    }
    bool sq[20][20]={};
    for(int p:P)for(int x=1;x<p;x++)sq[p][x*x%p]=true;
    auto test=[&](int x,int r){
        for(int p:P)if(x%p==0&&!sq[p][r%p])return false;
        return true;
    };
    Graph G;
    for(int x=1;x<M;x+=2){
        int chi[17];
        for(int a=1;a<=K;a++)chi[a]=jac(a,x)*twist[a];
        for(int u=1;u<=K/2;u++)if(chi[u]){
            int y=x-u,L=y%2?4:8;
            for(int v=x%L;v<=K;v+=L){
                int w=mod(4*y-v,M);
                if(jac(v,w)*twist[v]!=chi[u]*(x%4==1?1:-1))continue;
                if(!test(y,u*v))continue;
                for(int a=4-x%4;a<=K;a+=4){
                    if(chi[a]==chi[u]&&test(x,a*u))G.push_back({x,a,u,v});
                }
            }
        }
    }
    return G;
}
vector<int> component(int n,const vector<Edge>&E){
    vector<int> a(n,-1),b(n,-1),next(E.size()),prev(E.size());
    for(int j=0;j<(int)E.size();j++){
        int x=E[j].r,y=E[j].s;
        next[j]=a[x];a[x]=j;
        prev[j]=b[y];b[y]=j;
    }
    vector<int> order,stack,label(n,-1);vector<char> seen(n);
    for(int i=0;i<n;i++)if(!seen[i]){
        stack.push_back(i);seen[i]=1;
        while(!stack.empty()){
            int x=stack.back();
            if(a[x]<0){
                order.push_back(x);stack.pop_back();continue;
            }
            int y=E[a[x]].s;a[x]=next[a[x]];
            if(!seen[y]){stack.push_back(y);seen[y]=1;}
        }
    }
    reverse(order.begin(),order.end());
    int id=0;
    for(int i:order)if(label[i]<0){
        label[i]=id;stack.push_back(i);
        while(!stack.empty()){
            int x=stack.back();stack.pop_back();
            for(int j=b[x];j>=0;j=prev[j]){
                int y=E[j].r;
                if(label[y]<0){label[y]=id;stack.push_back(y);}
            }
        }
        id++;
    }
    return label;
}

vector<Graph> cut(const Graph&G,int p,bool newplace=false){
    vector<int> ix(M*4,-1);
    int n=0;
    for(auto e:G){
        if(ix[start(e)]<0)ix[start(e)]=n++;
        if(ix[stop(e)]<0)ix[stop(e)]=n++;
    }
    int h=p==128?1024:p;
    vector<Edge>E;
    for(int i=0;i<(int)G.size();i++){
        Arc e=G[i];
        int L=ix[start(e)]*h,R=ix[stop(e)]*h;
        if(p==1){E.push_back({L,R,i});continue;}
        if(p==128){
            for(int x=e.x%8;x<128;x+=8){
                int y=mod(2*(x-e.u),128),w=mod(2*y-e.v,128);
                for(int d=1;d<128;d+=2){
                    int b=mod(x*d-y,128),t=b*d%128;
                    for(int D=1;D<128;D+=2)if(mod(y*D-t-w,128)==0){
                        int c=t*D%128;
                        E.push_back({L+x/8*64+b/2,R+w/8*64+c/2,i});
                    }
                }
            }
            continue;
        }
        if(newplace){
            for(int x=0;x<p;x++){
                int y=mod(x-e.u,p),w=mod(4*y-e.v,p);
                if(!x&&jac(e.a*e.u,p)!=1)continue;
                if(!y&&jac(e.u*e.v,p)!=1)continue;
                E.push_back({L+x,R+w,i});
            }
            continue;
        }
        assert(M%p==0);
        int x=e.x%p,y=mod(2*(x-e.u),p),w=z(e)%p;
        // Direct n and n' enumeration, no local division.
        for(int d=0;d<p;d++){
            int b=mod(x*d-y,p),t=b*d%p;
            if((!x&&!b)||(!y&&!t))continue;
            for(int D=0;D<p;D++){
                if(mod(y*D-t-w,p)!=0)continue;
                int c=t*D%p;
                if(!w&&!c)continue;
                E.push_back({L+b,R+c,i});
            }
        }
    }
    auto label=component(n*h,E);
    set<pair<int,int>> projection;
    for(auto e:E)if(label[e.r]==label[e.s])projection.insert({label[e.r],e.id});
    vector<Graph> next;int last=-1;
    for(auto [j,i]:projection){
        if(j!=last){next.push_back({});last=j;}
        next.back().push_back(G[i]);
    }
    return next;
}
vector<Graph> sweep(vector<Graph> A,vector<int> places,bool verbose){
    for(int p:places){
        vector<Graph> B;
        for(auto& G:A){
            auto L=cut(G,p,p>M||M%p!=0);
            for(auto& H:L)B.push_back(std::move(H));
        }
        A.clear();
        sort(B.begin(),B.end(),[](auto& U,auto& V){return U.size()>V.size();});
        for(auto& H:B){
            sort(H.begin(),H.end());
            bool covered=false;
            for(auto& J:A)if(includes(J.begin(),J.end(),H.begin(),H.end())){
                covered=true;break;
            }
            if(!covered)A.push_back(std::move(H));
        }
        if(verbose){
            int total=0,high=0;
            for(auto& G:A){total+=G.size();high=max(high,(int)G.size());}
            cout<<"p="<<p<<" components="<<A.size()<<" arcs="<<total<<" max="<<high<<"\n";
        }
        if(A.empty())break;
    }
    return A;
}

int main(){
    vector<int> places={1};
    for(int i=0;i<2;i++)places.insert(places.end(),P.begin(),P.end());
    int afterOdd=0,after17=0,graphs=0;
    for(int twist=0;twist<64;twist++){
        Graph G=initial(twist);
        bool verbose=twist==0;
        if(verbose)cout<<"initial arcs="<<G.size()<<"\n";
        auto C=sweep({std::move(G)},places,verbose);
        if(verbose){
            set<array<int,3>> labels;
            for(auto& H:C)for(auto e:H)labels.insert({e.a,e.u,e.v});
            for(auto t:labels)cout<<t[0]<<" -> "<<t[1]<<","<<t[2]<<"\n";
        }
        afterOdd+=!C.empty();
        C=sweep(std::move(C),{17},verbose);
        after17+=!C.empty();
        for(auto& H:C){
            graphs++;
            map<int,Arc> next;
            for(auto e:H)if(!next.emplace(start(e),e).second)return 2;
            int origin=start(H.front()),x=origin;
            cout<<"orbit "<<twist;
            for(unsigned j=0;j<H.size();j++){
                Arc e=next.at(x);
                cout<<" "<<e.u<<","<<e.v;
                next.erase(x);
                x=stop(e);
            }
            if(!next.empty()||x!=origin)return 3;
            cout<<"\n";
        }
        C=sweep(std::move(C),{128},false);
        if(!C.empty())return 4;
    }
    cout<<"mask counts 64 "<<afterOdd<<" "<<after17<<" 0 ; terminal graphs "<<graphs<<"\n";
    return after17==11&&graphs==15?0:5;
}
