// SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
// Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
// Independent enumeration from the two odd heads; direct critical orbits.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
#include <cstdlib>
using namespace std;
using Q=array<int,4>;
using ll=long long;
struct Bridge {int y,g,h;};
int N;
vector<vector<int>> invs,ps;
vector<vector<unsigned char>> chk;
vector<int> md,oddpart;
long long count4[4],exceptions[4],switches[4];
int pm(int a,int n,int p){
    ll v=1,u=a;
    for(;n;n/=2){
        if(n%2)v=v*u%p;
        u=u*u%p;
    }
    return int(v);
}
void prep(){
    invs.resize(N+1);ps.resize(N+1);md.resize(N+1);chk.resize(N+1);
    oddpart.resize(N+1);
    for(int x=2;x<=N;x++){
        int z=x;
        while(!(z&1))z/=2;
        oddpart[x]=z;
        for(int k=3;k<=z;k+=2)if(z%k==0){
            ps[x].push_back(k);
            while(z%k==0)z/=k;
        }
        if(ps[x].size()==1&&ps[x][0]==x){
            invs[x].resize(x);
            for(int k=1;k<x;k++)invs[x][k]=pm(k,x-2,x);
        }
    }
    for(int x=2;x<=N;x++){
        int pow2=x%2==1?1:x%4==2?4:8;
        int r=pow2;
        for(int p:ps[x])r*=p;
        md[x]=r;
        chk[x].resize(r);
        for(int n=0;n<r;n++){
            if((n+1)%pow2)continue;
            bool pass=true;
            for(int p:ps[x])if(pm((r-n)%p,(p-1)/2,p)!=1){pass=false;break;}
            chk[x][n]=pass;
        }
    }
}
bool legal(int x,int n){return chk[x][n%md[x]];}
void make(vector<Bridge>&row,int a,int c,int g,int h){
    if(a*c%g==0&&g>1)return;
    if(a*c%h==0&&h>1)return;
    const int top=min(N,(2*a-1)/g),z=a*c*g*h;
    for(int b=2*(h*c/4+1);b<=top;b+=2)
        if((g==1||b%g)&&(h==1||b%h)&&legal(b,z))row.push_back({b,g,h});
}
bool simple(Q w,Q f,Q u,int i,int p){
    // Unscaled denominator recurrence. Start at either potential critical row.
    for(int j=1;j<=2;j++){
        int t=i+j;
        int g=t<4?f[t]:u[t%4];
        int r=g*w[(t+1)%4]%p;
        int v=(p-r)*invs[p][2]%p;
        for(;t<i+4;t++){
            g=t<4?f[t]:u[t%4];
            int y=w[(t+1)%4];
            v=ll(v)*(v+g*y)%p*invs[p][g*w[t%4]%p]%p;
        }
        if((v+u[i]*w[(i+1)%4])%p==0)return false;
    }
    return true;
}
bool certificate(Q w,Q f,Q u){
    bool mix=f!=u;
    for(int i=0;i<4;i++)for(int p:ps[w[i]]){
        int pp=p;while(w[i]%(pp*p)==0)pp*=p;
        int k=mix?2*min(8,p-1):min(8,p-3);
        if(k*k*k>pp*pp)continue;
        if(!simple(w,f,f,i,p))continue;
        if(!mix)return true;
        if(simple(w,f,u,i,p)&&simple(w,u,f,i,p)&&simple(w,u,u,i,p))return true;
    }
    return false;
}
int main(int argc,char**argv){
    N=argc>1?atoi(argv[1]):4000;
    if(N<2||N>4000)return 1;
    prep();
    vector<Bridge> U,V;
    for(int a=3;a<=N;a+=2)for(int c=3;c<=N;c+=2){
        bool same=a%4==c%4;
        if(same?(a>=c||3*c>=4*a):(5*c>=4*a))continue;
        if(gcd(a,c)>1)continue;
        U.clear();V.clear();
        if(same){
            make(U,a,c,1,3);make(U,a,c,3,1);
            make(V,c,a,1,3);make(V,c,a,3,1);
        }else{
            make(U,a,c,1,5);make(U,a,c,5,1);
            make(U,a,c,1,13);make(U,a,c,13,1);
            make(U,a,c,3,3);
            make(V,c,a,1,1);
        }
        for(auto l:U)for(auto r:V){
            int b=l.y,d=r.y;
            if(!(b%4)&&!(d%4)&&(!(b%8)||!(d%8)))continue;
            if(!legal(a,b*d*l.g*r.h)||!legal(c,b*d*l.h*r.g))continue;
            if(gcd(oddpart[b],oddpart[d])!=1)continue;
            int g=l.g*l.h*r.g*r.h;
            int p=g==9?3:g;
            if(b%p==0||d%p==0)continue;
            if(g==5&&(! (a%3)||! (b%3)||! (c%3)||! (d%3)))continue;
            int j=g==5?0:g==13?1:l.g==r.g?3:2;
            Q w={a,b,c,d},f={l.g,l.h,r.g,r.h};
            count4[j]++;
            if(!certificate(w,f,f)){
                exceptions[j]++;
                cout<<"live";
                for(int x:w)cout<<" "<<x;
                for(int x:f)cout<<" "<<x;
                cout<<"\n";
            }
            if(!same&&g!=5&&a%5&&b%5&&c%5&&d%5&&legal(b,5*a*c)){
                for(int m:{1,5}){
                    int n=5/m;
                    if(m*b>=2*a||n*c>=2*b||!legal(a,b*d*m)||!legal(c,b*d*n))continue;
                    Q u={m,n,1,1};
                    switches[j]++;
                    if(!certificate(w,f,u)){
                        cout<<"mixed certificate failed\n";return 2;
                    }
                }
            }
        }
    }
    for(int j=0;j<4;j++)cout<<j<<" "<<count4[j]<<" "<<exceptions[j]<<" "<<switches[j]<<"\n";
}
