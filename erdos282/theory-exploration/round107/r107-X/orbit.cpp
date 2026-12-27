// SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
// Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


// Synthesis search for polynomial blocks with a varying multiplier.
// Coefficients are in ascending order. Arithmetic used here: small odd prime fields.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <cassert>
#include <cstdlib>
using namespace std;
int p=11, invs[200];
int mod(int a){return (a%p+p)%p;}
int ipow(int a,int e){int r=1;for(;e;e/=2,a=a*a%p)if(e&1)r=r*a%p;return r;}
using P=vector<int>;
P clean(P a){while(a.size()&&a.back()==0)a.pop_back();return a;}
int d(const P&a){return int(a.size())-1;}
int c(const P&a,int i){return i>=0&&i<=d(a)?a[i]:0;}
P shift(P a,int i){a.insert(a.begin(),i,0);return clean(a);}
P add(P a,const P&b,int k=1){
    a.resize(max(a.size(),b.size()));
    for(int i=0;i<=d(b);++i)a[i]=mod(a[i]+k*b[i]);return clean(a);
}
P mul(const P&a,const P&b){
    if(!a.size()||!b.size())return {};
    P z(a.size()+b.size()-1);
    for(int i=0;i<=d(a);++i)for(int j=0;j<=d(b);++j)z[i+j]+=a[i]*b[j];
    for(int&x:z)x%=p;return clean(z);
}
P sq(const P&a){return mul(a,a);}
P comp(const P&a,const P&b){
    P z;for(int i=d(a);i>=0;--i)z=add(mul(z,b),{a[i]});return z;
}
P rem(P a,const P&b){
    for(int i=d(a)-d(b);i>=0;--i){
        int q=a[i+d(b)]*invs[b.back()]%p;
        for(int j=0;j<=d(b);++j)a[i+j]=mod(a[i+j]-q*b[j]);
    }return clean(a);
}
P gcdp(P a,P b){while(b.size()){P r=rem(a,b);a=b;b=r;}return a;}
P rev(const P&a){return P(a.rbegin(),a.rend());}
P trunc(const P&a,int k){return clean(P(a.begin(),a.begin()+min((int)a.size(),k)));}
P powser(P a,int e,int k){P z{1};for(;e;e/=2,a=trunc(sq(a),k))if(e&1)z=trunc(mul(z,a),k);return z;}
P sr(const P&a,int j){
    // Z satisfies Z^2 a = 1 mod X^(j+1); a(0)=1
    assert(a[0]==1);
    P z(j+1),t(j+1);t[0]=z[0]=1;
    for(int i=1;i<=j;++i){
        int v=0;for(int l=1;l<=min(i,d(a));++l)v+=a[l]*t[i-l];
        t[i]=mod(-v);
        for(int l=1;l<i;++l)v+=z[l]*z[i-l];
        z[i]=mod(-v*invs[2]);
    }return z;
}
P combine(vector<P>&basis,int r,const P&coef){
    P a;for(int j=0;j<5;++j)a=add(a,basis[r+1-j],coef[j]);return a;
}
void show(const P&a){for(int x:a)cout<<(x*2<=p?x:x-p)<<',';}
void run(int r,int e){
    if(!mod(r)||r<4)return;
    int rr=invs[r%p];
    P R{e,0,1};vector<P> S0{{1}},N0{{}};
    for(int i=1;i<=r+1;++i){
        S0.push_back(add(shift(S0[i-1],1),mul(R,N0[i-1])));
        N0.push_back(add(S0[i-1],shift(N0[i-1],1)));
    }
    int a0=invs[ipow(2,r)],counts[6]={};
    for(int z=0;z<p*p*p*p;++z){
        P a{a0,z%p,z/p%p,z/p/p%p,z/p/p/p};
        P N=combine(N0,r,a),S=combine(S0,r,a);
        if(d(N)!=r||d(S)!=r+1||d(gcdp(S,R))>0)continue;
        P V=add(mul(R,sq(N)),sq(S),-1);
        assert(d(V)<=4);
        if(d(V)!=4)continue;
        int v=V.back();
        if(ipow(v,(p-1)/2)!=1)continue;
        ++counts[0];
        P SN=mul(S,N),vh=add({},rev(V),invs[v]);
        int s=2*r-1;
        P u=mul(rev(SN),sr(vh,s+2));
        if(c(u,s+1)||c(u,s+2))continue;
        u.resize(s+1);P U=rev(u);U=clean(U);
        P W=add(mul(V,sq(U)),sq(SN),-v);
        if(d(W)!=2*r)continue;
        ++counts[1];
        int w=W.back();
        if(ipow(w,(p-1)/2)!=1)continue;
        P B=mul(SN,U);
        if(d(gcdp(B,W))<r-3)continue;
        ++counts[2];
        // E^(2r) = B^2/(W/w), E monic cubic plus a series at infinity.
        P D=add({},rev(W),invs[w]),A=trunc(sq(rev(B)),7),E{1};
        for(int j=1;j<=6;++j){
            P f=trunc(mul(powser(E,2*r,j+1),D),j+1);
            E.push_back(mod((c(A,j)-c(f,j))*rr*invs[2]));
        }
        if(E[4]||E[5])continue;
        ++counts[3];
        int s1=S[r],s2=S[r-1],k=s1*rr%p;
        int k1=mod((s2-e*invs[2])*rr+mod(1-r)*k*k*invs[2]);
        for(int g=1;g<p;++g){
            if(mod(k1*g*g)!=E[6])continue;
            int h=invs[g];
            P G{mod(h*E[3]-k),mod(h*E[2]),mod(h*E[1]),h};
            int lam=w*ipow(h,2*r)%p;
            ++counts[4];
            if(mul(W,sq(comp(S,G)))!=add({},mul(comp(R,G),sq(B)),lam))continue;
            ++counts[5];
            if(counts[5]<=20){
                cout<<"hit r="<<r<<" e="<<e<<" P=";show(a);
                cout<<" G=";show(G);cout<<" v="<<v<<" lambda="<<lam<<'\n';
            }
        }
    }
    cout<<"mod="<<p<<" r="<<r<<" e="<<e<<" counts";
    for(auto x:counts)cout<<' '<<x;cout<<endl;
}
int main(int argc,char**argv){
    assert(argc==4);p=atoi(argv[1]);assert(p>2&&p<50);
    for(int j=1;j<p;++j)invs[j]=ipow(j,p-2);
    for(int r=atoi(argv[2]);r<=atoi(argv[3]);++r){
        run(r,1);if(p%4==3)run(r,p-1);
    }
}

