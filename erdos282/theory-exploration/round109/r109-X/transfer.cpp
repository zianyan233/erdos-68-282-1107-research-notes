// SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
// Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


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
void show(const P&a){for(int x:a)cout<<(x*2<=p?x:x-p)<<',';}
// Test whether a rational denominator can regenerate as a polynomial.
P m4(P a){return sq(sq(a));}
int main(int argc,char**argv){
    assert(argc==2);
    p=atoi(argv[1]);assert(p>2&&p<50);
    for(int i=1;i<p;++i)invs[i]=ipow(i,p-2);
    P s{1,0,1},w=sq(s),w2=sq(w);
    P T{1,mod(3*invs[2]),0,invs[2]};
    int count=0,qual=0;
    for(int a=1;a<p;++a)for(int q=1;q<p;++q)for(int b=0;b<p;++b)for(int c0=0;c0<p;++c0){
        P Q{c0,b,q};
        P U=add(mul(w,Q),T,a);
        P V=add(sq(U),w,-invs[2]);
        int r=mod(-8*ipow(a,4));
        P K=add(add({},sq(V),2),w2,-invs[4]);K=add(K,{mod(-r)});
        assert(!rem(K,w).size());
        P H=add(add({},w2,invs[4]),{r});
        P D=add(sq(H),sq(V),-4*r);
        assert(d(D)==24);
        ++count;
        P J=gcdp(K,D);
        if(d(J)<6)continue;
        P k=rem(K,D);
        if(rem(m4(k),D).size())continue;
        ++qual;
        if(qual<=20){cout<<"a="<<a<<" Q=";show(Q);cout<<" gcd degree "<<d(J)<<'\n';}
    }
    cout<<"prime "<<p<<" total "<<count<<" viable "<<qual<<endl;
    return 0;
}
