// SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
// Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


// Search for bounded offsets in the exact numerator transfer, not terminal times.
#include <iostream>
#include <vector>
#include <cmath>
#include <algorithm>
#include <cstdlib>
using namespace std;
using ll=long long;
using I=__int128;
struct State{ ll u,a,d,n; };
void show(State z){cout<<"("<<z.u<<","<<z.a<<","<<z.d<<","<<z.n<<") ";}
bool valid(State z){
    if(z.a<=0||z.d==0||z.u<=0||z.n<5)return false;
    I p=I(z.n)*z.u+z.d;
    I A=I(z.u)*z.u+z.a;
    return p>0&&p*p>A*(z.n-1)*(z.n-1)&&p*p<A*z.n*z.n;
}
ll root(I x){
    ll v=sqrtl((long double)x);
    while(I(v)*v>x)--v;
    while(I(v+1)*(v+1)<=x)++v;
    return v;
}
int main(int argc,char**argv){
    if(argc!=4)return 1;
    int H=atoi(argv[1]),C=atoi(argv[2]),D=atoi(argv[3]);
    ll count=0,states=0;
    for(ll u=2;u<=H;++u)for(ll a=1;a<=C;++a)for(ll d=-D;d<=D;++d){
        if(d==0)continue;
        // Exact first cell bounds give an O(u^2/a) search interval.
        I A=I(u)*u+a;
        ll lo=max({u+1,2*d*u/a,5LL});
        ll hi=2*(u*u+a+abs(d)*u)/a+3;
        for(ll n=lo;n<=hi;++n){
            ll b=a*n*n-d*(2*u*n+d);
            if(b<=0||b>=A*(2*n-1))continue;
            ++states;
            ll v=root(b-1);
            if(v<=u||b-v*v>C)continue;
            ll e=((u*n+d)*n)%v;
            if(2*e>v)e-=v;
            if(!e||abs(e)>D)continue;
            ll m=((u*n+d)*n-e)/v;
            State z{v,b-v*v,e,m};
            if(!valid(z))continue;
            ++count;
            I f= -4*I(d)*d*e*u*u*u+(I(z.a)*z.a-I(d)*d*d*d)*u*u-2*I(a)*e*(2*d*d+z.a)*u+I(a)*a*e*e-I(a)*d*d*(d*d+z.a);
            if(a*f%v){cerr<<"bad congruence\n";return 1;}
            I B=I(z.a)*m*m-e*(2*I(v)*m+e);
            ll w=root(B-1);
            if(w<=v||B-I(w)*w>C)continue;
            I P=(I(v)*m+e)*m;
            ll k=P%w;if(2*k>w)k-=w;
            if(!k||abs(k)>D)continue;
            I l=(P-k)/w;
            // Third cell check by exact cancellation of high terms.
            I c=B-I(w)*w;
            if(l>100000000000000000LL)continue;
            I bb=c*l*l-k*(2*I(w)*l+k);
            if(bb<=0||bb>=B*(2*l-1))continue;
            show({u,a,d,n});show(z);show({w,(ll)c,k,(ll)l});cout<<endl;
        }
    }
    cout<<"first states "<<states<<" attempted next states "<<count<<endl;
    return 0;
}
