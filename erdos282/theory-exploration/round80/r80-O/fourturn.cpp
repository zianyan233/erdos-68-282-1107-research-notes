// SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
// Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using ll=long long;
using Case=array<int,4>;

struct Test {
  int N;
  vector<int> mod,rad;
  vector<vector<int>> primes;
  vector<vector<unsigned char>> square;
  Test(int n):N(n),mod(n+1),rad(n+1,1),primes(n+1),square(n+1){
    for(int i=3;i<=N;i+=2)if(rad[i]==1){
      for(int j=i;j<=N;j+=i){
        primes[j].push_back(i);
        rad[j]*=i;
      }
    }
    for(int n=2;n<=N;n++){
      mod[n]=n%2?n:2*n;
      square[n].resize(mod[n]);
      for(int i=1;i<2*n;i+=2)if(gcd(i,n)==1)
        square[n][i*i%mod[n]]=1;
    }
  }
  bool turn(int x,int n){return square[x][(mod[x]-n%mod[x])%mod[x]];}
  bool critical(int a,ll b,ll c,ll d,ll G){
    for(int p:primes[a]){
      if(p>=7&&p<=19&&a%(p*p))continue;
      ll B=b%p,C=c%p,D=d%p;
      ll B2=B*B%p,C2=C*C%p;
      ll z=(C2-4*B*D)%p;
      bool atB=(C2*z%p*z+256*G*(B2*B2%p*B%p)*D)%p==0;
      bool atC=(D*D%p*D+16*G*B*C2)%p==0;
      if(!atB&&!atC)return false;
    }
    return true;
  }
  void scan(Case g) {
    int i=g[0],j=g[1],k=g[2],t=g[3];
    int G=i*j*k*t;
    vector<char> allowed(N+1);
    for(int x=2;x<=N;x++)allowed[x]=gcd(x,G)==1&&!(G==5&&x%3==0);
    ll cnt=0,live=0,mixed=0;
    vector<int>B,D;
    for(int a=2;a<=N;a++) if(allowed[a]){
      int low=max(2,k*t*a/4+1);
      if((low-a)%2!=0)low++;
      for(int c=low;c<=N&&i*j*c<4*a;c+=2){
        if(!allowed[c]||gcd(rad[a],c)!=1||(a%4==0&&c%4==0&&(a%8==0||c%8==0)))continue;
        if(i==k&&j==t&&c<a)continue; // rotation
        B.clear();D.clear();
        int s=max(2,j*c/2+1);if((s-a)%2==0)s++;
        for(int x=s;x<=N&&i*x<2*a;x+=2)if(allowed[x]&&turn(x,a*c*i*j))B.push_back(x);
        if(B.empty())continue;
        s=max(2,t*a/2+1);if((s-a)%2==0)s++;
        for(int x=s;x<=N&&k*x<2*c;x+=2)if(allowed[x]&&turn(x,a*c*k*t))D.push_back(x);
        for(int b:B)for(int d:D){
          if((b%4==0&&d%4==0&&(b%8==0||d%8==0))||!turn(a,b*d*t*i)||!turn(c,b*d*j*k)||gcd(rad[b],d)!=1)continue;
          cnt++;
          Case h={a,b,c,d};
          if(G==13||(G==9&&k==3&&c%2)){
            for(int r=G==13?3:2;r<=3;r++){
              Case f={1,1,1,1}; f[r]=5;
              bool ok=true;
              for(int z=0;z<4;z++){
                int prev=(z+3)%4,next=(z+1)%4;
                if(h[z]%5==0||f[z]*h[next]>=2*h[z]||
                    !turn(h[z],h[prev]*h[next]*f[prev]*f[z]))ok=false;
              }
              if(!ok)continue;
              mixed++;
              cout<<"mix "<<G<<" "<<r<<" "<<a<<" "<<b<<" "<<c<<" "<<d<<"\n";
            }
          }
          bool good=true;
          for(int z=0;z<4;z++){
            int x=(z+1)%4,y=(z+2)%4,r=(z+3)%4;
            ll m=g[z],n=m*g[x],o=n*g[y];
            if(!critical(h[z],m*h[x],n*h[y],o*h[r],G)){good=false;break;}
          }
          if(!good)continue;
          live++;
          cout<<"live "<<a<<" "<<b<<" "<<c<<" "<<d<<"\n";
        }
      }
    }
    cout<<"fees "<<i<<j<<k<<","<<t<<" bound "<<N<<" after turns "<<cnt<<" mixed "<<mixed<<" live "<<live<<"\n";
  }
};
int main(int argc,char**argv){
  int n=argc>1?atoi(argv[1]):4000;
  if(n<2||n>10000)return 1;
  Test t(n);
  for(auto g:{Case{1,1,1,5},Case{1,1,1,13},Case{1,1,3,3},Case{1,3,1,3}})t.scan(g);
}
