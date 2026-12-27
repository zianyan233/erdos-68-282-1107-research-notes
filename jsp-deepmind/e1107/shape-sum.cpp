// 半侧三次扫描：只搜索 A+C=2u 的偶极大情形，与 A±C=2^s u,s≥3.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
#include <numeric>
#include <cstdint>
using I=long long;
using std::vector;
static I D;
static vector<int> ps;
static vector<I> os;
static void gen(int l,I z) {
  os.push_back(z);
  for (int i=l;i<(int)ps.size();i++) {
    I p=ps[i]; if(z>D/(p*p)) break;
    for (I w=z*p*p;;w*=p) {
      gen(i+1,w); if(w>D/p)break;
    }
  }
}
static uint64_t tab[1<<18];
static inline bool has(I x) {
    if(x>D || x%3==0)return false;
    uint64_t h=(uint64_t)x*0x9e3779b97f4a7c15ull>>40;
    return ((tab[h>>6]>>(h&63))&1)&&std::binary_search(os.begin(),os.end(),x);
}
static void check(I x,I B,I y,I s) {
 if (x==y || std::gcd(x,B)>1) return;
 // A=x, C=x-B
 printf("%lld %lld %lld %lld %lld\n",s,x,B,y,(y-B)/3);fflush(stdout);
}
int main(int argc,char** argv) {
 D=atoll(argv[1]);
 int n=std::sqrt(D);
 vector<bool> a(n+1,true);
 for(int i=2;i<=n;i++)if(a[i]) {
    if(i>=7&&(i%5==1||i%5==4))ps.push_back(i);
    if(i<=n/i)for(int j=i*i;j<=n;j+=i)a[j]=false;
 }
 gen(0,1);gen(0,125);std::sort(os.begin(),os.end());
 fprintf(stderr,"%lld: %zu\n",D,os.size());
 for (I x:os) {
    uint64_t h=(uint64_t)x*0x9e3779b97f4a7c15ull>>40;
    tab[h>>6]|=1ull<<(h&63);
 }
 for (I s=1;s<45;s+=s==1?2:1) {
    for (I y:os) {
      if (y>(D>>s))break;
      I B=y<<s;
      if(s==1) {
        for (I x:os) {
            if(x>=y)break;
            if(has(B-x))check(x,B,x-B,s);
        }
      } else {
        for (I x:os) {
          if (x<B/2&&has(B-x))check(x,B,x-B,s);
          if(x+B<=D&&has(x+B))check(x+B,B,x,s);
        }
      }
    }
    fprintf(stderr,"s=%lld\n",s);
 }
}
