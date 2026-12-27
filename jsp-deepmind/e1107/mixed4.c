/* d(t,x)=(4-t²)(3(x²-3)²-2tx(x²-3)+t²(3x²-8))；有理高度搜索。 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
typedef int64_t I;
typedef __int128 J;
static int gcd(int a,int b) { while(b){int r=a%b;a=b;b=r;}return a;}
static int square(J d) {
  if (d<=0) return 0;
  if ( !((0x0202021202030213ULL >> ((unsigned)d&63))&1))return 0;
  I x=(I)sqrt((double)d);
  return (J)x*x==d || (J)(x+1)*(x+1)==d || (J)(x-1)*(x-1)==d;
}
int main(int argc, char**argv) {
  int T=argc>1?atoi(argv[1]):60;
  int X=argc>2?atoi(argv[2]):60;
  if(T<1||X<1||T>8000||X>8000)return 1;
  for(int j=0;j<64;j++)if(!square((J)(64+j)*(64+j)))return 2;
  I *a=calloc(2*X*X+1,sizeof(I)), *b=calloc(2*X*X+1,sizeof(I));
  int m=0;
  for(int j=1;j<=X;j++)for(int i=-X;i<=X;i++)if(gcd(abs(i),j)==1){a[m]=i;b[m++]=j;}
  for(I n=1;n<=T;n++)for(I p=1;p<=T;p++)if(gcd(p,n)==1&&p!=2*n){
    I z=4*n*n-p*p;
    for(int k=0;k<m;k++){
      I i=a[k],j=b[k],s=i*i-3*j*j;
      J q=(J)3*n*n*s*s-(J)2*n*p*i*j*s+(J)p*p*j*j*(3*i*i-8*j*j);
      if(square(z*q))printf("%lld %lld %lld %lld\n",(long long)p,(long long)n,(long long)i,(long long)j);
    }
  }
  free(a);free(b);return 0;
}
