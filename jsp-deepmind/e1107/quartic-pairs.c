/* 二四次 + 二三次，枚举有理正权的唯一判别式条件。
   |s|,|t|<=64, M<=10000. 无符号低位筛，最后 128 比特精算。 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <assert.h>
typedef __int128 I;
typedef uint64_t U;
enum {MAX=10001, R=65536, MOD=3*5*7*11*13};
static unsigned char ok[R], okd[MOD], admitted[MAX][130];
static int gcd(int a,int b) {
    while (b) {int t=a%b;a=b;b=t;}return a;
}
static U root(I n) {
    U b=(U)sqrtl((long double)n);
    while ((I)b*b>n) b--;
    while ((I)(b+1)*(b+1)<=n)b++;
    return b;
}
static int need(int M) {
    int res=1;
    for(int p=2;p*p<=M;p++){
        if(M%p)continue;
        int h=0;
        while(M%p==0){h++;M/=p;}
        for(int j=0;j<h;j+=4) res*=p;
        if(h%4>=2)res*=p;
    }
    return res*M;
}
int main(int argc,char**argv) {
    assert(argc>=4);
    int L=atoi(argv[1]),T=atoi(argv[2]);
    assert(L>0&&L<=10000&&T>0&&T<=64);
    for(int m=2;m<=L;m++) {
        for(int k=3;k<argc;k++) {
            int f=atoi(argv[k]);assert(f>0);
            int v=need(m/gcd(m,f));
            for(int d=v;d<=2*T;d+=v) admitted[m][d]=1;
        }
    }
    for(int i=0;i<R;i++)ok[(3u*i*i)%R]=1;
    for(int i=0;i<MOD;i++)okd[(3u*i*i)%MOD]=1;
    U tests=0,hits=0;
    for(int s=1;s<=T;s++)for(int t=-T;t<s;t++) {
        if(!t||gcd(s,abs(t))!=1)continue;
        int s2=s*s,s3=s2*s,s4=s3*s,t2=t*t,t3=t2*t,t4=t3*t;
        for(int m=2;m<=L;m++) {
            if(!admitted[m][s-t])continue;
            int a0=1;
            if(t<0)a0=(-m*t)/(s-t)+1;
            for(int a=a0;a<m;a++){
                int b=m-a;
                U x1=(U)s*a+(U)t*b,x2=(U)s2*a+(U)t2*b,
                  x3=(U)s3*a+(U)t3*b,x4=(U)s4*a+(U)t4*b;
                U d=4*x1*x3-3*x2*x2;
                if((int64_t)d<=0)continue;
                U l=3*x1*x4-2*x2*x3;
                U v=9*x2*x4-8*x3*x3;
                tests++;
                if(!ok[(3*l*l-2*v*d)%R])continue;
                l%=MOD;
                I L0=(I)3*x1*x4-(I)2*x2*x3;
                I V0=(I)9*x2*x4-(I)8*x3*x3;
                if(!okd[(3*l*l+2u*MOD*MOD-2*(V0%MOD)*(d%MOD))%MOD])continue;
                if(gcd(a,m)!=1)continue;
                I n=3*L0*L0-2*V0*d;
                if(n<=0||n%3)continue;
                U r=root(n/3);
                if(3*(I)r*r!=n)continue;
                hits++;
                printf("%d %d %d %d %llu\n",m,a,s,t,(unsigned long long)r);
            }
        }
    }
    fprintf(stderr,"tests=%llu hits=%llu\n",(unsigned long long)tests,(unsigned long long)hits);
}
