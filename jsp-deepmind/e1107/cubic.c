/* #1107 r=3. 仅用定长数与位图，非概率检验。限 1<=X<=2^30。 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <assert.h>
#include <time.h>
enum{MAX=65536};
static uint32_t X,F[MAX],primes[MAX],sizeF,npr;
static uint64_t *triple,tries;
static inline int has(uint32_t n){return (int)(triple[n>>6]>>(n&63))&1;}
static void rec(uint32_t a, uint32_t next) {
    assert(sizeF<MAX); F[sizeF++]=a;
    for(uint32_t i=next;i<npr;++i){
        uint64_t p=primes[i],b=(uint64_t)a*p*p*p;
        if(b>X) break;
        for(;b<=X;b*=p) rec((uint32_t)b,i+1);
    }
}
static int cmp(const void *a,const void *b){
    uint32_t x=*(const uint32_t*)a,y=*(const uint32_t*)b;
    return (x>y)-(x<y);
}
static void fill(void) {
    for(uint32_t p=2;p*p*p<=X;++p){
        int ok=1;
        for(uint32_t i=0;i<npr&&primes[i]*primes[i]<=p;++i)if(p%primes[i]==0){ok=0;break;}
        if(ok) primes[npr++]=p;
    }
    F[sizeF++]=0; rec(1,0);
    qsort(F,sizeF,sizeof(F[0]),cmp);
    for(uint32_t i=1;i<sizeF;++i)assert(F[i-1]<F[i]);
    for(uint32_t i=0; i<sizeF && F[i]*3<=X; ++i){
        uint32_t hi=sizeF;
        for(uint32_t j=i; j<sizeF && F[i]+2*F[j]<=X; ++j){
            uint32_t s=F[i]+F[j];
            while(F[hi-1]>X-s)--hi;
            tries+=hi-j;
            for(uint32_t k=j;k<hi;++k){
                uint32_t t=s+F[k];
                triple[t>>6]|=UINT64_C(1)<<(t&63);
            }
        }
    }
}
static void witness(uint32_t n,uint32_t k){
    for(uint32_t i=k;i<sizeF && 3*F[i]<=n-F[k];++i){
        uint32_t l=i,h=sizeF-1,s=n-F[k]-F[i];
        while(l<=h){
            uint32_t t=F[l]+F[h];
            if(t>s){assert(h>0);--h;} else if(t<s)++l;
            else {printf("witness %u = %u + %u + %u + %u\n",n,F[k],F[i],F[l],F[h]);return;}
        }
    }
    abort();
}
static uint32_t histogram[MAX],first[MAX],last[MAX],xm,miss,idx;
static uint32_t run[10],best[10],start[10];
static const uint32_t lims[]={0,1,8,16,27,32,64,100};
static void record(uint32_t n,int ok,uint32_t u) {
    for(unsigned i=0;i<sizeof(lims)/sizeof(lims[0]);++i){
        if(!ok||u>lims[i]){
            if(++run[i]>best[i]){best[i]=run[i];start[i]=n+1-run[i];}
        }else run[i]=0;
    }
}
int main(int argc,char**argv){
    assert(argc==2);long long xx=atoll(argv[1]);assert(xx>=1 && xx<=(1LL<<30));X=(uint32_t)xx;
    triple=calloc(1+(X>>6),sizeof(uint64_t));assert(triple);
    fill();
    printf("X=%u positive_full=%u triples=%llu\n",X,sizeF-1,(unsigned long long)tries);
    printf("four_misses:");
    for(uint32_t n=1;n<=X;++n){
        uint32_t j=0;
        while(j<sizeF && F[j]<=n && !has(n-F[j]))++j;
        if(j==sizeF || F[j]>n){ ++miss;xm=n;printf(" %u",n);record(n,0,0);continue;}
        ++histogram[j];if(!first[j])first[j]=n; last[j]=n;
        if(idx<j)idx=j;
        record(n,1,F[j]);
    }
    printf("\nfour_miss_count=%u last_miss=%u three_miss_count=%u\n",miss,xm,X-histogram[0]);
    for(uint32_t i=0;i<=idx;++i)if(histogram[i]){
        printf("min %u count %u first %u last %u\n",F[i],histogram[i],first[i],last[i]);
        if(i>0)witness(last[i],i);
    }
    for(unsigned i=0;i<sizeof(lims)/sizeof(lims[0]);++i)
        printf("longest_no_min_le_%u length %u start %u\n",lims[i],best[i],start[i]);
    printf("cpu_seconds %.3f\n",(double)clock()/CLOCKS_PER_SEC);
    free(triple);return 0;
}
