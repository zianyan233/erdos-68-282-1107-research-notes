/* [-1,1] 上 r-3 个小节点，解两矩的首一二次式，给出待有理数核查的候选。 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef int64_t I;
typedef uint64_t U;
typedef __int128 J;
static I gcd(I a,I b){if(a<0)a=-a;if(b<0)b=-b;while(b){I t=a%b;a=b;b=t;}return a;}
static int m, r, dep, top, denom, need;
static I a[40000],b[40000],mu[16],idx[16];
static U visits,posts,sq,huge;
static const char res64[64]={[0]=1,[1]=1,[4]=1,[9]=1,[16]=1,[17]=1,[25]=1,[33]=1,[36]=1,[41]=1,[49]=1,[57]=1};
static void core(const I *p){
  I u[4]={};
  for(int j=0;j<4;j++)for(int i=j%2;i<=dep;i+=2)u[j]+=p[i]*mu[i+j];
  visits++;
  U x=u[0],y=u[1],z=u[2],t=u[3],A=x*z-y*y,B=x*t-y*z,C=y*t-z*z;
  U D=B*B-4*A*C;
  if(D && !res64[(D>>(__builtin_ctzll(D)&~1))&63])return;
  posts++;
  J q=(J)u[0]*u[2]-(J)u[1]*u[1],s=(J)u[0]*u[3]-(J)u[1]*u[2],w=(J)u[1]*u[3]-(J)u[2]*u[2];
  if(!q)return;
  J aq=q>0?q:-q,as=s>0?s:-s,aw=w>0?w:-w;
  if(aq>((J)1<<60)||as>((J)1<<60)||aw>((J)1<<60)){
    if(q<0)q=-q,s=-s,w=-w;
    J c=q,d=as;while(d){J e=c%d;c=d;d=e;}
    d=aw;while(d){J e=c%d;c=d;d=e;}
    if(aq/c>((J)1<<60)||as/c>((J)1<<60)||aw/c>((J)1<<60)){
      huge++;return;
    }
    q/=c;s/=c;w/=c;
  }
  J diff=s*s-4*w*q;
  if(diff<=0)return;
  if(!res64[(U)diff&63])return;
  J f=(J)sqrtl((long double)diff);
  while(f*f<diff)f++;
  while(f*f>diff)f--;
  if(f*f!=diff)return;
  sq++;
  long double v[16];
  for(int i=0;i<dep;i++)v[i]=(long double)a[idx[i]]/b[idx[i]];
  v[dep]=(long double)(s-f)/(2*q);
  v[dep+1]=(long double)(s+f)/(2*q);
  long double low=0,high=0;
  for(int i=0;i<dep+2;i++){
    if(v[i]<low)low=v[i];
    if(v[i]>high)high=v[i];
    long double den=1,coef[16]={1},num=0;
    int degree=0;
    for(int j=0;j<dep+2;j++)if(i!=j){
      den*=v[i]-v[j];
      for(int k=++degree;k>0;k--)coef[k]=coef[k-1]-v[j]*coef[k];
      coef[0]*=-v[j];
    }
    if(!den)return;
    for(int k=0;k<=degree;k+=2)num+=coef[k]/(k+1);
    if(num/den < -1e-9L)return;
  }
  if(low< -1.0000001L && high>1.0000001L)return;
  printf("%d",r);
  for(int i=0;i<dep;i++)printf(" %lld/%lld",(long long)a[idx[i]],(long long)b[idx[i]]);
  printf(" %lld/%lld %lld/%lld\n",(long long)(s-f),(long long)(2*q),(long long)(s+f),(long long)(2*q));
  fflush(stdout);
}
static void rec(int k,int pos,int bound,int n,const I *p){
  if(k==dep){if(n>=need)core(p);return;}
  I c[16];
  int end=m-(dep-k-1);
  if(need>n && need-n>=dep-k)end=top;
  for(int i=pos;i<end;i++){
    if(k==0&&a[i]<0)continue;
    if(need>n && i>=top)break;
    if(i>bound)break;
    idx[k]=i;
    c[0]=p[0]*(-a[i]);c[k+1]=p[k]*b[i];
    for(int j=1;j<=k;j++)c[j]=p[j-1]*b[i]-p[j]*a[i];
    rec(k+1,i+1,bound,n+(i<top),c);
  }
}
int main(int argc,char **argv){
  if(argc<5)return 1;
  r=atoi(argv[1]);int h=atoi(argv[2]);denom=atoi(argv[3]);need=atoi(argv[4]);
  if(r<5||r>11||h>200||denom<1)return 1;
  dep=r-3;
  I c=1;
  for(int i=1;i<=r+1;i+=2)c=c/gcd(c,i)*i;
  if(c*powl(h*2,dep)>1e17L)return 1;
  for(int i=0;i<=r;i+=2)mu[i]=c/(i+1);
  for(int n=0;n<=1;n++){
    for(int j=1;j<=h;j++)if((j%denom!=0)==n)
      for(int i=0;i<=j;i++)if(gcd(i,j)==1){
        a[m]=i;b[m++]=j;if(i){a[m]=-i;b[m++]=j;}
      }
    if(!n)top=m;
  }
  I p[1]={1};rec(0,0,m,0,p);
  fprintf(stderr,"r=%d h=%d support=%d need=%d visits=%llu posts=%llu sq=%llu huge=%llu\n",r,h,denom,need,(unsigned long long)visits,(unsigned long long)posts,(unsigned long long)sq,(unsigned long long)huge);
}
