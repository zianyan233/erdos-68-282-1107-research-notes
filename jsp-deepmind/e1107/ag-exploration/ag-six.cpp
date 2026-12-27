#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <functional>
#include <array>
using namespace std;
const int p[]={2,3,5,7,13,19,11,31};
const int E[]={0,4,5};
const int reps[8][3]={{1},{1,2,4},{1},{1,2,4},{1,2,4},{1,2,4},{1},{1,3,9}};
double L[8][25][2000],W[8][25],prob[2000], v[2000];
int cnt[8],K,T;
double G(int i,int a){
 int z=p[i]; if(z==3)return (1+2*cos(2*M_PI*a/9))/3;
 if(z%3==2)return 0;
 double ans=0;
 for(int j=0;j<z;++j)ans+=cos(2*M_PI*(a*j*j*j%z)/z);
 return ans/z;
}
double f(int i,int e,int a){
 if(e<=0)return 1;
 int z=p[i];
 double g=G(i,a);
 if(z==3) return ((e-1)%3==0?0:(e-1)%3==1?g:1./3)/pow(z,(e-1)/3);
 return ((e-1)%3==0?g:1./z)/pow(z,(e-1)/3);
}
double energy(int i,const double *d){
 if(i==K){
   double s=0;
   for(int k=0;k<T;k++)s+=d[k];
   double t=s*s*s;return t*t;
 }
 double a[2000],ans=0;
 for(int j=0;j<cnt[i];j++){
   for(int k=0;k<T;k++) a[k]=d[k]*L[i][j][k];
   ans+=energy(i+1,a)*W[i][j];
 }
 return ans;
}
int main(int argc,char**argv){
 K=argc-3;
 T=1; double diag=1;
 for(int i=0;i<K;i++)T*=3;
 for(int k=0;k<T;k++)prob[k]=1;
 for(int i=0;i<K;i++){
   int z=p[i];
   double b=atof(argv[i+1]),a=pow(z,-4./3)+pow(z,-5./3);
   double unit=(i<2?atof(argv[argc-2+i]):1), u=1-1./z;
   double w0=unit*u+1./z;
   diag*= (unit*unit*u+1./z+b*b*a)/pow(w0+b*a,2);
   int s=0;
   for(int e=0;e<=8;e++){
     int m=z%3==2?1:3;
     if(!e)m=1;
     double w=e?pow(z,e-1)*(z-1)/m:1;
     if(e>=6)w/=1-pow(z,-3);
     for(int h=0;h<m;h++){
       W[i][s]=w;
       for(int k=0;k<T;k++){
         int u=reps[i][h],l=k,v=0;
         for(int r=0;r<K;r++,l/=3){
           if(i==r){v=E[l%3];continue;}
           for(int t=0;t<E[l%3];t++)u=u*p[r]%(z==3?9:z);
         }
         if(s==0)prob[k]*=(v?b*pow(z,-v/3.):1)/(w0+b*a);
         L[i][s][k]=f(i,e-v,u); if(!v)L[i][s][k]+=(unit-1)*(f(i,e,u)-f(i,e-3,u)/z);
       }
       s++;
     }
   }
   cnt[i]=s;
 }
 printf("L6 %.9f D %.8f\n",energy(0,prob),6*pow(diag/tgamma(4./3),3));
}
