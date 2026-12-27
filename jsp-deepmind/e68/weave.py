"""AI2. Integer/rational checks on both boxes. Use binary exponents."""
from fractions import Fraction as F
from math import factorial, isqrt
from collections import Counter
from crown import vp, fv, primes

def grid(p,I,J):
    assert I<=p
    a=[pow(factorial(t),-1,p) for t in range(I)]
    freq=Counter();N=0;Z=0
    for k in range(J):
        at={};x=y=0
        for i,f in enumerate(a):
            v=pow(f,k,p);x=(x+v)%p;y=(y+v*v)%p
            if x:
                b= -y*pow(x*x,-1,p)%p
                freq[b]+=1
                w=at.setdefault(b,[])
                if len(w)>1:
                    _,e,r=w[-2];_,l,t=w[-1]
                    u,U=l-e,t-r;z,V=x-l,y-t
                    assert ((U-b*u*u)*z-(V+b*z*z)*u)%p==0
                    N+=1
                w.append((i,x,y))
            else:Z+=1
    assert sum(freq.values())==I*J-Z
    print('p I J',p,I,J,'x=0',Z,'most frequent B',freq.most_common(1),'triple',N)
def box(l,m):
    a=[1];n=0
    while a[-1]<=1<<(2*l):n+=1;a.append(a[-1]*n)
    bins=[[],[]];z=[F(0),F(0)]
    for i in range(m+1,n):
        t=0;v=1
        while v*a[i]<=1<<(2*l):
            t+=1;v*=a[i]
            j=int(v>1<<l)
            bins[j].append((i,t))
            z[j]+=F(1,v)
    u,v=z
    counts=hits=0;drop=[]
    expression=[v+b*u*u for b in (-1,1,2)]
    for p in primes(n):
        if p<=max(8,m):continue
        k=max([t for i,t in bins[0] if i==p],default=0)
        if not k:continue
        if not (1<<(2*l))<a[p]**(2*k+1):continue
        if any(t*fv(i,p)>=(j+1)*k for j in range(2) for i,t in bins[j] if i>=2*p):continue
        s=max(i-p for i,t in bins[0] if t==k and i>=p)
        assert s<p
        kk=(k,2*k)
        for j in range(2):
            assert [(i,t) for i,t in bins[j] if t*fv(i,p)==kk[j]]==[(p+r,kk[j]) for r in range(s+1)]
        x,y=[sum(pow(a[r],-t,p) for r in range(s+1))%p for t in kk]
        for b,f in zip((-1,1,2),expression):
            counts+=1
            e=vp(f.denominator,p)
            assert ((y+b*x*x)%p!=0)==(e==2*k)
            if e!=2*k:
                hits+=1
                if x*y and s>0:drop.append((l,m,p,k,s,b,e,x,y))
    return counts,hits,drop
def real():
    c=h=0;e=[]
    for l in range(44,780,3):
        u,v,w=box(l,2+isqrt(l)//6);c+=u;h+=v;e+=w
    print('box checks',c,'modp-cancellations',h,'multirow nonzero individual',len(e))
    print('l m p k i B exponent Z1 Z2',e[:4])
    assert e
if __name__=='__main__':
    for p,I,J in ((43,40,45),(83,81,205),(307,250,804),(541,500,100),(983,977,100)):grid(p,I,J)
    real()
