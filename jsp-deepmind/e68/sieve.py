"""AD: finite numerical cross-check; never substitutes H_m for the full value."""
from fractions import Fraction as Q
from itertools import product
from math import exp,cos,ceil,factorial as A,fsum,sqrt,pi,prod,log
from random import Random

def ga(x):
    return exp(-pi*x*x)
def rt(h,x):  # real-space theta
    m=ceil(4*sqrt(h))+1
    u=float(x%1)
    return fsum(ga((u-l)/sqrt(h)) for l in range(-m,m+1))/sqrt(h)
def cut(h):
    b=ceil(4/sqrt(h))
    return range(-b,b+1)

def direct(s,h,f,a):
    vals=[];pr=[]
    for t in cut(s):
        w=ga(t*sqrt(s))*prod(rt(hh,t*x) for hh,x in zip(h,f))
        vals.append(w);pr.append(w*cos(2*pi*float((a*t)%1)))
    return fsum(pr)/fsum(vals),fsum(vals)

def dual(s,h,f,a):
    n1=[];n2=[];L=[];L2=[];L0=[];best=0.
    for v in product(*map(cut,h)):
        z=sum((x*b for x,b in zip(f,v)),Q(0))
        g=exp(-pi*sum(hh*b*b for hh,b in zip(h,v)))
        r=(a-z)%1
        best=max(best,g*ga(float(min(r,1-r))/sqrt(s)))
        n1.append(g*rt(s,a-z))
        n2.append(g*rt(s,-z))
        L.append(g*ga(float(a-z)/sqrt(s)))
        L2.append(g*ga(float(2*a-z)/sqrt(s)))
        L0.append(g*ga(float(z)/sqrt(s)))
    l,l2,l0=map(fsum,(L,L2,L0))
    assert l**4<=l2*l0**3+1e-12*max(1,l0**4)
    c=s+sum(float(x)**2/t for t,x in zip(h,f))
    assert l<=l0*ga(float(a)/sqrt(c))+1e-11*l0
    value=fsum(n1)/fsum(n2)
    assert best-2e-11<=value<=rt(c,a)*sqrt(c)+2e-11
    return value,fsum(n2)

def test(s,h,f,a):
    v,z=dual(s,h,f,a)
    w,t=direct(s,h,f,a)
    assert abs(v-w)<2e-10 and abs(t/z-1)<3e-11 and t*sqrt(s)>=1-1e-10
    return v,abs(v-w),t

def sample():
    r=Random(88153)
    errs=[]
    for k in range(1,4):
        for _ in range(20):
            h=[r.uniform(.16,1.4) for _ in range(k)]
            f=[Q(r.randint(-5,5),r.randint(1,15)) for _ in range(k)]
            v,e,t=test(r.uniform(.004,.3),h,f,Q(r.randint(-9,9),20))
            errs.append(e)
    print("independent grids",len(errs),"max difference",max(errs))
    for m,k in ((2,1),(2,2),(2,3),(3,1),(3,2)):
        B=A(m+1)
        H=sum(Q(1,A(n)-1) for n in range(2,m+1))
        # finite input to both computations, common cutoff 18
        f=[sum(Q(1,A(n)**i) for n in range(m+1,19)) for i in range(1,k+1)]
        h=[4/B**2+k*float(x)/B for x in f];s=B**(-2*k)
        for q in (1,2,5):
            v,e,t=test(s,h,f,q*H)
            print("m K q",m,k,q,"D",v,"err",e,"Z",t)
    # pure thin ray shows that retaining only one nearest integer can be false
    v,e,t=test(.4,[1.],[Q(0)],Q(1,2))
    u=ga(.5/sqrt(.4))
    print("nearest-only failure",v,">",u)
    assert v>u+1e-2

if __name__=='__main__':sample()

