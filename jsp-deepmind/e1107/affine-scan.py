"""三次轨道的精确算术搜索。只用有理数，(A t+B)^3 乘固定 3-full 权。"""
from fractions import Fraction as F
from math import gcd, lcm, prod
from itertools import combinations
from functools import lru_cache

@lru_cache(None)
def fac(n):
    assert n > 0
    i=2
    a={}
    while i*i<=n:
        while n%i==0:
            a[i]=a.get(i,0)+1
            n//=i
        i+=1+(i%2)
    if n>1:a[n]=1
    return a

def need(z):
    """最小正整数 L 使 z L^3 是 3-full 整数。"""
    a,b=fac(z.numerator),fac(z.denominator)
    l=prod(p**(1 if e<3 else 0) for p,e in a.items())
    l*=prod(p**(e//3+(2 if e%3 else 0)) for p,e in b.items())
    k=z*l**3
    assert k.denominator==1
    return l,int(k)

def join(old,r,q):
    a,m=old
    g=gcd(m,q)
    if (r-a)%g:return None
    return ((a+m*((r-a)//g*pow(m//g,-1,q//g)%(q//g))),m*(q//g))

def formula(t,b,a,m=1,start=(0,1)):
    # f(x) = m (x^3 + b x + a)
    out=[]
    u=start
    for i,x in enumerate(t):
        r,s,v=t[:i]+t[i+1:]
        wt=m*(a-F(b,3)*(r+s+v)-r*s*v)/((x-r)*(x-s)*(x-v))
        if wt<=0:return
        if not isinstance(wt,F): raise TypeError
        d,e=x.denominator,x.numerator
        l,k=need(wt/d**3)
        if gcd(l,d)>1:return
        u=join(u,-e*pow(d,-1,l)%l,l)
        if u is None:return
        out.append((d,e,l,k))
    return u,out

def allform(nodes,b,a,m=1,start=(0,1)):
    for t in combinations(nodes,4):
        if t[0]>=0 or t[-1]<=0:continue
        f=formula(t,b,a,m,start)
        if f:yield f

def pool(A,den):
    return sorted({F(j,i) for i in range(1,den+1) for j in range(-A*i,A*i+1)})
if __name__=='__main__':
    for b in (1,3,6):
        for a in range(0,12):
            fs=list(allform(pool(5,1),b,a))
            if fs:print(b,a,len(fs),min(fs,key=lambda f:f[0][1]))
            else: print(b,a,0)
