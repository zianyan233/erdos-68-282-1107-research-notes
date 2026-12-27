"""p-adic descent diagnostics for actual four-root fibres; standard library only."""
from math import gcd
from fractions import Fraction as F
import runpy
table=runpy.run_path('markoff-check.py')['table']

def ordpole(t,p):
    j=0
    b=t.denominator
    while b%p==0:
        b//=p
        j+=1
    return j

def check(H,p,k,t):
    X=[F(2*(t[0]+t[i]),H*p**k)-1 for i in range(1,4)]
    n=sum(a**3 for a in t)//p**(3*k)
    K=F(16*n-H**3,3*H**3)
    def tests():
        x,y,z=X
        assert max(abs(z) for z in X)<1 and x*x+y*y+z*z+2*x*y*z==K
    tests()
    l=[ordpole(x,p) for x in X]
    if not max(l):
        assert all(ti%p**k==0 for ti in t)
        return None
    j=max(l)//gcd(*l)
    chain=[]
    while True:
        X.sort(key=lambda v:-ordpole(v,p))
        x,y,z=X
        a,b,c=[ordpole(v,p) for v in X]
        chain.append((a,b,c))
        if c==0:
            assert a==b>0
            break
        assert a==b+c
        X[0]=-x-2*y*z
        tests()
        assert ordpole(X[0],p)==b-c
    nmr=z*H**j
    assert nmr.denominator==1 and int(nmr-H**j)%2==0
    assert pow(int(nmr)**2-H**(2*j),(p-1)//2,p) in (0,1)
    return chain,int(nmr),j

def inert(H,p,k):
    return all(pow(c*c-H**(2*k),(p-1)//2,p)==p-1 for c in range(H%2,H**k,2))

def sample(H,p,k):
    base,_=table(H,1)
    lifted,w=table(H,p**k)
    if inert(H,p,k): assert base==lifted
    extra=sum(lifted.values())-sum(base.values())
    failure=next((n for n in lifted.keys()-base.keys()),None)
    draws=[]
    for n,t in w.items():
        if lifted[n]>base.get(n,0) and (q:=check(H,p,k,t)):
            draws.append((n,t,q))
    print('H,p,k',H,p,k,'inert',inert(H,p,k),'new tuples',extra,'new targets',
          len(lifted.keys()-base.keys()),'primitive sample',draws[:1],flush=True)

for H,p,k in [(5,19,1),(7,17,1),(9,31,1),(11,61,1),(15,503,1),(16,131,1),
              (7,17,2),(11,5,2),(7,5,3),(6,7,3),(5,7,3),(5,5,1)]:
    if gcd(6*H,p)==1: sample(H,p,k)

