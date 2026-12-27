# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Generate strict words backward and recompute (1) prime by prime."""
from math import gcd,lcm,isqrt,prod
from fractions import Fraction as F
if not __debug__:raise RuntimeError
def factors(n):
    p=2;d={}
    while p*p<=n:
        while n%p==0:n//=p;d[p]=1+d.get(p,0)
        p+=1
    if n>1:d[n]=1
    return d
def test(word):
    t=len(word)-1
    R=sum(F(1,n*n) for n in word);q=R.denominator
    d=factors(q);L=lcm(*word);P=1;J=J1=1;B=q;factor=1
    V=list(map(factors,word))
    w=[2**(t-1-i) for i in range(t)]+[0]
    for n,k in zip(word,w):
        assert n==1+isqrt((R.denominator-1)//R.numerator)
        assert B%R.denominator==0
        factor*=(gcd(B,n*n)*B//R.denominator)**k
        B=lcm(B,n*n);R-=F(1,n*n)
    assert R==0 and B==L*L
    for p,h in factors(L).items():
        f=d.get(p,0);idx=[i for i,e in enumerate(V) if e.get(p)==h]
        P*=p**(f*w[idx[0]]+2*h*sum(w[i] for i in idx[1:]))
        if p%4==3 and 2*h>f:
            assert len(idx)>=3
            J*=p**h
            if V[t].get(p,0)!=V[t-1].get(p,0):J1*=p**h
    assert factor%P==0 and 4*L*L*factor<=(4*q)**(2**t)
    assert 2*word[-1]*J*J1<=(4*q)**(2**(t-1))
    return 1,int(J>1),int(J1>1)
if __name__=='__main__':
    counts=[0]*3
    for z in range(5,14):
        for x in range(z+1,61):
            for y in range(x+1,401,3):
                if x**3>4*y*y or z**3>4*x*x:continue
                if (x-1)**2*(y*y+x*x)>=x*x*y*y:continue
                if (z-1)**2*(x*x*y*y+z*z*(x*x+y*y))>=z*z*x*x*y*y:continue
                counts=[a+b for a,b in zip(counts,test([z,x,y]))]
    print('triples, J, J1',counts)
    for v in ([6,15,52,375],[6,15,52,376],[6,18,90,630],[6,18,90,631],[6,18,91,631],[5,12,36,180,2160],[5,12,36,180,2161]):
        print(v,test(v))
