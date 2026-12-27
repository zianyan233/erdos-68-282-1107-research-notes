# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Actual three subtractions at the exceptional quarter centre; no primality assumption on p,r,t."""
from math import gcd,isqrt
if not __debug__:raise RuntimeError()
def primes(n):
    return [q for q in range(2,n+1) if all(q%d for d in range(2,isqrt(q)+1))]
def lift(P,K):
    H=P**3; M=60*193*11
    for i in range(10):
        L=M*(isqrt(H//(21*193**2))//M+i)
        x=193**2*(1+7*L*L); y=2*(x-1)//3; z=y-3; a=9*y//4-2
        if L>0 and a*x*y*z%P:break
    else: raise ValueError()
    assert x%9==7 and x%5==4 and x%7==2 and y%32==0
    p,m=0,1
    def merge(res,mod):
        nonlocal p,m
        p+=m*((res-p)*pow(m,-1,mod)%mod)
        m*=mod
    merge(x,2*y)
    merge(1,z)
    merge(x*pow(a,-1,P),P)
    root=next(42+193*j for j in range(193) if (7*(42+193*j)**2+4)%193**2==0)
    merge(root,193**2)
    merge(2*L,1+7*L*L)
    def T(v):return (a*v-x)*v
    def N(v):return T(v)*(T(v)+3*y)+3*x*z
    merge(next(v for v in range(1,9,3) if (T(v)+3*y-3*x)%9==0),9)
    merge(next(v for v in range(1,25,5) if N(v)%25),25)
    for q in primes(K):
        if q<7 or z%q==0:continue
        if x%q==0 or y%q==0:
            for j in range(q):
                v=p+j*m
                if (T(v)+3*y)%(x*q) and N(v)%(x*y*q):
                    p=v;m*=q;break
            else:raise AssertionError(q)
        else:
            merge(next(v for v in range(1,q) if v*(T(v)+3*y)*N(v)%q),q)
    p+=m*H**2
    b=a*p-x
    r=(b*p+3*y)//(3*x)
    t=(b*p*r+z)//(5*y)
    return (P,K,L,a,b,p,r,t,x,y,z)
def barrier(p,r):
    j=-pow(r,-1,p)%p
    while r*j%3!=1:j+=p
    w=min(j*r,3*p*r-1-j*r)
    return w if w<=p*r else 3*p*r-2*w-2
if __name__=='__main__':
    for P,K in [(1000003,97),(1000033,257),(1000037,701)]:
        assert all(P%q for q in primes(isqrt(P)))
        _,_,L,a,b,p,r,t,x,y,z=lift(P,K)
        assert b%P==0 and b%3==0 and gcd(a,b)==1 and gcd(p,r)==gcd(r,t)==1
        A,B=a,b
        for d,g,X in [(p,1,x),(3*r,3,y),(5*t,1,z)]:
            R=A*d-B
            assert d%2==1 and 0<R<2*A and R==g*X and gcd(R,d*B)==g
            A,B=X,d*B//g
        assert all((p*r*t)%q for q in primes(K))
        assert p%3==r%3==1 and t%3==2
        assert p*r-barrier(p,r)==2*((p-x)//y)*r+2
        assert r*t-barrier(r,t)==2*((30*r-5*y)//z)*t+2
        print(P,K,L,'bits',p.bit_length(),r.bit_length(),t.bit_length(),'s,d',2*x-3*y,y-z)
