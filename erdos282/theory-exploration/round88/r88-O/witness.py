# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Construct X3 and X5 for every high level, then actual finite starts."""
from functools import lru_cache
from math import gcd,prod


def good(p,a,k):
    # D -> t D -> k D -> p-head -> a k D; all residues divided by D.
    out={}
    for t in range(1,p):
        for s in range(1,p):
            u=s*(s+t)%p
            z=u*(u+k)*pow(t,-1,p)%p
            if (z*z+a*k*k)%p:continue
            if (2*s+t)%p and (2*u+k)%p:out[t]=(s,u,z)
    return out


PARAM={11:(13,70,(17,0),(2,18)),13:(11,96,(14,10),(0,26))}
GOOD={13:good(13,1,2),11:good(11,2,1)}


def ok(q,u,x):
    p=PARAM[q][0]
    return 2**u<x<(2 if q==11 else 4)*2**u and x*pow(2,-u-(q==13),p)%p in GOOD[p]


@lru_cache(None)
def exponents(q,u):
    p,K,L,H=PARAM[q]
    if u<80+K:
        for a in range(1,50):
            for b in range(1,61,2):
                if ok(q,u,17**a*q**b):return a,b
        raise ValueError((q,u))
    a,b=exponents(q,u-K)
    for c,d in (L,H):
        if ok(q,u,17**(a+c)*q**(b+d)):return a+c,b+d
    raise AssertionError((q,u))


def all_levels():
    assert sorted(GOOD[11])==[2,3,8,9] and sorted(GOOD[13])==[3,5,8,10]
    for q,(p,K,L,H) in PARAM.items():
        lo=17**L[0]*q**L[1];hi=17**H[0]*q**H[1]
        assert lo<2**K<hi<(2 if q==11 else 4)*lo
        assert lo%p==hi%p==2**K%p
        assert L[1]%2==H[1]%2==0
        for u in range(80,80+K+750):
            a,b=exponents(q,u)
            assert a>=1 and b%2 and b>=1 and ok(q,u,17**a*q**b)
        print('q, verified base window, first pair, multipliers',q,(80,79+K),
              exponents(q,80),L,H)


def heads(L):
    H=[2**80]
    for u in range(80,80+L):
        for q in (11,13):
            a,b=exponents(q,u)
            H.extend((17**a*q**b,2**(u+1)))
    assert all(x>1 and 0<y<2*x and (x+y)%2 and gcd(x,y)==1 for x,y in zip(H,H[1:]))
    return H


def order(x,p):
    d=0
    while not x%p:x//=p;d+=1
    return d


def lifts(x,y,c,p,m):
    R=[v for v in range(1,p) if (v*(v+y)-x*c)%p==0 and (p==2 or (2*v+y)%p)]
    k=p
    while k<m and R:
        S=[]
        for v in R:
            a=(x*c-v*(v+y))//k%p
            d=(2*v+y)%p
            if d:S.append(v+k*(a*pow(d,-1,p)%p))
            elif a==0:S.extend(v+i*k for i in range(p))
        R=S;k*=p
    return R


def local(H,p):
    m=8 if p==2 else p
    S=list(range(1,m,2 if p==2 else 1))
    for x,y in reversed(list(zip(H,H[1:]))):
        m*=p**order(x,p)
        R=[]
        for c in S:
            R.extend(lifts(x,y,c,p,m))
        assert R
        # Future reverse steps need only the residue mod p (8 at two).
        S=list({a%(8 if p==2 else p):a for a in R}.values())
    return m,min(S)


def build(L,replay=True):
    H=heads(L)
    b=0;M=1
    for p in (2,11,13,17):
        m,r=local(H,p)
        b+=M*((r-b)*pow(M,-1,m)%m)
        M*=m
    assert M==8*11*13*17*prod(H[:-1])
    if b<=3*H[0]:b+=M
    if replay:
        d=b
        for x,y in zip(H,H[1:]):
            n=(d+x-1)//x
            n+=1-n%2
            assert d>3*x and x*n-d==y
            d*=n
            assert gcd(y,d)==1
        print('true replay, levels, seed, final denominator bitlength',L,H[0],b,d.bit_length())
    else:
        print('modular construction, not ordinary replay: levels, seed bitlength',L,b.bit_length())
    return b


if __name__=='__main__':
    print('roots',GOOD)
    all_levels()
    build(2)
    build(16,False)
