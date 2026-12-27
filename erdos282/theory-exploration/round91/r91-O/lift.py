# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Finite 4-prime starts; backward lifts and forward exact checks."""
from math import gcd,prod
from hashlib import sha256

S=(2,3,5,7,11)
E8=[(496,167),(1158,6),(696,21),(823,126),(472,185),
    (36,407),(598,67),(431,267),(744,1)]
E16=[(6,467),(1078,6),(30,303),(917,64),(316,257),(130,345),
     (578,53),(873,81),(626,47),(990,40),(576,55),(829,98),
     (602,65),(42,379),(622,35),(785,115),(578,83)]
V5=(1,2,3,4,4,3,2,1)
V11=(1,-1,-1,1)*2
YEXP=((4,8),(3,6),(4,3),(3,11),(4,18),(3,16),(4,13),(3,1))


def make(E):
    H=[]
    for j,(a,b) in enumerate(E):
        i=j//2
        if j%2:
            x=2**a*7**b
            assert a>=3 and a%2==i%2 and b%2==(i//2)%2
            assert x%5==V5[i%8] and (x-V11[i%8])%11==0
        elif i%2:
            x=3**a*11**b
            assert a%2==0 and b%2==1 and x%5 in (1,4)
        else:
            x=3**a*5**b
            assert a%2==0 and b%2==1 and x%11==9
        H.append(x)
    assert all(x<y<2*x and gcd(x,y)==1 for x,y in zip(H,H[1:]))
    return H


def order(x,p):
    a=0
    while x%p==0:x//=p;a+=1
    return a


def root(a,b,c,x,p,m):
    # Solve a*v^2+b*v+c=0 modulo m from a simple root x at p.
    h=p;u=pow(2*a*x+b,-1,p)
    assert (a*x*x+b*x+c)%p==0
    while h<m:
        h=min(m,h*h)
        x=(x-u*(a*x*x+b*x+c))%h
        u=u*(2-(2*a*x+b)*u)%h
    assert (a*x*x+b*x+c)%m==0
    return x


def local(H,p):
    m=8 if p==2 else p
    states=list(range(1,m,2 if p==2 else 1))
    for x,y in reversed(list(zip(H,H[1:]))):
        m*=p**order(x,p)
        out={}
        for t in states:
            if p==2 and x%2:
                d=x*t+(y//2)**2
                if d%8!=1:continue
                k=(d-1)//8
                w=root(2,1,-k,k%2,p,max(2,m//8))
                v=(1+4*w-y//2)%m
                assert (v*(v+y)-x*t)%m==0
                out[v%8]=v
                continue
            for s in range(1,p):
                if (s*(s+y)-x*t)%p or not (2*s+y)%p:continue
                v=root(1,y,-x*t,s,p,m)
                out[v%(8 if p==2 else p)]=v
        assert out,(p,x,y)
        states=list(out.values())
    return m,min(states)


def seed(H):
    B=0;M=1
    for p in S:
        m,c=local(H,p)
        B+=M*((c-B)*pow(M,-1,m)%m)
        M*=m
    assert M==8*3*5*7*11*prod(H[:-1])
    if B<=3*H[0]:B+=M
    return B


def check(H,B,ordinary):
    x0=H[0]
    assert B>3*x0
    b=B;M=prod(S)*prod(H[:-1])
    for x,y in zip(H,H[1:]):
        if ordinary:
            assert gcd(b,x)==1 and b>3*x
            n=(b+x-1)//x
            if n%2==0:n+=1
            assert x*n-b==y
            b*=n
            assert gcd(b,y)==1
        else:
            assert M%(2*x)==0 and (x-b)%(2*x)==y
            assert gcd(b,prod(S))==1
            M//=x
            b=b*((b+y)//x)%M
    assert gcd(b,prod(S))==1
    sha=sha256(B.to_bytes((B.bit_length()+7)//8,'big')).hexdigest()
    print('rows',len(H)-1,'ordinary',ordinary,'seed bits',B.bit_length(),
          'seed SHA256',sha,'final b bits' if ordinary else 'b mod final',b.bit_length() if ordinary else b)


if __name__=='__main__':
    for E in (E8,E16):
        H=make(E)
        k=190 if E==E8 else 188
        assert all(k*x<100*y for x,y in zip(H,H[1:]))
        B=seed(H)
        check(H,B,False)
        if E==E8:check(H,B,True)
