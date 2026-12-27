# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Finite red team: actual residue gates, all-root lifting and greedy replay."""
from itertools import product
from math import gcd,isqrt,prod

D,H,P,Q,Y=256,512,331,397,662


def template(bits):
    h=[D]
    for b in bits:
        h.extend([P,H,Q,H,P,D,Q])
        if b=='1':h.extend([Y,Q])
        h.append(D)
    return h+[P,H]


def fee(x):return 3 if x==Y else 1


def gates():
    for p in [P,Q]:
        assert all(p%d for d in range(2,isqrt(p)+1))
    assert pow(-D*Y,(Q-1)//2,Q)==1 and pow(-H*Y,(Q-1)//2,Q)!=1
    assert all(pow(-3,(p-1)//2,p)==1 for p in (P,Q))
    # Independent forward map modulo twice D; keep all signs at critical roots.
    def T(t):
        w=t*(t+Y)*pow(Q,-1,2*D)%(2*D)
        assert w%4==3
        return (w*(w+3*Q)//2*pow(3*P,-1,D))%D
    A=set(range(1,D,2))
    B={t for t in A if t*(t+D)%(2*D)==Q*(D-P)%(2*D)}
    C={T(t) for t in A}
    E={T(t) for t in C}
    assert B=={57,199} and B&C=={57} and len(C)==23
    assert E=={23,25,87,151,153,169,215,233} and not B&E
    assert {t for t in A if T(t)==57}=={3,103,131,231}
    assert all(T(t+D)==T(t) for t in A)
    assert all(T(t)%16==9 for t in A if t%4==3)
    print('dyadic images',len(A),len(C),len(E),'targets',sorted(B))
    G=[(P,[H,Q,H,P,D]),(P,[D,Q,D,P,H]),(P,[D,Q,Y,Q]),(P,[Q,D,P,H]),
       (Q,[D,P,H,Q,H]),(Q,[H,P,D,Q,D]),(Q,[H,P,D,Q,Y]),(Q,[Y,Q,D])]
    for p,h in G:
        good=[]
        for s in range(1,p):
            b=s
            regular=True
            for x,y in zip(h,h[1:]):
                g=fee(x)
                regular &= (2*b+g*y)%p!=0
                if x%p==0:
                    if (b+g*y)%p==0:
                        assert regular
                        good.append(s)
                    break
                b=b*(b+g*y)*pow(g*x,-1,p)%p
        print('chain',p,h,good)


def rowroots(x,y,c,p,m):
    # No simplicity filter. Start with every nonzero root mod p, including
    # possible multiple ones; lift by every allowed next digit.
    g=fee(x)
    t=g*x*c
    A=[a for a in range(1,p) if (a*(a+g*y)-t)%p==0]
    k=p
    while A and k<m:
        B=[]
        for a in A:
            d=(2*a+g*y)%p
            r=(t-a*(a+g*y))//k%p
            if d:
                B.append(a+(r*pow(d,-1,p)%p)*k)
            elif not r:B.extend(a+j*k for j in range(p))
        k*=p;A=B
    return A


def local(h,p):
    m=p if not h[-1]%p else 1
    A={1} if p==2 else {0}
    for x,y in reversed(list(zip(h,h[1:]))):
        z=x
        while z%p==0:m*=p;z//=p
        if m==1:continue
        A={a for c in A for a in rowroots(x,y,c,p,m)}
        assert A
    return m,A


def forward(h,b):
    M=2*prod(x*fee(x) for x in h[:-1])
    for x,y in zip(h,h[1:]):
        g=fee(x)
        assert b%2 and gcd(b,x)==1
        r=(x-b)%(2*x)
        assert r==g*y and gcd(b*b,r)==g
        N=(b+r)//x
        M//=g*x
        assert b*N%g==0
        b=b*N//g%M
    assert M==2 and b==1


def real(h,b):
    x=h[0]
    for y in h[1:]:
        assert b>3*x and gcd(x,b)==1
        n=(b+x-1)//x
        n+=1-n%2
        a=x*n-b
        b*=n
        c=gcd(a,b)
        assert c==fee(x)
        x=a//c;b//=c
        assert x==y
    return b.bit_length()


def census(bits):
    h=template(bits)
    m=len(bits);f=bits.count('1')
    R=[local(h,p) for p in (2,P,Q)]
    M2=2**(9+30*m-f)
    n,A=R[0]
    B={t%M2 for t in A}
    assert n%M2==0 and len(A)==len(B)*(n//M2)
    R[0]=(M2,B)
    assert [z for z,A in R]==[M2,P**(2*m+f+1),Q**(2*m+f)]
    assert [len(A) for z,A in R]==[16**m,2**(1+4*m+f),2**(2*m+2*f)]
    M=prod(z for z,A in R)
    T=[]
    for z,A in R:
        t=M//z
        T.append([v*t*pow(t,-1,z)%M for v in A])
    seen=set();sample={}
    for C in product(*T):
        b=sum(C)%M
        if b<=3*D:b+=M
        assert b not in seen
        seen.add(b)
        forward(h,b)
        sample.setdefault(b%3,b)
    assert len(seen)==2**(1+10*m+3*f)
    if m:assert len(sample)==3
    actual=[real(h,s) for s in sorted(set(sample.values())|{min(seen)})]
    print('word',bits or 'empty','classes',len(seen),'modulus',M,'minimum',
          min(seen),'full replay final bits',actual)


if __name__=='__main__':
    gates()
    for bits in ('','0','1'):census(bits)

