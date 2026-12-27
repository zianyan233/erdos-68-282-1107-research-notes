# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""All inverse roots (including any critical residues) and actual 8-row replays."""
from math import gcd,prod
from itertools import product


def word(D,P,Q,t):
    return [D,P,2*D,Q,2*D,P,D,Q]*t+[D]


def dyadic(D,P,Q,t):
    H=word(D,P,Q,t)
    u=D.bit_length()-1
    depth=3+t*(4*u-2)
    def test(b):
        k=depth+1
        for x,y in zip(H,H[1:]):
            if x%2==0:
                if (x-b)%(2*x)!=y:return None
                k-=x.bit_length()-1
                b=b*((b+y)//x)%(1<<k)
            else:
                k+=1
                b=b*(b+y)*pow(x,-1,1<<k)%(1<<k)
        assert k==4 and (b+P)%8==0
        return b
    N=0
    for b in range(-P%8,1<<depth,8):
        w=test(b)
        if w is None:continue
        assert w^test(b+(1<<depth))==8
        N+=1
    assert N==16**t
    print('dyadic depth / classes',depth,N)


def local(p,H):
    # Direct brute lifting at each odd prime; at two retain all inverse residues
    # until the very end and only then project onto the smaller lap modulus.
    m=p if H[-1]%p==0 else 1
    S=list(range(1,p)) if m>1 else [0]
    for x,y in reversed(list(zip(H,H[1:]))):
        u=x
        while not u%p:
            u//=p;m*=p
        if m==1:continue
        A=set()
        for b in S:
            target=x*b
            B=[0];k=1
            while k<m and B:
                B=[w for v in B for w in range(v,p*k,k) if w%p
                   and (w*(w+y)-target)%(p*k)==0]
                k*=p
            A.update(B)
        assert A
        S=A
    return m,S


def gap_table():
    D=2**17;P=59**3;Q=61**3
    for p,a,b,c,d in ((59,D,Q,D,2*D),(59,2*D,Q,2*D,D),
                      (61,D,P,2*D,2*D),(61,2*D,P,D,D)):
        t=b*pow(a,-1,p)%p;k=c*pow(a,-1,p)%p;l=d*pow(a,-1,p)%p
        good=[]
        for s in range(1,p):
            w=s*(s+t)%p
            z=w*(w+k)*pow(t,-1,p)%p
            if (z*z+k*l)%p==0:
                assert (2*s+t)%p and (2*w+k)%p
                good.append(s)
        print('gap',p,t,k,l,good)


def replay():
    H=word(2**17,59**3,61**3,1)
    A=[local(p,H) for p in (2,59,61)]
    m,S=A[0]
    assert m==2**71 and len(S)==64
    T={s%(m//4) for s in S}
    assert len(T)==16
    A[0]=(m//4,T)
    assert [len(S) for m,S in A]==[16,8,8]
    M=prod(m for m,S in A)
    assert M==2**69*59**6*61**6
    L=[]
    for m,S in A:
        r=M//m
        L.append([s*r*pow(r,-1,m)%M for s in S])
    found=set()
    for C in product(*L):
        b=sum(C)%M
        if b<=3*H[0]:b+=M
        assert b not in found
        found.add(b)
        for x,y in zip(H,H[1:]):
            assert gcd(x,b)==1 and b>3*x
            n=(b+x-1)//x
            n+=1-n%2
            r=x*n-b
            b*=n
            assert r==y and gcd(b,r)==1
    assert len(found)==1024
    print('modulus, replays, minimum',M,len(found),min(found))


if __name__=='__main__':
    dyadic(8,11,13,2)
    dyadic(16,19,29,1)
    gap_table()
    replay()

