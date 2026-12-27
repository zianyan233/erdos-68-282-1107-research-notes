# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Enumerate every local root, even ramified ones, then replay every CRT start."""
from itertools import product
from math import gcd,prod
from collections import Counter


def roots(x,y,c,m,p):
    R=[0];k=1
    while R and k<m:
        R=[u for r in R for t in range(p)
           if ((u:=r+t*k)*(u+y)-x*c)%(p*k)==0]
        k*=p
    return R


def local(H,p):
    # No constraints after the last p-head, except parity at p=2.
    m=p if p==2 or H[-1]%p==0 else 1
    R=list(range(1,m)) if m>1 else [0]
    for x,y in reversed(list(zip(H,H[1:]))):
        z=x
        while z%p==0:z//=p;m*=p
        R={v for c in R for v in roots(x,y,c,m,p) if m==1 or v%p}
    return m,sorted(R)


def example(extra):
    H=[3**12*5**5,2**4*7**8,3**4*11**5,2**3*7**6,3**2*5**5,2**4*7**3]
    S=[2,3,5,7,11]
    if extra:
        S.append(113)
        H=[x*(113**20 if i%2==0 else 2**80*7**20) for i,x in enumerate(H)]
    assert all(0<y<2*x and gcd(x,y)==1 for x,y in zip(H,H[1:]))
    Q=[local(H,p) for p in S]
    M=prod(m for m,R in Q)
    assert M==14*prod(H[:-1])
    count=prod(len(R) for m,R in Q)
    assert count==12*2**(2*len(S))
    print('K, local roots, classes, modulus bits',len(S)-1,[len(r) for m,r in Q],count,M.bit_length())
    lifts=[]
    for m,R in Q:
        j=M//m
        t=j*pow(j,-1,m)
        lifts.append([t*r%M for r in R])
    seen=set()
    for C in product(*lifts):
        B=sum(C)%M
        assert B not in seen
        seen.add(B)
        b=B if B>3*H[0] else B+M
        for x,y in zip(H,H[1:]):
            n=(b+x-1)//x
            if n%2==0:n+=1
            assert b>3*x and gcd(x,b)==1 and x*n-b==y
            b*=n
            assert gcd(y,b)==1
    assert len(seen)==count
    print('ordinary replays',len(seen))


def gates():
    Y=[16,17,13,19,9,8,12,6]*2
    hist=Counter()
    for p,first in ((5,0),(11,1)):
        for i in range(first,8,2):
            for x in ((1,4) if p==5 else (9,)):
                A,B,C=(Y[j] for j in range(i,i+3)) if p==5 else tuple(1 if j%4 in (0,3) else -1 for j in range(i,i+3))
                simple=critical=0
                for s in range(1,p):
                    w=s*(s+x)*pow(A,-1,p)%p
                    z=w*(w+B)*pow(x,-1,p)%p
                    if (z*z+B*C)%p:continue
                    assert (2*w+B)%p and z
                    if (2*s+x)%p:simple+=1
                    else:critical+=1
                assert simple==2 and critical==int(p==5)
                if p==5:
                    for t in range(x,25,5):
                        w=-t*t*pow(4*A,-1,25)%25
                        z=w*(w+B)*pow(t,-1,25)%25
                        hist[(z*z+B*C)%25]+=1
    assert hist=={5:40}
    assert [s for s in range(1,11) if (s*(s+1)*pow(9,-1,11))**2%11==1]==[1,4,6,9]
    print('critical residues mod 25',dict(hist))


if __name__=='__main__':
    gates()
    example(False)
    example(True)
