# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Alternate overcount for §4; forward-only CRT and digit verification for §5."""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd,prod


def short():
    for p in (3,5):
        for s,t in product(range(p),range(1,p)):
            w=s*(s+t)%p
            if p==3:
                assert w*(w+1)%p==0
            else:
                z=w*(w+2)*pow(t,-1,p)%p
                assert (z*z+4)%p
    # Enumerate the two possible odd residue classes on a single bridge.
    for odd,even in product((1,3,5,7),repeat=2):
        if odd*even%8==7 and odd in (1,3) and even in (1,5):
            assert (odd,even)==(3,5)
    print('odd-level tests passed')


@lru_cache(None)
def boxes(b):
    # Enlarge each phase interval on a dyadic log grid, entirely with integers.
    M=256
    a=[(b**(i*M)).bit_length()-1 for i in range(28)]
    S=set()
    for s in range((b**M).bit_length()//2+1):
        m=0
        for h in a:
            low=(2*s+h)//(2*M)
            high=(2*(s+1)+h)//(2*M)
            if low>=28:break
            m|=(1<<low)|(1<<high)
        S.add(m)
    return S


def bases():
    P=[p for p in range(3,256,2) if all(p%d for d in range(2,p))]
    pairs=set()
    for x,y,z in product((1,3,5,7),repeat=3):
        R=(x,y,z)
        for a,b,c in product((1,-1),repeat=3):
            L={(0,1):a,(1,2):b,(2,0):c}
            for (i,j),v in list(L.items()):
                L[j,i]=v*(-1)**((R[i]//2)*(R[j]//2))
            possible=False
            slots=[]
            for i in range(3):
                j,k=(i+1)%3,(i+2)%3
                odd=set()
                for e in (0,1):
                    if not all((-1)**int(R[h]>=5)*L[i,h]**e==1 for h in (j,k)):
                        continue
                    X=[R[j]**u*R[k]**v%8 for u,v in product(range(2),repeat=2)]
                    for f,g in product(X,repeat=2):
                        if f*g%8!=3:continue
                        if f>=5:possible=True
                        odd.add(e)
                if odd:slots.append((R[i],odd))
            if not possible:continue
            assert 1<=len(slots)<=2
            assert all(r==7 for r,O in slots if len(O)==2)
            if len(slots)==1:continue
            (r,I),(s,J)=slots
            for p,q in product(P,repeat=2):
                if p==q or (p%8,q%8)!=(r,s):continue
                t,u=p**(3-len(I)),q**(3-len(J))
                if t>=256 or u>=256:continue
                if 1 in I and not any((m*m+2*p)%q==0 for m in range(q)):continue
                if 1 in J and not any((m*m+2*q)%p==0 for m in range(p)):continue
                pairs.add(tuple(sorted((t,u))))
    mask=(1<<28)-1
    for t,u in pairs:
        assert all((a|b)&mask!=mask for a,b in product(boxes(t),boxes(u)))
    print('independent enlarged-grid pairs',len(pairs))
    assert len(pairs)==22


def verify(L,ordinary):
    from witness import build,heads
    H=heads(L)
    b=build(L,False)
    M=prod(H[:-1])*2*11*13*17
    F=Fraction(H[0],b)
    for x,y in zip(H,H[1:]):
        assert M%(2*x)==0 and gcd(b,x)==1
        r=(x-b)%(2*x)
        assert r==y and gcd(y,b)==1
        if ordinary:
            assert F.numerator==x
            n=(F.denominator-1)//x+1
            n+=(n+1)%2
            F-=Fraction(1,n)
            assert F.numerator==y
        M//=x
        b=b*((b+r)//x)%M
    assert M==2*11*13*17
    assert gcd(b,M)==1
    print('forward modular check',L,'ordinary replay',ordinary)


if __name__=='__main__':
    short()
    bases()
    verify(2,True)
    verify(16,False)
