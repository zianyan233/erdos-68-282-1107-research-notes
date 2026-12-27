# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Residue-only inverse test and independent forward verification."""
from itertools import product
from math import gcd
from lift import E8,E16,YEXP,make,seed


def phases():
    V=[2**c*7**d for c,d in YEXP]
    assert [x%5 for x in V]==[1,2,3,4,4,3,2,1]
    assert [x%11 for x in V]==[1,10,10,1]*2
    for i,(c,d) in enumerate(YEXP):
        assert c>=3 and c%2==i%2 and d%2==i//2%2
        for p in (3,5,11):
            assert pow(2,20,p)==pow(7,20,p)==1
    # Work in actual (not scaled) residues. Exhaust all terminal units mod p^2.
    count=0
    for p in (5,11):
        m=p*p
        for i in range(8):
            if (p==5)!=(i%2==0):continue
            for x in ((1,-1) if p==5 else (9,)):
                H=(V[i],x,V[(i+1)%8],p,V[(i+2)%8])
                # Require at the zero head exactly b = -Y mod p;
                # solve all possible lifts at that head independently.
                for y in range(-H[-1]%p,m,p):
                    R={y}
                    for a,b in reversed(list(zip(H[:3],H[1:4]))):
                        R={t for t in range(m) if t%p and (2*t+b)%p and
                           t*(t+b)*pow(a,-1,m)%m in R}
                        assert R
                    count+=1
    assert (-5*11)%7 in {v*v%7 for v in range(1,7)}
    assert all((x*y+1)%3==0 for x,y in zip(V,V[1:]+V[:1]))
    print('unit endpoint lifts for the nontrivial gaps',count)


def anchors():
    # Four unmarked heads; roles B,D must use at least two odd primes.
    R=[{i for i in range(3) if mask>>i&1} for mask in range(1,8)]
    out=0
    for A,B,C,D in product(R,repeat=4):
        if len(B)<2 or len(D)<2 or A&B or B&C or C&D:continue
        assert A==C and B==D and len(A)==1 and len(B)==2
        out+=1
    assert out==3
    print('unmarked support patterns, all forbidden',out)


def check(E):
    H=make(E)
    B=seed(H)
    P=2*3*5*7*11
    for x in H[:-1]:P*=x
    for i,(x,y) in enumerate(zip(H,H[1:])):
        assert 100*y>(190 if len(E)==9 else 188)*x
        z=B%(2*x)
        n=(z+x-1)//x
        n+=1-n%2
        assert x*n-z==y
        n+=(B-z)//x
        B*=n
        assert not B%2==0 and gcd(B,y)==1
        P//=x
        B%=P
    assert gcd(B,P)==1
    print('forward verified',len(H)-1,'rows, terminal residue',B)


if __name__=='__main__':
    anchors()
    phases()
    check(E8)
    check(E16)
