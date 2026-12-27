# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Finite checks on the nonzero integer in §5 and its continuous-scale bound."""
from math import gcd,isqrt

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def check(A,B,E,D,F):
    d,s,r=A-B,2*B-3*E,D-E
    assert d>0 and s>0 and r%2 and (E%2 or F%2)
    assert (B**3*(A-F)**2+3*r*F**4)%E==0
    K=s**3*(2*d+s-2*F)**2+96*r*F**4
    assert K and K%E==0
    if 6*abs(F)<=d:
        w=max(2*d+s,3*abs(r))  # twice W
        assert abs(K)<=w**5


def three_steps():
    # Actual finite greedy triples with choices p,3q,L and cancellations 1,3,1.
    # Primality of q is not needed in the congruence; require q a 3-unit.
    n=0; seen=set()
    for p in (101,103,107,109,113,127,131,137,139,149):
        assert all(p%i for i in range(2,isqrt(p)+1))
        for A in range(6,90):
            for B in range(A-1,1,-2):
                b=A*p-B
                if b%3 or gcd(A,B)>1:continue
                q=b*p//(3*B)+1
                if q%2==0:q+=1
                E=(3*B*q-b*p)//3
                if q%3==0 or not (2<=E and 3*E<2*B) or gcd(E,b*p*q)>1:continue
                assert 3*B*q==b*p+3*E and gcd(B,b*p)==1
                L=b*p*q//E+1
                if L%2==0:L+=1
                D=E*L-b*p*q
                if not (2<=D<=E+3) or gcd(D,b*p*q*L)>1:continue
                j=next(j for j in range((-pow(q,-1,p))%p,3*p,p) if (q*j)%3==1)
                e=j-(1 if 2*j*q<3*p*q-1 else 2)*p
                assert (e*E+B)%p==0
                F=(e*E+B)//p
                check(A,B,E,D,F)
                seen.add(gcd(E,4)); n+=1
    assert seen=={1,2,4}
    return n


def envelope():
    n=0
    for d in range(7,100,2):
        for F in range(-(d//6),d//6+1):
            if F==0:continue
            for s in range(1,100):
                w=2*d+s
                # Max over real |r|<=w/3, avoiding division.
                assert s**3*(2*d+s-2*F)**2+32*w*F**4<=w**5
                n+=1
    return n


if __name__=='__main__':
    print("uncancelled / 3 / uncancelled triples:",three_steps())
    print("orientation-budget tests:",envelope())
