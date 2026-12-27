# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Reverse through the whole isolated switch, then check the peak projections."""
from collections import defaultdict
from sift import series,allowed

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def reverse():
    M=512
    roots=defaultdict(list)
    for z in range(4*M):
        roots[z*z%(4*M)].append(z)
    def back(x,y,B):
        # b^2+y b=x b' mod M.  Equivalently (2b+y)^2=y^2+4x b' mod 4M.
        return {b for c in B for z in roots.get((y*y+4*x*c)%(4*M),())
                if (b:=((z-y)//2)%M)%2}
    kept=[]
    for C in range(6,M,8):
        w=list(range(C-3*57,C+1,3))+list(range(C-1,C+3*34,3))
        assert len(w)==93
        B=set(range(1,M,2))
        for x,y in reversed(list(zip(w,w[1:]))):
            B=back(x,y,B)
            if not B:break
        if B:kept.append(C)
    return kept

def positive():
    h=42
    S=allowed(h,series(1,(17,20,23,26),False),True)
    results=set()
    for M,z in S:
        for p in range(1,5):
            q=M*pow(p,-1,5)%5
            e=z*pow(q,-1,5)%5
            for B in range(5):
                A=B+3*(h*h+h+1);C=B+3;D=B+6;b=A*p-B
                if (3*B*q-b*p-C)%5 or (9*h*p-e*C-3*B)%5:continue
                if not any(((A-1)*L*L-A*L-b)%5==0 for L in range(5)):continue
                bC=3*b*p*q%5
                for d in range(5):
                    if (C*d-bC-D)%5==0:
                        results.add((p,q,B,D%5,bC*d%5))
    return results

if __name__=='__main__':
    R=allowed(-19,series(-1,(7,10,13,16,19),False),False)
    assert R and {(M+7*z+4)%8 for M,z in R}=={6}
    assert not reverse()
    print("h=-19: all",len(R),"joint residues force center 6 mod 8; reverse survivors 0")
    assert positive()=={(4,3,4,0,3)}
    assert [j for j in range(-36,4) if j%5==2 and j%8==3]==[-13]
    print("h=42 peak: (P,Q,B,D,b_D)=(4,3,4,0,3) mod 5; unit-cancellation jump <= -13")
