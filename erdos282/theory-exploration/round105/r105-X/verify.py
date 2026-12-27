# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


"""Check principal parts on Markov cubic; independently test the specific
formal obstruction by polynomial-square identities and degree comparisons."""
from formal import *


def jetmul(p,q):
    a,b=p;c,d=q
    return a*c,a*d+b*c


def jetsub(p,q):
    a,b=p;c,d=q
    return a-c,b-d


def invsquare(p):
    a,b=p
    return a**-2,-2*b*a**-3


for t in (1,2,4,8):
    # Gaussian dyadic entries; all floating point operations below are exact.
    X={0:(0,1),1:(t,0),-1:(1j*t,t/2)}
    for s in (+1,-1):
        X[2*s]=jetsub(jetmul(X[0],X[s]),X[-s])
        X[3*s]=jetsub(jetmul(X[s],X[2*s]),X[0])
    def residues(pattern):
        for j in pattern:
            p=(1,0)
            for b in pattern:
                if b!=j:p=jetmul(p,X[b-j])
            yield invsquare(p)
    a,b=list(residues([0,1]))
    c,d=list(residues([0,2]))
    assert (a[0]+b[0],a[1]+b[1])==(0,-1j/t**2)
    assert (c[0]+d[0],c[1]+d[1])==(0,3j/t**2)
    for S,sgn,coeff in [([0,1,3],-1,2),([0,2,3],1,-1)]:
        first,middle,last=list(residues(S))
        assert first[0]==last[0]==sgn/t**6 and middle[0]==1/t**4
        assert first[1]+last[1]==-2j*(coeff/t**6-2*sgn/t**8)
    first,last=list(residues([0,3]))
    assert first[1]+last[1]==-2j*(1/t**4+2/t**6)
    assert all(a==-1/t**4 for a,b in residues([0,1,2]))
    first,_,_,last=list(residues([0,1,2,3]))
    assert first[0]==last[0]==1/t**8

a,b=seed(6,2,-3)
for d,c in [(6,1),(9,0),(14,F(4159308889,4294967296))]:
    flag,(q,a1,b1,c1)=substep(a,b)
    assert flag=="ok" and len(q)==d+1 and c==c1 and q[-1].denominator==1
    assert a1==sub(mul(a,mul(q,q)),b)
    assert b1==mul(b,mul(q,q))
    a,b=a1,b1
assert F(b[0],a[0])==F(1024,4159308889)
assert 64492**2<4159308889<64493**2
print("Markov principal parts and formal trial: OK")

