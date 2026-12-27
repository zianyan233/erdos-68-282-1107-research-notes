# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Reconstruct the finite height terms from rational traces, not by local bounds."""
from fractions import Fraction as F
from math import gcd,lcm,isqrt
from itertools import product
if not __debug__:raise RuntimeError('assertions required')
def root(r):
    a,b=r.numerator,r.denominator
    return isqrt((b-1)//a)+1
samples=0
for D in range(13,401):
    for v in range(1,1+D*D//64):
        R=F(v,D*D)
        n=root(R)
        S=R-F(1,n*n)
        if not S:continue
        m=root(S)
        T=S-F(1,m*m)
        if not T:continue
        M=lcm(D,n)
        U=S*M**2
        Z=T*lcm(M,m)**2
        assert U.denominator==Z.denominator==1
        # u+1/u-2 from real coordinates; square via the trace recurrence.
        a=4/(n*n*R-1)
        A=a*(4+a)
        B=4/(m*m*S-1)
        g=gcd(D,n)
        j=gcd(D*n//g**2,M//gcd(M,m))
        assert A.denominator*B.denominator<=U**2*Z
        assert gcd(A.numerator,B.numerator)*U**2*Z>=j**2
        assert j**4*8**4*v**2>=n

        samples+=1
assert samples>250000
print("PASS: raw rational remainders, common finite orders and pole cost:",samples)
# Test both basis inverses on every pivot for small dimensions.
for d in range(2,8):
    for v in product((-1,0,1),repeat=d):
        for omit in range(d+1):
            w=(0,)+v
            dif=[x-w[omit] for i,x in enumerate(w) if i!=omit]
            dif.insert(omit,0)
            assert tuple(t-dif[0] for t in dif)==w
            w=v+(-sum(v),)
            a=list(w);a.pop(omit);a.insert(omit,-sum(a))
            assert tuple(a)==w
print("PASS: every omitted index, inverse bases on ternary vectors d=2..7")
# Two hostile words: no equal triple does NOT bound pair returns.
assert len(set(zip([1,2]*50,[2,1]*50)))==2
# Without the triple input, even a constant word escapes a change count.
assert sum(a!=b for a,b in zip([1]*100,[1]*100))==0
print("PASS: controls separate the two ingredients of the window theorem")
