# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Actual finite words with G=1 on the split escape, using small primes and exact checks."""
from fractions import Fraction as F
from math import gcd,isqrt,prod
if not __debug__:raise RuntimeError()
def lift(p):
    assert p%4==1 and all(p%t for t in range(2,isqrt(p)+1))
    a=next(i for i in range(2,p) if (i*i+1)%p==0)
    r=a+p*((-(a*a+1)//p*pow(2*a,-1,p))%p)
    assert (r*r+1)%(p*p)==0
    return r
for roots in [(5,13),(5,13,37),(5,13,37,173),(5,13,37,173,1693)]:
    W=prod(roots);h=0;mod=1
    for p in roots:
        r=lift(p)*pow(W//p,-1,p*p)%(p*p)
        h+=mod*((r-h)*pow(mod,-1,p*p)%(p*p))
        mod*=p*p
    assert gcd(h,W)==1
    for j in (0,1,4):
        v=h+j*mod;N=v*W
        S=sum((F(1,z*z) for z in roots+(N,)),F())
        assert S.denominator==v*v and 0<S<F(1,2)
        for z in roots+(N,):
            assert S*z*z>=1 and S*(z-1)**2<1
            S-=F(1,z*z)
        assert not S
        print('length',len(roots)+1,'q',v*v,'N',N,'G',v*v*W*W//(N*N))
