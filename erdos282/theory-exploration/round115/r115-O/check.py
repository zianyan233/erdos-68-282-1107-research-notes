# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Native modular row check: falsifies only the chosen polynomial designs."""
from math import gcd
if not __debug__:raise RuntimeError

def witness(k):
    def x(j):return 4*k*j*j+j-k
    for j in range(1,101):
        assert x(j-1)*x(j+1)==x(j)**2-8*k*x(j)-1
        assert gcd(x(j),x(j+1))==1 and (x(j)+x(j+1))%2==1
        if not x(j)%2:assert (x(j-1)*x(j+1)+1)%gcd(8,2*x(j))==0
    for p in range(3,151,2):
        if any(p%q==0 for q in range(2,p)):continue
        for j in range(p):
            c,a,m,d=[x(j+t)%p for t in [-2,-1,0,1]]
            if m or not c:continue
            if all(((u*(u+a)*pow(c,-1,p))**2+a*d)%p for u in range(p)):
                return p,j,c,a,d
    raise AssertionError(k)

out=[witness(k) for k in range(1,21)]
assert out[0]==(17,2,16,4,4)
print('obstruction primes:',[w[0] for w in out])
