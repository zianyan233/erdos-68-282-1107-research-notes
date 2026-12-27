# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


"""Direct construction attempts for the state R=(t*t+1)/q**2."""
from math import gcd,isqrt
from collections import Counter
from fractions import Fraction as F

def transition(t,q):
    y=isqrt(q*q//(t*t+1))
    if y*y*(t*t+1)==q*q:return
    n=y+1
    l=q-n*t
    if l<=0 or l!=gcd(n,q):return
    d=n//l
    z=d*d-2*t*d-2
    if z<=0:return
    s=isqrt(z)
    if s*s!=z:return
    assert F(t*t+1,q*q)-F(1,n*n)==F(z+1,(q*d)**2)
    return s,q*d

counts=Counter()
for t in range(3,1000,2):
    for a in range(1,(t-1)//2,2):
        b,r=divmod(t*t+2,a)
        if r:continue
        d=t+(a+b)//2
        s=d-t-a
        if s<=t:continue
        for l in range(1,4*a+5):
            h=t*d+1
            q=l*h
            if (d*l-1)**2*(t*t+1)>=q*q:continue
            assert transition(t,q)==(s,q*d)
            counts["first"]+=1
            z=transition(s,q*d)
            if z:
                counts["second"]+=1
                counts["second grows"]+=int(z[0]>s)
                counts["second returns"]+=int(z[0]==t)
                counts["second below start"]+=int(z[0]<t)
print(dict(counts))
assert counts["second"]==325 and counts["second grows"]==0
