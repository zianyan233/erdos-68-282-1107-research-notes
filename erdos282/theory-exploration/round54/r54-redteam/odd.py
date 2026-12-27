# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Check signed switch logic by reachability, and reverse the two inverse equations."""
from math import gcd
from collections import Counter
if not __debug__:raise RuntimeError()
c=Counter()
for d in range(4,50):
    if d%3==0:continue
    T=300+d
    entry=[(a,a+3) for a in (T-2,T-1) if gcd(a,3)==1]
    leave=[(a,a+3) for a in (T+d-2,T+d-1) if gcd(a,3)==1]
    assert len(entry)==len(leave)==1
    a=entry[0][1];b=leave[0][0]
    assert a%3!=b%3
    for x in range(a,b+1,3):
        for j in range(T+1,min(x+2,T+d)):
            if (j-x)%2 and gcd(x,j)==1:
                assert j-x==1 or -d<=j-x<0
                c['first switches']+=1
for t in range(80,700):
    if t%24 not in (20,23):continue
    A=t+2
    assert not any((i*i+1)%(A-3)==0 for i in range(A-3))
    c['no return']+=1
for p in (5,7,11,13,17,19,23,29,31,37,41,43):
    for a in (0,-1):
        b=a+1
        for z in range(p):
            # actual three denominator updates with modular inverses only at units
            prev=(z+a-3)*pow(a-6,-1,p)%p if (a-6)%p else None
            if prev is None:continue
            v=z*prev%p
            r=(v+a)*pow(a-3,-1,p)%p
            w=v*r%p
            if not a:
                good=(w+b)%p==0
                assert good==((3*r*r-1)%p==0)
                assert (z*z-3*z-18*r)%p==0
            else:
                s=(w+b)*pow(a,-1,p)%p
                good=(w*s+b+3)%p==0
                assert good==(((4*r*r-r)**2-3)%p==0)
                assert (z*z-4*z-28*r+7)%p==0
            c['pass' if good else 'reject']+=1
print(c)
