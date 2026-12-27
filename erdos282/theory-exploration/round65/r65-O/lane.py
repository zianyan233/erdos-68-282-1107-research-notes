# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Check the distance recurrence with integer lifts of the formal lane."""
from math import prod,gcd
if not __debug__:raise RuntimeError
def order(m,p):
    h=0
    while m%p==0:h+=1;m//=p
    return h
for s,p in [(1,3),(3,5),(3,7)]:
    heads=[1+s*(i+1) for i in range(12)]
    counts=[0,0,0]
    for k in range(1,5):
        b=2*k*prod(heads+[heads[-1]+s])*s-s
        for x in heads:
            j=x-s
            d,r=divmod(b+x+s,x)
            assert r==0 and d%2 and gcd(b*d,x+s)==1
            u=j*(b+s);v=x*(b*d+s)
            assert v==u+(u//j)**2
            a,h,c=order(u,p),order(j,p),order(v,p)
            if a>2*h:assert c==a
            elif a<2*h:assert c==2*a-2*h
            else:assert c>=a
            counts[1+(c>a)-(c<a)]+=1
            b*=d
    print(s,p,counts)
