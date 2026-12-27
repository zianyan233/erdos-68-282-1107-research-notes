# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from math import isqrt,gcd
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError
hcount=blocked=0
for p in range(11,410):
    if any(p%i==0 for i in range(2,isqrt(p)+1)):continue
    sq={i*i%p for i in range(p)}
    T=[]
    for x in range(p):
        y=(3*x*x-2*x+1)*pow(2,-1,p)%p
        z=(2*y*y-y)%p
        if z*z%p==1:T.append(x)
    assert len(T)==2+2*(-5%p in sq)+4*(-7%p in sq and -1%p in sq)
    via_t={t for t in range(1,p) if (-4-3*t*t)%p in sq-{0}
           and all((9+12*u*(u*u+3))%p not in sq for u in (t,-t))}
    via_h=set()
    by_s={}
    for t in range(1,p):by_s.setdefault(-pow(t,-2,p)%p,[]).append(t)
    for h in range(p):
        s=(h*h+h+1)%p
        if s not in by_s or (2*h+1)%p==0:continue
        A=3*s
        if all((A*A+4*(A-1)*A*t)%p not in sq for t in by_s[s]):
            assert not any(((A-1)*l*l-A*l-A*t)%p==0 for t in by_s[s] for l in range(p))
            via_h.add(h)
        hcount+=1
    assert len(via_t)==len(via_h)
    blocked+=len(via_h)
assert not any((l*l-l-1)%3==0 for l in range(3))
# reduced classes, evaluate signs by reciprocity
hist=Counter()
for a in range(140):
    if gcd(a,140)>1:continue
    hist[2+2*((a%5 in (1,4))==(a%4==1))+4*(a%7 in (1,2,4) and a%4==1)]+=1
wt=sum(F(n,2**k) for k,n in hist.items())/sum(hist.values())
assert wt==F(245,2048)
print('h examined, extra exclusions, T3 class sizes, cost',hcount,blocked,sorted(hist.items()),wt)
