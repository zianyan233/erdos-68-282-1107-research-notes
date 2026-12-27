# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Use direct division of successive roots, not the LCM recurrence for the bound.
Include unequal x,y orders, and false-claim controls with f=2h."""
from fractions import Fraction as F
from math import prod,lcm,isqrt
if not __debug__:raise RuntimeError
def val(a,p):
    e=0
    while a%p==0:a//=p;e+=1
    return e
def check(word):
    R=sum(F(1,r*r) for r in word)
    q=R.denominator;t=len(word)-1
    for r in word:
        if not F(1,r*r)<=R<F(1,(r-1)**2):return None
        R-=F(1,r*r)
    L=lcm(*word);left=4*L*L;J=H=1;paid=0
    for p in (3,7,11,19):
        v=[val(n,p) for n in word]
        h=max(v)
        if h==0:continue
        f=val(q,p)
        if f==2*h:paid+=1;continue
        hit=0
        for j,e in enumerate(v):
            if e!=h:continue
            hit+=1
            if j<t:left*=p**((f if hit==1 else 2*h)<<(t-1-j))
        assert hit>=3
        J*=p**h
        if v[-2]!=v[-1]:H*=p**h
    assert left<=(4*q)**(2**t)
    assert 2*word[-1]*J*H<=(4*q)**(2**(t-1))
    return [1,int(J>1),int(H>1),int(paid>0)]
count=[0]*4
for a in range(5,11):
    for b in range(12,25):
        for c in (45,48,49,50,51,52,55,60,63,66,72,76):
            for d in (350,369,375,378,405,420,441,500,501,504,525,561,700):
                out=check([a,b,c,d])
                if out:count=[x+y for x,y in zip(out,count)]
assert all(count)
print('four roots: checked, J, J1, paid-prime control',count)
