# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Pure CRT consequences, not a search over trajectories."""
from math import isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
stats=Counter();examples={}
def pair(p,q,h):
    H=p**(h+1);M=p*q;d=q-2*p**h
    x=p*((-pow(p,-1,q))%q)
    x+=M*((1-x)*M%3)
    assert x%3==1 and not x%p and not (x+1)%q
    z=min(x,3*M-1-x)
    if min(z,3*M-2-2*z)<=2*H:return
    y=z-M
    assert -p*d<y and 2*y<p*d and d*10<q
    v=(y+int(x==z))//q
    assert v and v*q==y+int(x==z)
    assert (d*v+(1 if z!=x else -1))%p==0
    S=M+4*y;T=M-5*(y+1)
    assert S%3==1 and T%3==2 and S>=100*p and T>=100*p
    assert not S*(S+4)%M and not T*(T+5)%M
    stats['G8',h]+=1
    if S<=2*H:
        stats['gap4',h]+=1
        examples.setdefault(('4',h),(p,q,d,y,S,2*H))
        if p*d*d<2*(p-1)*q:examples.setdefault(('power',h),(p,q,d,y))
        return
    assert 4*y>-p*d and p*d>2*q and p*d*d>=2*(p-1)*q
    if T+4<=2*H:
        if T%24 not in (20,23):
            stats['gap5mod',h]+=1
            examples.setdefault(('5',h),(p,q,d,y,T,2*H))
        else:stats['survive5',h]+=1
    else:stats['beyond',h]+=1
for h,end in [(1,4200),(2,245)]:
    lo=2*end**h+2*end**h//10+10
    sieve=bytearray([1])*lo
    for i in range(2,isqrt(lo-1)+1):
        if sieve[i]:sieve[i*i::i]=bytes((lo-1-i*i)//i+1)
    for p in range(101,end,2):
        if not sieve[p]:continue
        for d in range(1,2*p**h//10,2):
            q=2*p**h+d
            if sieve[q]:pair(p,q,h)
print(stats,examples)
