# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Local reachability with arbitrary drops; separate prime-pair test without CRT inversion."""
from math import gcd,isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
def reachable(t,gap):
    top=t+gap
    stack=[(j,) for j in range(t-3,t) if j%3]
    seen=set()
    while stack:
        path=stack.pop()
        i=path[-1]
        if i>=top:return path
        if i in seen:continue
        seen.add(i)
        for j in range(t+1,i+4):
            if j%3 and j!=top and (j-i)%2 and gcd(i,j)==1:stack.append(path+(j,))
for t in range(100,700):
    if t%3==1:assert not reachable(t,4)
    if t%3==2:assert reachable(t,5)==(t-1,t+2,t+3,t+6)
    if t%3==2 and all(any(x*x%a==3 for x in range(a)) for a in (t+2,t+3)):
        assert t%24 in (20,23)
def prime(p):return all(p%i for i in range(2,isqrt(p)+1))
c=Counter()
for p in range(103,3000,2):
    if not prime(p):continue
    for d in range(1,p//5,2):
        q=2*p+d
        if not prime(q):continue
        M=p*q;H=p*p
        # scan all possible y+e = vq passing original barriers, no use of X.
        for e in (0,1):
            for v in range(-p*d//q-1,p*d//(2*q)+2):
                z=M+v*q-e
                if z%3!=1 or (z+1-e)%p or min(z,3*M-2-2*z)<=2*H:continue
                c['G8']+=1
                if 4*z-3*M<2*H:continue
                c['gap4 pass']+=1
                assert p*d>2*q and p*d*d>=2*(p-1)*q
                T=6*M-5*z-5
                if T+4<=2*H and T%24 not in (20,23):continue
                c['gap5 pass']+=1
                if p*d*d<4*(p-1)*q:
                    assert d%8==(3 if e else 7) and (p+2*e-1)%d==0
                    c['narrow',e]+=1
for v in range(2,100,2):
    for d in range(1,100,2):
        for e in (0,1):
            p=d*v+1-2*e;q=2*p+d;T=q*(p-5*v)-5*(1-e)
            assert (T%8==(7 if e else 4))==(d%8==(3 if e else 7))
print(c)
assert c['G8']>c['gap4 pass']>c['gap5 pass']>0
