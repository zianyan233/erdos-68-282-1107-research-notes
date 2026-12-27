# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact integer test for the comparisons and genuine central full payments."""
from math import isqrt,gcd
from collections import Counter
if not __debug__:raise RuntimeError("asserts required")
def check(N,h):
    assert h*h<2*N-1 and N*N%h==0
    m=N*N//h-h//2
    b1=(N*N//h)**2-N*N
    assert (m-1)**2<b1<m*m
    g=isqrt(isqrt(m*m-b1))
    if g**4!=m*m-b1 or m%g:return 'other'
    t=m//g
    b2=t**4-m*m
    y=t*t-g*g//2
    assert (y-1)**2<b2<y*y
    E=y*y-b2
    if g>1 and g%2:
        assert isqrt(E)**2<E
        if h%2:
            assert (8*t+g-1)**2<64*E<(8*t+g+1)**2
        else:assert t*t<E<(t+1)**2
        return 'odd full' if gcd(t,g)==1 else 'odd partial'
    if g%2==0 and gcd(t,g)==1:
        assert E//gcd(E,y**4)==g**4//4
        return 'even full'
    if g==1 and m>=1024:
        z=m**3-(m-1)//2
        D=z*z-(m**6-m**4)
        assert D//gcd(D,z**4)>1
        return 'one'
    return 'other'
cnt=Counter()
for h in range(1,101):
    for N in range((h*h+1)//2+1,(h*h+1)//2+5001):
        if N*N%h==0:cnt[check(N,h)]+=1
for g in range(2,200):
    for s in range(1,10):
        h=2*g*g
        N=h*(h+s)
        cnt[check(N,h)]+=1
assert min(cnt[x] for x in ('even full','odd full','odd partial','one'))>0
print('PASS: local square gap cases',sorted(cnt.items()))
# Check the exact correction for nonunit exits, without assuming coprime t,H.
c=0
for H in range(2,500,2):
    for m in range(H*H,H*H+3*H):
        if m*m%H:continue
        q=H//gcd(m,H)
        q1=q*q//gcd(q,2)
        y=m*m//H-H//2
        E=H*H//4
        a=E//gcd(E,y**4)
        assert a==(q1*q1//gcd(H//2,q1*q1))**2
        assert (gcd(q,2)**2*(H//2)*isqrt(a))%(q**4)==0
        c+=1
print('PASS: exact one-halving exit accounting',c)
