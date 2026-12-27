# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Alternative integer inverse tree + exhaustive uncompressed reachability.
Use only crude 2^-k even if characters repeat for shifted tests."""
from math import gcd,isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
def sq(v):return v>=0 and isqrt(v)**2==v
def sign(vs):
    # square products accumulated with subset parity, including the empty set
    p=[1]; q=[]
    for v in vs:
        p,q=p+[x*v for x in q],q+[x*v for x in p]
    return 0 if any(map(sq,q)) else sum(map(sq,p))
def cost(a,b):
    # first inverse is +- b/a. Store a times each subsequent value.
    stack=[(2,b),(2,-b)];bad=[];seen=set()
    while stack:
        j,w=stack.pop()
        if (j,w) in seen:continue
        seen.add((j,w))
        assert j<=5
        t=a*(j-1);D=t*t-4*j*a*w
        if sq(D):
            r=isqrt(D)
            assert (t+r)%2==0
            stack.extend([(j+1,(t-r)//2),(j+1,(t+r)//2)])
        else:bad.append(D)
    assert len(bad)<=5 and sign(bad)
    return (64>>len(bad))*sign(bad)
A=range(1,1000,2)
exits={}
for a in A:
    for b in A:
        if a==b:continue
        if sq(a*(a+8*b)) or sq(a*(a-8*b)):
            exits[a,b]=cost(a,b)
reduced=Counter(v for (a,b),v in exits.items() if gcd(a,b)==1)
assert reduced=={2:1,4:10,8:283,16:2}
assert all(v==exits[a//gcd(a,b),b//gcd(a,b)] for (a,b),v in exits.items())
W={p for p in exits if exits[p]<8}
C=W.copy()
swept=set()
while C-swept:
    newer=set()
    for a,b in C-swept:
        swept.add((a,b))
        k=4*(a*a+b*b)*b
        # integer square r^2 in b^4 +/- k[1,999]
        t=gcd(a,b)
        for r in range(isqrt(max(0,b**4-999*k))//t*t,isqrt(b**4+999*k)+1,t):
            c,rem=divmod(abs(r*r-b**4),k)
            if not rem and c in A:newer.add((b,c))
    if newer<=C:break
    C.update(newer)
assert (len(W),len(C))==(46,65)
assert not any(sq(4*a*a+5*b*b) and a!=b for a,b in C)
print('PASS uncompressed exits/weak/closure',len(exits),len(W),len(C))
def cert(a,b,r):
    ds=[i*i-4*(i+1)*i for i in range(1,r)]
    ds.extend(r*r*b*b-4*(r*b*b+a*a)*v for v in (-1,r))
    return (32>>r) if sign(ds) else 0
ex=[];ordinary_fail=0
for a in A:
    for b in A:
        if a==b or gcd(a,b)!=1:continue
        if not cert(a,b,1):
            assert sq(4*a*a+5*b*b)
            ex.append(sum(cert(a,b,r) for r in range(2,6)))
        elif not cert(a,b,2):
            ordinary_fail+=1
            assert cert(a,b,3)
assert len(ex)==279 and min(ex)>=15
print('PASS shifted lower bounds x64',min(ex),'ordinary third-center conflicts',ordinary_fail)
