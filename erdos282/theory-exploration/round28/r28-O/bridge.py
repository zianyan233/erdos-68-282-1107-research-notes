# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Finite certificates in units of 1/256; no scaled-down graph used."""
from fractions import Fraction as F
from collections import Counter
from math import gcd,isqrt,prod
from itertools import combinations
if not __debug__:raise RuntimeError()
letters=range(1,1000,2)
def sq(n):return n>=0 and isqrt(n)**2==n
def triple(a,b,c):
    Q=4*(a*a+b*b)*b*c
    return sq(b**4+Q) or sq(b**4-Q)
def cost(L):
    # Only use lists up to 8, or 9 with dependency
    assert len(L)<=9
    count=0
    for k in range(len(L)+1):
        for C in combinations(L,k):
            if sq(prod(C)):
                if k%2:return 0
                count+=1
    assert (256*count)%(1<<len(L))==0
    return 256*count//(1<<len(L))
def shift(a,b,r):
    return cost([-i*(3*i+4) for i in range(1,r)] + [
        r*(r+4)*b*b+4*a*a,-r*(3*r*b*b+4*a*a)])
def post(a,b):
    return [shift(a,b,r) for r in range(1,9)]
def path(seq):
    jumps=[v*v for v in seq]; S=0;live={F(-jumps[-1])};bad=[]
    for v in jumps[-2::-1]:
        top=S; S+=v; nxt=set()
        for y in live:
            D=top*top-4*S*y
            a=D.numerator*D.denominator
            if not sq(a):bad.append(a);continue
            d=F(isqrt(a),D.denominator)
            nxt.update(((top-d)/2,(top+d)/2))
        live=nxt
        if not live:return cost(bad)
    return 0

# First shift alone costs >=64 unless 4a^2+5b^2 is square.
dips={}
for a in letters:
    for b in letters:
        if a!=b and gcd(a,b)==1 and sq(4*a*a+5*b*b):
            p=sum(post(a,b))
            if p<64:dips[a,b]=p
assert dips=={(11,3):62,(109,21):62,(29,15):63}
miss=[]
for a,b in dips:
    v=a*a;w=b*b
    root1=v-F(v*v,4*a*b)
    D=w*w+4*(v+w)*w
    assert sq(D) and w*w-4*(v+w)*w<0
    zs=[F(w+j*isqrt(D),2) for j in (-1,1)]
    roots=[v+w-F((v+w)**2,4*z) for z in zs]
    assert len(set(roots+[root1]))==3 and zs[0]<0<zs[1]
    for t in range(1,999//max(a,b)+1,2):
        for u in letters:
            if path([u,t*a,t*b,t*b])+dips[a,b]<64:miss.append((u,t*a,t*b))
assert miss==[(909,109,21)] and not triple(*miss[0])
assert not any(triple(u,909,109) for u in letters)
print('PASS dips',sorted(dips.items()),'exceptions',miss)
seed={(a,b):path([a]*5+[b]) for a in letters for b in letters if a!=b and triple(a,a,b)}
assert min(seed.values())>=8
reach=seed.copy();todo=list(seed)
while todo:
    a,b=todo.pop()
    for c in letters:
        if reach.get((b,c),999)>reach[a,b] and triple(a,b,c):
            reach[b,c]=reach[a,b];todo.append((b,c))
low=0;checks=0
for (a,b),d in reach.items():
    if a==b:continue
    shifts=post(a,b)
    if d+sum(shifts)>=128:continue
    low+=1
    for u in letters:
        if not triple(u,a,b):continue
        checks+=1
        k=2 if sq(4*a*a+5*b*b) else 3
        assert shifts[k-2]==0
        assert d+sum(shifts)+path([u,a]+[b]*k)>=128
assert len(seed)==919 and len(reach)==2123 and low==246
print('PASS seed/closure/shortfalls/incoming checks',len(seed),len(reach),low,checks,sorted(Counter(reach.values()).items()))
