# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact normalized sign weights with an augmented parity coordinate."""
from math import isqrt
from collections import Counter
from fractions import Fraction
if not __debug__:raise RuntimeError()
def parity(x):
    assert x
    key=set()
    if x<0:key.add(-1);x=-x
    j=2
    while j*j<=x:
        while x%j==0:
            x//=j;key^={j}
        j+=1
    if x>1:key.add(x)
    return key
def weight(L):
    basis={}
    for x in L:
        row=parity(x);rhs=1
        while row:
            i=max(row)
            if i not in basis:
                basis[i]=row.copy(),rhs;break
            b,y=basis[i]
            row^=b;rhs^=y
        else:
            if rhs:return 0
    return 512>>len(basis)
def shifts(v,d):
    for r in range(1,10):
        A=v*(r*(r+4)*v-4*d);B=r*v*(4*d-3*r*v)
        L=[-i*(3*i+4) for i in range(1,r)]+[A,B]
        yield 0 if 0 in L or d==r*v else weight(L)
floors=[128,64,32,16,8,4,2,2,1]
assert sum(floors)==257
hist=Counter()
for v in [1,3]:
    for d in [v-4,*range(1,10002,2)]:
        W=list(shifts(v,d))
        t=Fraction(d,v)
        assert weight([-v*d])==256
        if t==1:assert W[1]
        elif t==3:assert W[4]
        elif not W[0]:
            assert t.denominator==1 and t>3
            if not W[1]:
                assert W[3] and (t-3)%21==0
                assert isqrt((int(t)-3)//21)**2*21==t-3
        if d>1000:assert all(not a or a>=b for a,b in zip(W,floors))
        assert sum(W)>=1
        hist[v,next(r+1 for r,w in enumerate(W) if w)]+=1
print('first success',sorted(hist.items()),'cases',sum(hist.values()))
print('all success guaranteed weight',256+sum(floors),'units of 1/512')
