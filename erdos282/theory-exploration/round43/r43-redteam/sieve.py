# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Two-row exclusions: exact CRT enumeration, truncation signs, finite entropy margins."""
from fractions import Fraction as F
from itertools import product
from math import prod,log,factorial
if not __debug__: raise RuntimeError()
ps=(3,5,7)
# R0=a/q and R1=a/q-1/n^2 for n=1, q=11. Enumerate original a, not independent flags.
q=11
N=prod(ps)**2
a0=a1=both=0
for a in range(N):
    missed=[not any((a-j*q)%p==0 and (a-j*q)%(p*p)!=0 for p in ps) for j in (0,1)]
    a0+=missed[0];a1+=missed[1];both+=all(missed)
d=prod(1-F(p-1,p*p) for p in ps)
e=prod(1-2*F(p-1,p*p) for p in ps)
assert a0==a1==d*N and both==e*N and e<d*d
for j in (1,2):
    co=[F(1)]
    for p in (3,5,7,11,13,17,19,23,29):
        f=F(j*(p-1),p*p)
        co=[x-y*f for x,y in zip(co+[0],[0]+co)]
    for i in range(len(co)):
        assert (-1)**i*(sum(co[:i+1])-sum(co))>=0
for L in (5,10,50,100):
    t=100*L
    assert (3*L)**t*8**(100*L)<factorial(t)
alpha=1/log(1.5)
for c,limit in ((.12,.480),(.30,.914)):
    x=c/alpha
    margin=-alpha*(x*log(x)+(1-x)*log(1-x))
    assert margin<limit
    print('entropy',c,margin)
print('N, miss0, miss1, joint',N,a0,a1,both)
