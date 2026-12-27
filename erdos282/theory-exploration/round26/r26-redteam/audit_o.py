# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Dual certificate via edge relaxation on actual square jumps (normalization e=1).
Test both signs separately using small prime residue filters before integer squares."""
from math import isqrt
from itertools import product
if not __debug__:raise RuntimeError('assertions required')
def square(n):
    return n>=0 and n%315 in residues and isqrt(n)**2==n
residues={i*i%315 for i in range(315)}
squares=[(2*j+1)**2 for j in range(158+1) if (2*j+1)**2<=100000]
assert squares[-1]==315**2 and (315+2)**2>100000
edges=[]
for r,s in product(squares,repeat=2):
    for t in squares:
        if r==s==t:continue
        b=isqrt(s*t)
        if square(s*s-4*(r+s)*b) or square(s*s+4*(r+s)*b):
            edges.append(((r,s),(s,t)))
# Compute the maximum change count ending at each pair. A positive cycle
# would prevent stabilization. Recheck every difference constraint.
vertices=set()
for u,v in edges:vertices.update((u,v))
cost=lambda w:int(w[0]!=w[1])
potential={w:cost(w) for w in vertices}
for sweep in range(100):
    changed=False
    for u,v in reversed(edges):
        if potential[v]<potential[u]+cost(v):
            potential[v]=potential[u]+cost(v);changed=True
    if not changed:break
else:raise ArithmeticError("no bounded potential")
assert all(potential[v]>=potential[u]+cost(v) for u,v in edges)
assert (len(edges),len(vertices),max(potential.values()))==(2619,2376,12)
print('PASS graph dual:',len(edges),len(vertices),max(potential.values()),'sweeps',sweep+1)

# With middle head 0 mod q, enumerate the actual three-row system.
# Check the projection to the two discriminants even in exceptional reductions.
tests=invalid=0
for p in (7,11,13,17,19,23,29,31):
    squares_p={x*x%p for x in range(p)}
    for r,s,t in product((1,3,5,9,15),repeat=3):
        if (r+s)*s*t%p==0:continue
        feasible=False
        for b0 in range(p):
            b1=b0*(b0-s)*pow(-r-s,-1,p)%p
            b2=b1*b1*pow(-s,-1,p)%p
            feasible|=(b2+t)%p==0
        projected=any(v*v%p==s*t%p and (s*s-4*(r+s)*v)%p in squares_p for v in range(p))
        assert projected==feasible
        tests+=1;invalid+=not feasible
print('PASS direct row projections',tests,'infeasible',invalid)
