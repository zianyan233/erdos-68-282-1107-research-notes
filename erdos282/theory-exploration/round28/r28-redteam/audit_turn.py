# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Forward propagation at all residues; skipped primes are exactly singular rows."""
from math import gcd
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
def test(q,jumps,bad,key):
    if not all(pow(x,(q-1)//2,q)==q-1 for x in bad):return
    a=-sum(jumps[:-1])%q;L=set(range(q))
    for v in jumps[:-1]:
        if not a:return
        b=(a+v)%q
        L={x*(x+b)*pow(a,-1,q)%q for x in L}
        a=b
    assert not a and (-jumps[-1])%q not in L
    C[key]+=1
for q in (31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139):
    for v in (1,3,7):
        for d in range(1,2*q,2):
            test(q,[-d,v],[-d*v],0)
            for r in range(1,9):
                D=[-j*(3*j+4) for j in range(1,r)]
                D+=[v*(r*(r+4)*v-4*d),r*v*(4*d-3*r*v)]
                test(q,[-d]+[v]*(r+1),D,r)
    for x,z in ((11,3),(109,21),(29,15)):
        v=x*x;w=z*z
        if v*w%q==0:continue
        roots=[Z for Z in range(q) if (Z*(Z-w)-(v+w)*w)%q==0]
        for d in range(1,2*q,2):
            test(q,[-d,v,w],[v*v+sgn*4*(d-v)*x*z for sgn in (-1,1)],10)
            if len(roots)==2:
                test(q,[-d,v,w,w],[w*w-4*(v+w)*w]+[(v+w)**2+4*(d-v-w)*Z for Z in roots],11)
assert all(C[k]>0 for k in [*range(9),10,11])
print('PASS forward at actual finite-field centers',sorted(C.items()))
