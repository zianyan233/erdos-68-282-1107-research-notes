# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Find five common first-order returns for every joint target in small examples."""
from math import gcd,isqrt
from itertools import combinations_with_replacement
if not __debug__:raise RuntimeError
for D in (11,19,11*19,19*23):
    U=[x for x in range(1,D) if gcd(x,D)==1]
    pairs={a*a+b*b:(a,b) for a,b in combinations_with_replacement(U,2) if a*a+b*b<D*D}
    failures=[]
    for H in U:
        N=D*H-1
        z=next(((u,)+v+pairs[N-u*u-k] for u in U if u*u<N for k,v in pairs.items() if k<N-u*u and N-u*u-k in pairs),None)
        if not z:failures.append(H);continue
        assert sum(a*a for a in z)==N
        roots=[]
        for a in z:
            r=pow(a,-1,D*D)
            if roots:r+=D*D*(1+isqrt(roots[-1]**3)//(D**3))
            roots.append(D*r)
        assert all(y*y>x**3 for x,y in zip(roots,roots[1:]))
        assert (1+sum(pow(x//D,-2,D*D) for x in roots)-D*H)%(D*D)==0
    print('D',D,'targets',len(U),'fail',failures[:10],len(failures))
