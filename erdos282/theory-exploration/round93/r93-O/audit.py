# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Finite symbolic red team for two separated centers and the edge billing."""
from itertools import combinations,product
from math import prod


def signs(k):
    # Only signs across the partition matter.  P primes are first, Q odd primes last.
    seen=0;both=0
    for j in range(1,k+1):
        P=range(j);Q=range(j,k)
        for C in product((1,3,5,7),repeat=k):
            e=[-1 if x%4==3 else 1 for x in C]
            d=[-1 if x in (3,5) else 1 for x in C]
            u_masks=[t for t in range(1<<j)
                     if prod(C[p] for p in P if (t>>p)&1)%8==7]
            for L in product((1,-1),repeat=j*(k-j)):
                seen+=1
                if not u_masks:continue
                # L[p,q] = Legendre(p/q); odd center needs Legendre(q/p).
                def chi(p,q):
                    return L[p*(k-j)+q-j]
                def rev(p,q):
                    return -chi(p,q) if e[p]==e[q]==-1 else chi(p,q)
                y_ok=any(all(prod(chi(p,q) for p in P if (t>>p)&1)==e[q]
                             for q in Q) for t in u_masks)
                if not y_ok:continue
                x_ok=any(all(prod(rev(p,q) for q in Q if (t>>(q-j))&1)*d[p]**v==e[p]
                             for p in P) for t in range(1<<(k-j)) for v in (0,1))
                both+=x_ok
    assert both==0
    print('K, separated-center profiles, both signs',k,seen,both)


def charge(n):
    # Enumerate all possible saturated-edge components for each fee mask.
    count=0
    for f in range(1<<n):
        active=f|(f<<1)
        for B in range(1<<(n-2)):
            s=B<<1
            feasible=True
            i=1
            while i<n-1:
                if not (s>>i)&1:
                    i+=1;continue
                j=i
                while (s>>j)&1:j+=1
                if not any(all((active>>v)&1 for v in range(i+a,j+1,2))
                           for a in (0,1)):
                    feasible=False;break
                i=j+1
            if feasible:
                count+=1
                assert s.bit_count()<=2*f.bit_count()
    print('n, admissible component/fee masks',n,count)


if __name__=='__main__':
    for k in (2,3,4,5):signs(k)
    charge(10)

