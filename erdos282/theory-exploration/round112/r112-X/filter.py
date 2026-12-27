# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from packet import *

def square(q):
    q=Q(q)
    return q>0 and isqrt(q.numerator)**2==q.numerator and isqrt(q.denominator)**2==q.denominator


def classes(z):
    # T + 2 has square class U, T - 2 has square class V; UV nonsquare.
    rows={}
    for t,a in z:
        bits=(1 if 2 in t[1] else 0)+(2 if 1 in t[1] else 0)
        if bits in rows and not square(Q(a,rows[bits])):return None
        rows[bits]=a
    for j in rows:
        if (j^3) in rows and square(Q(rows[j],rows[j^3])):return None
    if len(rows)==4 and not square(rows[0]*rows[1]*rows[2]*rows[3]):return None
    return tuple(sorted(rows.items()))


def natural(z):
    from functools import reduce
    g=reduce(gcd,(t[0] for t,a in z))
    H=reduce(gcd,(j for j,x in frequencies(z)),g)
    return tuple((t[0]//H,a) for t,a in sorted(z)),tuple((j//H,x) for j,x in frequencies(z))

if __name__=='__main__':
    import sys
    seen=set()
    for m in map(int,sys.argv[1:]):
        n=k=0
        for p in packets(m):
            n+=1
            c=classes(p)
            if c is None:continue
            k+=1
            w=natural(p)
            if w in seen:continue
            seen.add(w)
            print('accepted',w,c)
        print('M',m,'pending',n,'accepted',k,'distinct',len(seen),flush=True)

