# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Equality branch for successive four-head CRT tests; positive odd square factors."""
from math import isqrt
if not __debug__:raise RuntimeError()
def ok(a,b,c):
    return any(x>=0 and isqrt(x)**2==x for x in
               (b**6+sgn*4*b**3*c*(a*a+b*b) for sgn in (1,-1)))
def scan(N):
    V=range(1,N+1,2)
    G={(a,b):{(b,c) for c in V if ok(a,b,c)} for a in V for b in V}
    count=sum(map(len,G.values()))
    H={x:ys.copy() for x,ys in G.items()}
    while True:
        targets=set().union(*H.values())
        S=set(H)&targets
        J={v:H[v]&S for v in S if H[v]&S}
        if J==H:break
        H=J
    off=sorted(v for v in H if v[0]!=v[1])
    print('N',N,'valid triples',count,'trimmed vertices',len(H),'off diagonal',len(off),off[:10])
    return H
if __name__=='__main__':
    for n in (9,25,49,99,159):scan(n)
