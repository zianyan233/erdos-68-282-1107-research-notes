# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Test final-run confinement without assuming monotone crossing words;
also test the two sign charts directly from the short CRT solution."""
from math import gcd
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError
c=Counter()
for d in range(4,125):
    l=d%3
    if not l:continue
    for k in range(1,d):
        y=d-l-3*(k-1)
        if y<=0:continue
        for x in range(1,d):
            if y-x==3 or y-x>3 or (x-y)%2==0:continue
            if k<10:
                assert d-y<=29 and abs(x-y)<=29
            else:
                assert all(0<y+3*r<d for r in range(10))
            c['last transition']+=1
        # all threes would keep the same offset class
        assert y%3!=l%3
for P in (101,103,307,401,601):
    for delta in range(3,P//2+1,2):
        Q=2*P+delta;M=P*Q
        if gcd(Q,3*P)!=1:continue
        W=next(u for u in range(pow(P,-1,Q)*(-1)%Q,3*Q,Q) if (P*u)%3==1)*P
        Z=min(W,3*M-1-W)
        e=int(Z%P==0);y=Z-M
        if not -P*delta<y or not 2*(y+1)<P*delta:continue
        v,r=divmod(y+e,Q)
        m,s=divmod(delta*v+1-2*e,P)
        assert not r and not s and v and m
        assert gcd(delta,m)==1 and gcd(v,m)==1
        c['chart',e,v>0]+=1
        for d in range(4 if v<0 else 5,70,3):
            T=M+d*y if v<0 else M-d*(y+1)
            assert T%3==d%3 and T*(T+d)%M==0
            for j in (1,d//2,d-1):
                a=d if v<0 else -d
                h=j-d*e if v<0 else j-d*(1-e)
                assert h and h+a*(2*e-1)
                assert T+j==Q*(P+a*v)+h
                assert delta*(T+j)==P*Q*Q+(-2*P*P+a*m*P+h+a*(2*e-1))*Q-2*h*P
                c['center']+=1
rows=[(0,1,1,2),(1,1,139,256),(3,1,13,8),(2,1,3,2),(2,1,9,8),
      (7,4,1,1),(5,2,11,8),(3,2,5,4),(5,3,1,1),(3,2,7,8),(4,3,3,4)]
assert min(F(u,v)/F(r,s) for r,s,u,v in rows if r)==F(13,24)
assert min(F(u,v)/(F(u,v)+F(r,s)) for r,s,u,v in rows)==F(13,37)
print(c)
