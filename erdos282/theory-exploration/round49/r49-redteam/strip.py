# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Direct odd steps. Check forcing after later entry and construct a case charged only by a predecessor."""
from math import gcd
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
def step(a,b):
    d=(b+a-1)//a
    d+=1-d%2
    t=d*a-b;g=gcd(t,b*d)
    return t//g,b*d//g,d
def check(S,p):
    if S[-1][1]%p:return
    h=[a for a,b in S]
    B=h[-1]
    t0=min(a for a,b in S if b%p==0)
    if B-t0<4:return
    l=17 if p==5 else 5
    for t in range(t0+4+(-t0-4)%p,B+1,p):
        if t%3!=1 or t%l!=2:continue
        def paid(x):return any(u<x<=v and v-u>3 for u,v in zip(h,h[1:]))
        assert paid(t) or paid(t-2)
        C['levels']+=1;C['predecessor only']+=not paid(t)
        C['after entry']+=S[0][1]%p!=0
for a in range(5300,5700):
    for r in range(3,200,8):
        b=(22+2*(a%7))*a-r
        if b%3==0 or gcd(a,b)!=1:continue
        s=[(a,b)]
        for _ in range(7):
            x,y,d=step(*s[-1])
            if x<3000 or x>=13500 or y%3==0:break
            assert all(y%p==0 for p in (5,7,11,13,17) if not s[-1][1]%p or not d%p)
            s.append((x,y))
        if len(s)>1:
            C['strips']+=1
            for p in (5,7,11,13,17):check(s,p)
# Search for a small bypass T-2 -> T+1 following an exceptional entry.
for t in range(112,2000,105):
    assert t%7==0 and t%15==7
    for a in range(t//2+1,t-6):
        if a<20:continue
        for d in range(7,2*t+9,2):
            b=a*d-(t-2)
            if b%2==0 or b%3==0 or b%7 or gcd(a,b)!=1:continue
            x,y,_=step(a,b)
            u,v,_=step(x,y)
            if x==t-2 and u==t+1 and v%3:
                print("bypass",t,a,b,x,y,u,v)
                check([(a,b),(x,y),(u,v)],7)
                break
        if C['predecessor only']:break
    if C['predecessor only']:break
assert C['after entry'] and C['levels'] and C['predecessor only']
print(C)
