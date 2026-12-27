# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Direct enumeration of the local trigger, reflected quotient and critical changes."""
from math import prod
if not __debug__:raise RuntimeError("assertions required")
p=521
sq={i*i%p for i in range(1,p)}
assert len(sq)==260 and {2,11,13}<=sq
def lap(f,x,q):
    for j,a in enumerate(f):x=x*(x+f[(j+1)%len(f)])*pow(a,-1,q)%q
    return x
f=[11,16,13,16,11,8,13,8]
cycle=[15,39,62]
assert [lap(f,b,p) for b in cycle]==[39,62,15]
for b in cycle:
    z=(-b-f[1])%p
    a=lap(f,z,p)
    assert a==lap(f,b,p)
    for k in range(1,11):
        y=z
        for j in range(pow(p,k,3)):y=lap(f,y,p)
        U=(y-z)*pow(a-z,-1,p)%p
        assert (U in sq)==(b==15)
        a=y
print('PASS 521 cycle, ten exponent tests on all three residues')

# Smoked on small auxiliary rows F(T)=T(T+a), evaluating modulo q^D.
# A critical hit need not have stabilized at its first return.
def order(x,q,cap=12):
    if not x:return cap
    v=0
    while v<cap and x%q==0:x//=q;v+=1
    return v
events=[]
for q in range(5,110,2):
    if any(q%i==0 for i in range(2,q)):continue
    M=q**12
    for a in range(1,100):
        t=(-a*pow(2,-1,M))%M
        y=t
        for n in range(1,q+1):
            y=y*(y+a)%M
            if (y-t)%q==0:break
        else:continue
        if n not in (3,5,7,9,11,13,17,19,23,25,27):continue
        alpha=order(y-t,q)
        if alpha>=12:continue
        for start in [t+q,t-q,t+q*q]:
            b=start%M
            orders=[]
            for j in range(8):
                c=b
                for _ in range(n):c=c*(c+a)%M
                assert order(c-t,q)>=min(alpha,2*order(b-t,q))
                orders.append(order(c+b-2*t,q))
                b=c
            assert all(r==alpha for r in orders[(alpha-1).bit_length()+1:])
            events.append((alpha,orders[0]!=alpha))
assert events and any(e[1] for e in events)
print('PASS critical tests, max order, unstable starts',len(events),max(e[0] for e in events),sum(e[1] for e in events))

# Every possible nonzero multiplier, including wild cases q=p.
trials=0
for q in range(3,140,2):
    if any(q%i==0 for i in range(2,q)):continue
    for p0 in [3,5,7,11,13]:
        for m in range(q):
            v=sum(pow(m,i,q) for i in range(p0))%q
            if v==0:
                assert q==p0 or q%p0==1
                trials+=1
print('PASS vanishing geometric sums',trials)
