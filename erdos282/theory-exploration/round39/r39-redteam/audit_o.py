# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Adversarial payment schedules: allow the full 3ps gain, use only abstract step constraints."""
from collections import Counter
from math import prod
from random import Random
if not __debug__:raise RuntimeError()
rng=Random(3902)
C=Counter()
primes=(101,103,107,191,197,211,503,521,997,1009,10007,10009,100003,100019)
X=min(primes)
def edges(D):
    return [(p,q) for p,h in D.items() if h for q,t in D.items() if t and p<q<=2*p**h]
def mass(D):
    return prod(p**v for p,v in D.items())
for _ in range(4000):
    D={p:rng.randrange(1,5) for p in sorted(rng.sample(primes,rng.randrange(2,12)))}
    W=D.copy();events=[]
    while (pairs:=edges(W)):
        active=sorted(set(sum(([p,q] for p,q in pairs),[])))
        pay=rng.sample(active,rng.randrange(1,len(active)+1))
        before=W.copy();g=1
        for p in pay:
            W[p]=rng.randrange(W[p])
            g*=p**(2*before[p]-W[p])
            if W[p]:C['partial']+=1
        xy=min(p*q for p,q in pairs if p in pay or q in pay)
        assert 6*xy<=12*g
        events.append((before,W.copy(),g,3*xy,pay))
    if not events:continue
    Y=1
    for before,after,g,allow,pay in reversed(events):
        # Minimum possible prior height under a<y+allow, g<a, g*Y<2a and G8.
        a=max(g+1,g*Y//2+1)
        Y=max(min(p for p,q in edges(before)),a+1-allow)
    C['schedules']+=1
    C['last simultaneous']+=int(len(events[-1][-1])>1)
    C['multievent']+=int(len(events)>1)
    before,after,g,allow,pay=events[-1]
    for e in pay:
        E=after.copy();E[e]=before[e]
        assert all(e in pair for pair in edges(E))
        M=mass(D)//mass(E)
        omega=sum(D[p]>E[p] for p in D)
        assert (X-14)*M*M<=Y*2**omega
        C['exception choices']+=1
    r=0
    for lo in (101,211,503,1009,10007,100003):
        r+=max(sum(lo<=p<=2*lo for p in D)-1,0)
    if r:
        assert (X-14)*X**(2*(r-1))<=Y*2**(r-1)
        C['groups']+=1
print(C)
