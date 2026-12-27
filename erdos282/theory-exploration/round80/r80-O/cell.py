# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Trim two-sided paths in a high 60-cell while 3 and 5 are retained."""
from math import gcd,isqrt
from verify import turn

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

WORDS=tuple((53,56,59,62,61,a,b,c,53)
            for a,b in ((62,59),(64,59),(64,67)) for c in (56,58))
HEADS=tuple(x for x in range(8,69) if gcd(x,15)==1)

def trim(E):
    n=0
    while True:
        dest=set().union(*E.values())
        G={v:w&E.keys() for v,w in E.items() if v in dest and w&E.keys()}
        if E==G:
            return E,n
        E=G
        n+=1

def core(T):
    E={(x,y):{(y,z) for z in HEADS if z<=y+3 and (y-z)%2 and turn(T+y,y-x,z-y,35)}
       for x in HEADS for y in HEADS if y<=x+3 and (x-y)%2}
    assert len(E)==308
    E,n=trim(E)
    # A directed edge of the graph represents two successive jumps.
    expect=set()
    for w in WORDS:
        W=w+(56,)
        expect.update(((x,y),(y,z)) for x,y,z in zip(W,W[1:],W[2:]))
    assert len(E)==15 and n<=26
    assert {(v,w) for v in E for w in E[v]}==expect
    return n

def kernel(n):
    for k in range(isqrt(abs(n)),1,-1):
        if n%(k*k)==0:
            return n//(k*k)
    return n

def characters(w):
    W=w+(56,)
    tests=set()
    for x,y,z in zip(W,W[1:],W[2:]):
        c=kernel((y-x)*(z-y))
        if c!=1:
            tests.add((y,c))
    assert len(tests)==len({y for y,c in tests})
    return sorted(tests)

if __name__=='__main__':
    ns=[core(T) for T in range(0,840,60)]
    print("308 edges to 15; rounds by T/60 mod 14:",ns)
    assert [len(characters(w)) for w in WORDS]==[3,5,5,6,5,5]
    for i,w in enumerate(WORDS):
        print(i,w,characters(w))
