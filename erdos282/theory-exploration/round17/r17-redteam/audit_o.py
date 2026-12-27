# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent two-lag graph by reverse addresses and unit cosets; test integer layers."""
from pathlib import Path
import runpy
from math import isqrt,prod,gcd
if not __debug__:raise RuntimeError('assertions required')
base=Path(__file__).resolve().parents[2]
prior=runpy.run_path(str(base/'round16/r16-redteam/audit_o.py'))
def graph():
    B=prior['six']()
    assert len(set(B))==64
    # 14 generates principal units; index classes modulo the 12 roots.
    tags={}
    for r in range(2197):
        if pow(r,12,2197)==1:
            a=r
            for j in range(169):
                tags[a]=j
                a=a*14%2197
    assert len(tags)==2028
    def lab(a):
        d=6
        while a%13==0 and d:a//=13;d-=1
        return (0,1) if d<2 else (tags[a%2197],13**min(2,d-1))
    def agree(a,b):return (a[0]-b[0])%min(a[1],b[1])==0
    arcs=set();single=set()
    for word in range(256):
        x=B[word//4];t=B[word%64]
        ref=lab(x+t+11)
        allow={v for v in range(64) if agree(ref,lab(x+B[v]+11))}
        for v in allow:
            single.add(((word//4,v//4),(word%64,v%16)))
            for w in allow:
                if v%4==w//16:
                    bits=16*v+w%16
                    arcs.add(((word//4,bits//4),(word%64,bits%256)))
    def middle(E):
        f=b={s for pair in E for s in pair}
        for _ in range(3):
            f={t for s,t in E if s in f}
            b={s for s,t in E if t in b}
        return {(s,t) for s,t in E if s in f and t in b}
    C=middle(arcs)
    assert len(arcs)==12587 and len(C)==16
    assert all(x//4==t%16 and x%16==t//4 for (x,y),(t,z) in C)
    assert any(x//4!=t%16 for (x,y),(t,z) in middle(single))
    print("PASS: reverse disks, coset tags, length-7 centers:",len(C),"; one-lag relaxation fails")
def layers():
    found=None;checks=0
    for q in [3,5,7,17,19,23,29,31]:
        for x in range(1,2*q):
            z=-x-11
            M=q**4;y=z%M
            first={};values={}
            for n in range(1,121):
                y=prior['lap'](y,M)
                hit=[e for e in range(1,5) if (y-z)%q**e==0]
                for e in hit:first.setdefault(e,n)
                v=len(hit)
                assert v==sum(n%d==0 for d in first.values())
                values[n]=v-sum(h for i,h in values.items() if n%i==0)
                assert values[n]==sum(n==d for d in first.values())>=0
                if n>1 and values[n] and first[1]<n:found=(q,x,first[1],n)
                checks+=1
            times=sorted(set(first.values()))
            assert all(v%u==0 for u,v in zip(times,times[1:]))
    assert found
    print("PASS: truncated layers",checks,"; repeated prime (q,X,period,higher period)",found)
def sieve():
    for primes in ([2],[2,3],[2,3,5],[2,3,5,7]):
        Q=prod(primes)
        a=next(j for j in range(1,Q+1) if gcd(j*(j+2),Q)==1)
        for m in range(2,120):
            vals=[a+j*Q for j in range(m)]
            assert sum(v%m==0 or (v+2)%m==0 for v in vals)==(2 if gcd(Q,m)==1 else 0)
    assert all(n%2==0 or (n+1)%2==0 for n in range(1,300))
    print("PASS: CRT pair classes; replacing lag +2 by +1 breaks the roughness argument")
if __name__=='__main__':graph();layers();sieve()
