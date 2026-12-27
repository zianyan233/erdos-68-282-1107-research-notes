# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independent lower certificates: integer inverse, square-class dependencies
by parity, root-generated graph, separate propagation at each seed threshold."""
from math import gcd,isqrt
from functools import lru_cache
from collections import deque
if not __debug__:raise RuntimeError()
A=range(1,1000,2)
def sq(t):
    return t>=0 and isqrt(t)**2==t
def measure(nums):
    even=[1];odd=[]
    for n in nums:
        even,odd=even+[n*t for t in odd],odd+[n*t for t in even]
    return 0 if any(sq(v) for v in odd) else (256*sum(sq(v) for v in even))>>len(nums)
def backwards(word):
    # Squared letters, no scaling. A rational root of monic integral polynomial is integral.
    active=[(len(word)-2,-word[-1]**2)]
    visited=set();signs=set()
    while active:
        j,w=active.pop()
        if j<0:return 0
        if (j,w) in visited:continue
        visited.add((j,w))
        S=sum(t*t for t in word[j+1:-1])
        det=S*S-4*(S+word[j]*word[j])*w
        if not sq(det):signs.add(det);continue
        r=isqrt(det)
        assert (S+r)%2==0
        for x in ((S+r)//2,(S-r)//2):
            assert x*(S-x)==w*(S+word[j]*word[j])
            active.append((j-1,x))
    return measure(sorted(signs))
def full(a,b):
    # Exact tree evaluation instead of the shifted sign list; only claim the
    # truncated test when its tree has really died on this word.
    return [backwards([a]+[b]*k) for k in range(2,10)]
# Derive all exceptional pairs by generating square roots s^2=4a^2+5b^2.
dips=set()
for b in A:
    for s in range(isqrt(5*b*b),isqrt(4*999**2+5*b*b)+1):
        t=s*s-5*b*b
        if t%4 or not sq(t//4):continue
        a=isqrt(t//4)
        if a in A and a!=b and sum(full(a,b))<64:dips.add((a,b))
assert {(a//gcd(a,b),b//gcd(a,b)) for a,b in dips}=={(11,3),(109,21),(29,15)}
holes=[]
for a,b in sorted(dips):
    q=full(a,b)
    assert sum(q)>=62 and q[0]==0
    # Independently evaluate 4Z*L(d0)=0 condition: with Z=(v+w)^2/(4(v+w-d0))
    # test both Z(Z-w)=+-w(v+w) by clearing the denominator.
    v=a*a;w=b*b
    num=a*b*(v+w)**2;den=4*w*a*b+v*v
    assert abs(num*(num-w*den))!=w*(v+w)*den**2
    for u in A:
        if sum(q)+backwards([u,a,b,b])<64:holes.append((u,a,b))
assert holes==[(909,109,21)]
@lru_cache(None)
def following(a,b):
    # Direct test via completing a square root; use quadratic residues to filter.
    s=4*b*(a*a+b*b)
    return tuple(c for c in A if sq(b**4-c*s) or sq(b**4+c*s))
assert 21 not in following(909,109) and all(109 not in following(u,909) for u in A)
print('PASS scaled dips',len(dips),'holes',holes)
starts={(a,b):backwards([a]*5+[b]) for a in A for b in following(a,a) if a!=b}
assert len(starts)==919 and min(starts.values())>0
checked=set()
for limit in sorted(set(starts.values())):
    pending=deque(p for p,x in starts.items() if x<=limit)
    seen=set()
    while pending:
        a,b=pending.popleft()
        if (a,b) in seen:continue
        seen.add((a,b))
        pending.extend((b,c) for c in following(a,b))
        if a==b or (a,b) in checked:continue
        checked.add((a,b))
        q=full(a,b)
        if sum(q)+limit>=128:continue
        for u in A:
            s=4*(u*u+a*a)*a*b
            if not (sq(a**4+s) or sq(a**4-s)):continue
            q2=q.copy()
            for i in (0,1):
                if not q2[i]:q2[i]=backwards([u,a]+[b]*(i+2))
            assert sum(q2)+limit>=128,(u,a,b,q2,limit)
    print('PASS density x256',limit,'reachable',len(seen))
assert len(seen)==2123
