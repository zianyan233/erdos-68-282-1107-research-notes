# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Sign matrix of simple returns on true greedy words built backwards."""
from math import gcd,prod
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError()
def lift(p,a):
    for u in range(1,p*p):
        if u%p:
            rhs=(-pow(a,-2,p*p)-pow(u,-2,p*p))%(p*p)
            v=next((v for v in range(1,p*p) if v%p and pow(v,-2,p*p)==rhs),None)
            if v:return u,v
    raise RuntimeError()
def sign(x,p):
    a=x.numerator;b=x.denominator
    assert a
    while a%p==0:a//=p
    while b%p==0:b//=p
    return pow(a*pow(b,-1,p),(p-1)//2,p)
def rank(rows):
    basis={}
    for a in rows:
        while a:
            i=a.bit_length()
            if i not in basis:basis[i]=a;break
            a^=basis[i]
    return len(basis)
def crt(pairs):
    z=0;l=1
    for a,b in pairs:
        z+=l*((a-z)*pow(l,-1,b)%b)
        l*=b
    return z,l
C=Counter()
for pattern in [(0,1,2,3),(0,0,1,1),(0,0,0,0),(0,1,0,2)]:
    ps=(3,7,11,19);early=prod(ps)
    res={p:lift(p,early//p) for p in ps}
    for trial in range(20):
        word=[early];t=max(pattern)+1
        for i in range(t+1):
            pairs=[]
            for p,j in zip(ps,pattern):
                r=p*res[p][int(i==t)] if i in (j,t) else trial% (p-1)+1
                pairs.append((r,p**3))
            z,l=crt(pairs)
            word.append(z+l*(2+trial+2*word[-1]**2//l))
        S=sum(F(1,n*n) for n in word)
        assert gcd(S.denominator,early)==1
        states=[]
        for n in word:
            assert S*n*n>=1 and S*(n-1)**2<1
            states.append(S);S-=F(1,n*n)
        assert not S
        matrix=[]
        for p,j in zip(ps,pattern):
            assert all(sign(s,p)==p-1 for s in states[1:j+2])
            assert all(sign(s,p)==1 for s in states[j+2:])
            matrix.append(sum((sign(s/states[1],p)!=1)<<i for i,s in enumerate(states[2:])))
        assert rank(matrix)==t
        C['words']+=1
        C['independent ratios']+=t
        for i in range(4):
            for j in range(i):
                if pattern[i]!=pattern[j]:continue
                p,s=ps[i],ps[j]
                if (sign(states[0],p)==1)!=(sign(states[0],s)==1):
                    C['opposite pivots']+=1
print(C)
assert C['opposite pivots']
