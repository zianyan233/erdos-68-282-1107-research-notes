# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Primitive old polynomial versus a new polynomial on the progression w+h*j."""
from math import comb,gcd,lcm
from random import Random
from collections import Counter
if not __debug__: raise RuntimeError()
def evaluate(f,x):
    return sum(c*x**k for k,c in enumerate(f))
def translate(f,w,h):
    return [h**i*sum(comb(k,i)*c*w**(k-i) for k,c in enumerate(f) if k>=i) for i in range(len(f))]
def det(M):
    if not M:return 1
    return sum((-1)**i*v*det([r[:i]+r[i+1:] for r in M[1:]]) for i,v in enumerate(M[0]) if v)
def res(f,g):
    m=len(f)-1;n=len(g)-1
    return det([[0]*i+f+[0]*(n-1-i) for i in range(n)]+[[0]*i+g+[0]*(m-1-i) for i in range(m)])
rng=Random(39);C=Counter()
for _ in range(600):
    p=rng.choice([3,5,7,11,13])
    f=[rng.randrange(-24,25) for i in range(rng.randrange(2,5))]
    g=[rng.randrange(-20,21) for i in range(rng.randrange(2,6))]
    w=rng.randrange(20);h=p*rng.randrange(1,10)
    if not f[-1] or gcd(*f)!=1 or not evaluate(f,w)%p or not g[-1]%p: continue
    A=translate(f,w,h);R=res(A,g)
    assert R%p and h**(len(f)-1)%gcd(*A)==0
    C['resultants']+=1
    for j in range(-10,11):
        assert evaluate(A,j)==evaluate(f,w+h*j)
        u=gcd(evaluate(A,j),evaluate(g,j))
        assert u and R%u==0
        C['evaluations']+=1
        C['gcd>1']+=int(u>1)
assert res([1,1],[1,2,1])==0
print(C)
