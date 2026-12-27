# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""End-of-word prime budgets on exact terminal words; finite falsification probe."""
from fractions import Fraction as F
from math import prod,gcd,isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
def primes(n):
    p=2
    while p*p<=n:
        if n%p==0:
            yield p
            while n%p==0:n//=p
        p+=1
    if n>1:yield n
def v(n,p):
    e=0
    while n%p==0:n//=p;e+=1
    return e
C=Counter()
def words():
  for m in range(5,21):
    for u in range(m+1,5*m+1):
        for N in range(u+1,4*u+1,3):
            yield (m,u,N)
  for p in [3,7,11,19]:
    for a,b in [(1,7),(2,13),(4,31)]:
      if a%p==0 or b%p==0: continue
      for c in range(10*b*b*p,10*b*b*p+p*p):
        if c%p and sum(pow(z,-2,p*p) for z in (a,b,c))%(p*p)==0:yield (p*a,p*b,p*c)
for ns in words():
            m,u,N=ns
            s=sum(F(1,z*z) for z in ns)
            q=s.denominator
            if s>=F(1,(m-1)**2) or s-F(1,m*m)>=F(1,(u-1)**2):continue
            W=m*u
            # Minimum preterminal cost at the actual maximum exponent.
            B=1
            for p in primes(W*N):
                h=max(v(n,p) for n in ns)
                f=v(q,p)
                assert f<=2*h
                z=(1 if f==2*h else (3 if p%4==3 else 2))
                assert sum(v(n,p)==h for n in ns)>=z
                B*=p**(z*h-v(N,p))
                if z==3:C['inert triple']+=1
                if z==2:C['pair required']+=1
            assert W%B==0
            C['words']+=1;C['sharp']+=int(B==W)
            C['N outside q']+=int(gcd(q,N)==1)
assert C["inert triple"]>0
print(C)
