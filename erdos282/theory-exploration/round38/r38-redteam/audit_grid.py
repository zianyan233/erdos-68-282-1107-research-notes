# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Original grids including initial deletion; compare exact greedy decisions and dyadic cells."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from math import gcd,isqrt
if not __debug__:raise RuntimeError()
C=Counter()
def ordinary(S):
    return 1+isqrt((S.denominator-1)//S.numerator)
def take(S,prev):
    n=max(ordinary(S),prev+1)
    assert S*n*n>=1 and (n==prev+1 or S*(n-1)**2<1)
    return n,S-F(1,n*n)
def offsetbin(S,m):
    # floor(4*(m-1/sqrt(S))) for ordinary roots, no floating arithmetic
    return sum((4*m-i)**2*S>=16 for i in (1,2,3))
for q in [127,256,777,1024,1729,4096,6561,10007,23100]:
    # Rigorous bounds around the upper endpoint by alternating arctan via Machin.
    def atan(v):
        return sum((F((-1)**j,(2*j+1)*v**(2*j+1)) for j in range(20)),F(0))
    pi=16*atan(5)-4*atan(239)
    alpha=pi*pi/6-1
    assert int(q*(alpha-F(1,10**22)))==int(q*(alpha+F(1,10**22)))
    groups=defaultdict(list);bins=Counter()
    for a in range(1,1+int(q*alpha)):
        S=F(a,q);word=[];skip=False
        assert take(1+S,0)==(1,S)
        while S:
            prev=word[-1] if word else 1
            n,V=take(S,prev)
            if n>=5 and n>prev+1:skip=True
            if skip:assert n==ordinary(S)
            if n**3>q:
                if not skip or not n>5:
                    C['early nonordinary or small']+=1
                    break
                assert ordinary(S)**3>q
                b=isqrt(S.denominator//S.numerator).bit_length()-1
                M=2**b
                assert M*M*S<=1<4*M*M*S
                groups[tuple(word),M].append(a)
                if gcd(q,a)==1:
                    digit=[]
                    for i in range(3):
                        if not S:digit.append(0);continue
                        n=ordinary(S)
                        digit.append(offsetbin(S,n))
                        S-=F(1,n*n)
                    bins[tuple(digit)]+=1
                    C['crossing reduced']+=1
                break
            S=V;word.append(n)
        else:C['ended before']+=1
    for (w,M),row in groups.items():
        assert row[-1]-row[0]+1==len(row)
        assert (len(row)-1)*M*M<=q
        if w and w[-1]>=5 and (len(w)==1 or w[-1]>w[-2]+1):
            assert w[-1]**3<16*M*M
    C['intervals']+=len(groups)
    C['clipped or short']+=sum(len(row)<=2 for row in groups.values())
    print('q',q,'cells',len(groups),'3-offset bins seen',len(bins))
print(C)
