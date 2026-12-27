# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Same-denominator cylinders, exact second-root counts and overlap tests."""
from fractions import Fraction as F
from math import gcd,isqrt
from collections import defaultdict,Counter
if not __debug__:raise RuntimeError()
def root(x):return 1+isqrt((x.denominator-1)//x.numerator)
for q in (100003,1000003):
    assert all(q%p for p in range(2,isqrt(q)+1))
    groups=defaultdict(list);counts=Counter()
    for a in range((q+19)//20,q//12+1):
        R=F(a,q);D=1;word=()
        while R:
            n=root(R)
            if n**3>q:break
            S=R-F(1,n*n)
            D*=n*n;word+=(n,)
            assert S>0 and (D*q)%S.denominator==0
            m=root(S);x=a-q*(F(a,q)-S)
            assert x==q*S and (m-1)**2*x<q<=m*m*x
            groups[word].append((a,m))
            assert gcd(m,q)==1
            counts['visits']+=1
            counts['overlap']+=int(gcd(D,m)>1)
            counts['grid crossing']+=int(m**3>q)
            counts['following root exists']+=int(m**3>q and S>F(1,m*m))
            R=S
    for w,row in groups.items():
        assert row[-1][0]-row[0][0]+1==len(row)
        assert all(b[1]<=a[1] for a,b in zip(row,row[1:]))
    print(q,len(groups),max(map(len,groups)),counts)
