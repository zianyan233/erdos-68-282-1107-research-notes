# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Family at maximal new part r, check q and possibility of a squarefree predecessor."""
from fractions import Fraction as F
from math import gcd
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
for r in range(2,61):
    for X in (r**4+1,2*r**4-1,1):
        H=1+r**6*X**2
        A=H*H+r*r*X*X
        B=r*r*H**3+2*r**4*X*X*H+X*X
        n,m,N=X*A,X*B,r*A*B
        y=sum(F(1,i*i) for i in (n,m,N))
        a,q=y.numerator,y.denominator
        assert y==F(1+r**4*H,r*r*X*X*A*B),(r,X,y)
        assert q//gcd(q,n*m)==r*r and (n-1)**2*y<1 and (m-1)**2*(y-F(1,n*n))<1
        assert n*(y*(n*n+F(X**4,r*r))-1)*r**4==X
        C['greedy']+=1
        if X==r**4+1:
            assert q==r*r*X*A*B
            C['cancellation']+=1
            if any(r%p==0 and p%4==3 for p in range(3,r+1) if all(p%i for i in range(2,p))):
                C['inert']+=1
print(C)
