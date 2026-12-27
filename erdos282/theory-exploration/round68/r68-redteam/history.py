# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independent numerical identities on actual nonterminal prefixes; exact loss
factors, interval endpoint strictness, and the size constants in the proof."""
from fractions import Fraction as F
from math import log,isqrt,gcd,lcm,prod
if not __debug__:raise RuntimeError
cnt=0
for q in range(81,450):
    for a in range(1,q//64+1):
        if gcd(a,q)>1:continue
        R=F(a,q);M=q;rows=[]
        for i in range(8):
            n=isqrt((R.denominator-1)//R.numerator)+1
            X=log(n);b=log(M)/X-1
            assert b>=-1e-12
            V=M*M*R
            assert V.denominator==1
            rows.append((X,b,log(gcd(M,n))/X))
            if R==F(1,n*n):break
            R-=F(1,n*n);M=lcm(M,n)
        if len(rows)<2:continue
        B=(len(rows)-1)/2+rows[0][1]+sum(log(2)/X-r for X,_,r in rows[:-1])
        terms=[(Y/X-1.5+log(2)/X,(Y/X-1)*c) for (X,b,r),(Y,c,s) in zip(rows,rows[1:])]
        assert all(min(e,z)>-1e-12 for e,z in terms)
        assert abs(B-rows[-1][1]-sum(e+z for e,z in terms))<1e-10
        assert rows[-1][0]<=log(q)*prod(2-r for X,b,r in rows[:-1])+1e-9
        cnt+=1
print('deficit identities',cnt)
tau=F(1,10**6)
assert (F(1,2)-4*tau)*(F(3,2)-tau)**2>F(112,100)>1+2001*tau
# norm coefficient from four-site envelopes
assert 2*(9+4)*3*4+(9+4)*20*4+16+1<2000
print('four-site envelope passed')
