# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact rational-grid local models for the rounding lift. No global grid distribution asserted."""
from fractions import Fraction as F
from math import isqrt,comb
if not __debug__:raise RuntimeError()
def root(S):return isqrt((S.denominator-1)//S.numerator)+1
for d in (1,2,3,4):
    T=2**100
    B=(4*T)**d*2**50
    M=B+T//64
    x0=F(M)-F(1,3)
    # S_j=(1+j/T)/x0^2 lies on a grid with step 9/q.
    step=T*x0**2
    assert step.denominator==9
    q=9*step
    rows=[]
    for j in range(-8,9):
        S=F(T+j,T)/x0**2
        assert (S*q).denominator==1
        m=root(S)
        poly=M+sum(B*comb(2*i,i)*(-j)**i//(4*T)**i for i in range(1,d+1))
        assert m==poly
        theta=F(1,3)+F(j,128)
        assert (m-theta-F(1,10**7))**2*S<1<(m-theta+F(1,10**7))**2*S
        Y2=1/(S-F(1,m*m))
        rows.append(Y2)
    # Square of the next unrounded root, normalized by M^3, tracks 1/(2 theta).
    err=max(abs(v/M**3-F(1,2*(F(1,3)+F(j,128)))) for j,v in zip(range(-8,9),rows))
    assert err<F(1,10**7)
    for k in range(1,8):
        rows=[b-a for a,b in zip(rows,rows[1:])]
        assert all((-1)**k*z>0 for z in rows)
    print('degree',d,'grid bits',int(q).bit_length(),'normalized error',float(err))
