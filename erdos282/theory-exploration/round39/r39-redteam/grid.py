# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact loss, including repeated small roots' factors, on full rational grids."""
from fractions import Fraction as F
from math import gcd,isqrt,lcm
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
for q in (64,81,127,169,210,243,625,1009,1729,4096,6552):
    # Both windows: the upper window first subtracts 1, then gives the same input.
    # A strict rational subwindow (0,0.64] suffices for this test.
    for a in range(1,16*q//25+1):
        if gcd(a,q)!=1:continue
        S=F(a,q);P=G=1;n=1;k=0
        while S and k<6:
            u=isqrt(S.denominator//S.numerator)
            if u*u*S<1:u+=1
            n=max(n+1,u)
            assert S*n*n>=1
            B=S.denominator
            f=gcd(q*P,n)
            T=S-F(1,n*n)
            loss=B*n*n//T.denominator
            assert gcd(B,n)<=f**2 and loss<=gcd(B,n)**4
            P*=n;G*=loss
            assert G*T.denominator==q*P*P
            if n**3>q:
                k+=1
                C['tested roots']+=1
                C['nonunit gcd']+=int(f>1)
                C['nonunit cancellation']+=int(loss>1)
                C['gcd but no cancellation']+=int(f>1 and loss==1)
            S=T
        C['six roots' if k==6 else 'ended earlier']+=1
print(C)
# Enumerate true finite greedy continuations and check prefix lcm requirements.
for x in range(5,15):
    for y in range(x+1,50):
        for z in range(y+1,90):
            S=F(1,x*x)+F(1,y*y)+F(1,z*z)
            if (x-1)**2*S>=1 or (y-1)**2*(S-F(1,x*x))>=1:continue
            q=S.denominator
            Q=lcm(x,y,z)
            # Q is a multiple of the minimal square-root denominator. Strip prime factors.
            d=2;u=Q
            while d*d<=u:
                if u%d==0:
                    while u%d==0:u//=d
                    while Q%d==0 and (Q//d)**2%q==0:Q//=d
                d+=1
            if u>1:
                while Q%u==0 and (Q//u)**2%q==0:Q//=u
            P=1
            for n,L in [(x,lcm(y,z)),(y,z)]:
                P*=n;S-=F(1,n*n);B=S.denominator;G=q*P*P//B
                assert L*L%B==0 and G%(Q*P//gcd(Q*P,L))==0
                C['lcm']+=1
print('finite lcm',C['lcm'])
