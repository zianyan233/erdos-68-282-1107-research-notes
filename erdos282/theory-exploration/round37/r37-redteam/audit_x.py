# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independent reduced composite grids, unrestricted negative controls and word recursion."""
from math import gcd,isqrt,lcm
from collections import Counter
if not __debug__:raise RuntimeError()
# Independent direct integer algorithm. Include small exceptional grids.
C=Counter()
for q in list(range(37,800))+[2**15,3**10,83160,100003,2**17-1,210210,500009]:
    for a in range((q+19)//20,q//12+1):
        if gcd(a,q)!=1:continue
        A,B=a,q;P=1;G=1;word=[]
        Q=1
        for i in range(15):
            n=1+isqrt((B-1)//A)
            assert not word or (n>word[-1] and 4*n*n>word[-1]**3)
            word.append(n)
            g=gcd(A*n*n-B,B*n*n)
            assert gcd(B,n)**4%g==0
            G*=g;P*=n
            A,B=(A*n*n-B)//g,B*n*n//g
            assert q*P*P==B*G and gcd(A,B)==1
            if n**3>q:
                C['crossed']+=1;C['steps']+=i+1
                C['terminal crossing']+=int(not A)
                if A:
                    r=isqrt((B-1)//A)+1
                    assert 4*r*r>n**3
                    C['after crossing']+=1
                    C['gcd with q']+=int(gcd(q,n)>1)
                    if r*r*A==B:
                        assert (G*r)**2%(q*P*P)==0
                        C['terminal next']+=1
                break
            if A==0:
                C['early termination']+=1;break
        else:raise AssertionError()
print(C)
# Verify the necessary word count recursively by a different threshold inversion.
N=720
w=[0]*(N+1)
for n in range(4,N+1):
    w[n]=int(n<=5)+sum(w[j] for j in range(4,n) if (j*(j-1))**2//(2*j-1)<n*n)
    assert w[n]>0
print('direct word envelope at',N,w[-1])
# Rigorous exponent margins with exact fractions for several choices.
from fractions import Fraction as F
for j in (25,64,255,1000):
    delta=F(1,j);eps=delta/2;k=j+1
    assert 1-(F(1,3)-delta)*(3+eps)>=2*delta
    assert 2*delta-F(3,4)/k>=delta
    assert 3*delta<1
print('margins OK')
