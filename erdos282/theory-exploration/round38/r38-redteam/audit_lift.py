# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Test the two-sided translation, lifting and smooth child derivatives with exact rational jets."""
from fractions import Fraction as F
from math import comb
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
T=2**180
R=64; eta=F(1,4); L=int(R*eta**2)
def near(x):return (x+F(1,2))//1
def inv(series):
    v=[1/series[0]]
    for i in range(1,len(series)):
        v.append(-sum(series[j]*v[i-j] for j in range(1,i+1))/series[0])
    return v
def mul(a,b):
    return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(len(a))]
def normsqrt(s):
    v=[F(1)]
    for i in range(1,len(s)):
        v.append((s[i]/s[0]-sum(v[j]*v[i-j] for j in range(1,i)))/2)
    return v
for d in range(1,6):
    B=T**d*2**24
    # X(a) = B/(1-a/T) - 1/2 + 3a/(2R)
    def coeff(a,h,i):
        return F(B*T*h**i,(T-a)**(i+1))+[F(3*a,R*2)-F(1,2),F(3*h,R*2),F(0)][min(i,2)]
    def theta(a):return -coeff(a,1,0)%1
    def rem(a,h,i):
        x=coeff(a,h,i)
        return x-near(x)
    def marked(a,h,pad):
        return (1-pad<=R*rem(a,h,1)<=2+pad and
                all(abs(rem(a,h,i))*R**(2*i)<=1+pad for i in range(2,d+1)))
    for a in range(-50,51,5):
        if not eta<=theta(a)<=1-eta:continue
        for h in range(1,150):
            if not marked(a,h,0):continue
            for j in (-L,-1,1,L):
                w=a-j*h
                assert marked(w,h,eta) and abs(theta(a)-theta(w))<=3*eta**2
                C['translations']+=1
                if j!=L or a!=0:continue
                poly=[-(-coeff(w,h,0)//1)]+[near(coeff(w,h,i)) for i in range(1,d+1)]
                for z in (0,1,L):
                    F0=[coeff(w+h*z,h,i) for i in range(9)]
                    P=[F(sum(comb(k,i)*poly[k]*z**(k-i) for k in range(i,d+1))) for i in range(9)]
                    assert 0<P[0]-F0[0]<1
                    # Compute Y from inverse squares, rather than the formula in (6).
                    p=inv(P);f=inv(F0)
                    S=[x-y for x,y in zip(mul(f,f),mul(p,p))]
                    Y=normsqrt(inv(S))
                    D0=P[0]-F0[0]
                    for i in range(1,9):
                        target=F(comb(2*i,i),4**i)*(rem(w,h,1)/D0)**i
                        assert abs(Y[i]/target-1)<F(1,10**12)
                        C['derivatives']+=1
assert C['derivatives']>0
print(C)
