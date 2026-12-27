# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""An explicit integer ledger; NOT a solution of the residual equations."""
from math import gcd,isqrt,lcm,prod,log
if not __debug__:raise RuntimeError('assertions required')
def supply(N):
    p=5;P=[]
    while len(P)<N:
        if p%4==1 and all(p%d for d in range(2,isqrt(p)+1)) and all(pow(a,(p-1)//2,p)==1 for a in (2,17,34)):
            P.append(p)
        p+=4
    return P
def build(N,L):
    P=supply(N+3)
    t={};w=[]
    for i,p in zip(range(-2,N),P):
        t[i]=p**(4*int(L*(1.5**i)/8/log(p)))
    m=t[-2]*t[-1]*P[-1]**int(4*L/9/log(P[-1]))
    for i in range(N):
        s=t[i-1]*isqrt(isqrt(t[i-2]))**3
        assert m%s==0 and gcd(t[i],s)==1
        n=m//s*t[i]
        assert lcm(m,n)==m*t[i] and gcd(n,m)==m//s
        assert all(gcd(s*t[i],w[j][1]*w[j][2])==1 for j in range(i%3,i,3))
        V,U=(2,17,34)[i%3],(2,17,34)[(i+1)%3]
        assert t[i]**2*V-s*s!=U
        w.append((m,s,t[i],n))
        m*=t[i]
    return w
if __name__=='__main__':
    for L in (200,800,3200):
        w=build(9,L)
        print('scale',L,'max log-ratio error',round(max(abs(log(s)/log(m)-0.5) for m,s,t,n in w),6))
    print('PASS: full-split support and genuine LCM updates; all prescribed residual equalities fail (negative control)')
