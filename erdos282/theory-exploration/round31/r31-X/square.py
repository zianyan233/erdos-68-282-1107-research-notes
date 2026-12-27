# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Right triangles with bounded successive numerators, using only integer inequalities."""
from math import gcd,isqrt
from collections import Counter
def root4(B):
    r=1;p=2
    while p*p<=B:
        t=0
        while B%p==0:B//=p;t+=1
        r*=p**((t+3)//4);p+=1
    return r*B
def scan(N,A):
    C=Counter();largest=[]
    for k in range(2,isqrt(N)+1):
        for t in range(1,isqrt(k)+1):
            if k%(t*t)==0:u=t
        for n in range(((2*k*k-1)+(k//u)-1)//(k//u)*(k//u),N+1,k//u):
            assert n*n%k==0
            if (n*n-k*k)%(2*k):continue
            m=(n*n-k*k)//(2*k)
            for a in range(1,A+1):
                for B in range(a*n**4//(m*m+n*n)+1,min((2*n-1)*a,(a*n**4-1)//((m-1)**2+n*n)+1)):
                    if gcd(a,B)!=1:continue
                    l=4*a*k*k-B
                    assert 0<l<3*a
                    C['all']+=1
                    c=B//gcd(B,n**4)
                    if c>A:continue
                    r=root4(B//c)
                    assert n%r==0 and gcd(k,B)==gcd(k,l)
                    C['small']+=1
                    largest.append((n,m,k,a,c,l,r))
    print(C,sorted(largest)[-6:])
if __name__=='__main__':scan(8000,8)
