# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Test the exact two-digit return to a unit numerator with parameter c=1."""
from math import gcd, isqrt
from fractions import Fraction


def step(B):
    n=isqrt(B-1)+1
    a=n*n-B
    if a<=0 or (B+1)%a: return None
    k=isqrt((B+1)//a)
    if k*k*a!=B+1:return None
    m=k*n
    if n*n>=a*(2*m-1):return None
    return n,k,m,B*m*m


def classes(k):
    N=k*k+1
    c=N
    odd=[]
    d=2
    while d*d<=c:
        if c%d==0:
            f=1
            while c%d==0:c//=d;f*=d
            if d>2:odd.append(f)
        d=3 if d==2 else d+2
    if c>2:odd.append(c)
    residues={k}
    for f in odd:
        delta=(N//f)*((-2*k*pow(N//f,-1,f))%f)
        residues |= {(r+delta)%N for r in residues}
    return residues


def sample(limit):
    ntried=0
    for k in range(2,limit+1):
        for r in classes(k):
            for n in (r,r+k*k+1):
                if n<5:continue
                assert (n*n+1)%(k*k+1)==0
                a=(n*n+1)//(k*k+1)
                B=n*n-a
                v=step(B)
                if not v or v[:2]!=(n,k):continue
                ntried+=1
                z=step(v[-1])
                if z:
                    print('consecutive',B,v,z)
    print('attempted return branches',ntried)


if __name__=='__main__':
    sample(1200)

