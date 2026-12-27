# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Count the paid levels and check the endpoint cases independently of heights reached."""
from math import isqrt
from itertools import combinations
if not __debug__:raise RuntimeError()
def level(p,q):
    X=p*next(t for t in range(1,3*q) if (p*t+1)%q==0 and p*t%3==1)
    x=min(X,3*p*q-1-X)
    return x if x<=p*q else 3*p*q-2-2*x
def count(h,M,x,y):
    return (x-h)//(3*M)-(y-h)//(3*M)
def main():
    P=[i for i in range(13,200) if all(i%d for d in range(2,isqrt(i)+1))]
    used=0
    for p,q in combinations(P,2):
        h=level(p,q);M=p*q
        assert q-2<=h<=M
        for g in (p*p,q*q,M*M):
            for x in (M,5*M-1,5*M,5*M+1,g+1,g+3,3*g+17,40*g):
                if x<=g or x<M:continue
                y=(2*x-1)//g
                if x<5*M:assert y<h
                n=count(h,M,x,y)
                assert n*8*M>=x
                used+=1
    print(len(P),'primes',used,'endpoint checks')
if __name__=='__main__':main()
