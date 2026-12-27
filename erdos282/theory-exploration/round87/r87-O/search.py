# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
from pathlib import Path
import sys
from math import gcd
from functools import lru_cache
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'round83/r83-O'))
from inverse import witness


@lru_cache(None)
def primes(x):
    return frozenset(p for p in range(2,x+1) if x%p==0 and all(p%t for t in range(2,int(p**.5)+1)))


@lru_cache(None)
def squares(y):
    m=y if y%2 else 2*y
    return {i*i%m for i in range(1,m) if gcd(i,m)==1}


def good(x,y,z):return -x*z%(y if y%2 else 2*y) in squares(y)


def search(N):
    count=0
    for p in (4,8,12,16,20,24,28):
     for x in range(3,N,2):
      t=x+p
      for z in range(t//2+1,2*x):
        if (x+z)%4:continue
        Y=[y for y in range(z//2+1,2*x) if y%2==0 and good(x,y,z) and good(t,y+p,z+2*p)]
        if not Y:continue
        W=[w for w in range(t//2+1,2*z) if w%2==0 and good(z,w,t) and good(z+2*p,w+2*p,t+4*p)]
        for y in Y:
          for w in W:
            if not (good(y,z,w) and good(w,t,y+p) and good(y+p,z+2*p,w+2*p)):continue
            H=(x,y,z,w,t,y+p,z+2*p,w+2*p,t+4*p)
            count+=1
            S=sorted(set().union(*(primes(a) for a in H)))
            b=witness(H,S,False)
            if b:
                print(count,H,b)
                return H,b
    print('none',count)


if __name__=='__main__':search(150)
