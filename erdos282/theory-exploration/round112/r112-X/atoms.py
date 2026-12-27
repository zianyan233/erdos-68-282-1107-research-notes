# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact sparse expansion in hyperbolic trace atoms for an infinite-orbit search."""
from fractions import Fraction as Q
from math import gcd, isqrt
from itertools import combinations

def T(n,t):
    a,b=2,t
    for _ in range(n):
        a,b=b,t*b-a
    return a

bases=('C1','C2','C3','C6','A1','A2')
def term(key,t):
    p,q,r,s=key
    return Q(1,(t-2)**p*(t+2)**q*(t+1)**(2*r)*(t-1)**(2*s))

def degree(key):
    p,q,r,s=key
    return p+q+2*r+2*s

def atoms(t):
    return [Q(1,T(k,t)-2) for k in (1,2,3,6)] + [Q(1,T(k,t)+1) for k in (1,2)]


def solve(M,n):
    M=[row.copy() for row in M]
    for i in range(n):
        j=next(j for j in range(i,len(M)) if M[j][i])
        M[j],M[i]=M[i],M[j]
        M[i]=[x/M[i][i] for x in M[i]]
        for j in range(len(M)):
            if j!=i:
                M[j]=[x-M[j][i]*y for x,y in zip(M[j],M[i])]
    assert not any(any(row) for row in M[n:])
    return [M[i][n] for i in range(n)]


def expand(key):
    return tuple(solve([atoms(t)+[term(key,t)] for t in range(3,10)],6))


def keys():
    for k in range(1,16):
        yield tuple((k>>j)&1 for j in range(4))

if __name__=='__main__':
    for key in sorted(keys(),key=degree):
        v=expand(key)
        print(''.join(map(str,key)),'D' if key[0] else '1','deg',degree(key),*[f'{b}:{e}' for b,e in zip(bases,v) if e])

