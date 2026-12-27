# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""First forced switch at h=-19: forward 2-adic transfer, no primality tests."""
from functools import lru_cache
from math import gcd

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

M=512
ALL=frozenset(range(1,M,2))

@lru_cache(None)
def forward(x,v,B):
    g=gcd(x,M)
    n=M//g
    u=pow(x//g,-1,n)
    # x * choice = b+x+v.  Keep all odd choice lifts modulo M.
    return frozenset(b*z%M for b in B if (b+x+v)%g==0
                     for z in range(u*((b+x+v)//g)%n,M,n) if z%2)

def accepts(C,left,right):
    B=ALL
    for x in range(C-3*left,C,3):
        B=forward(x%M,3,B)
    B=forward(C,-1,B)
    for x in range(C-1,C-1+3*right,3):
        B=forward(x%M,3,B)
    return bool(B)

if __name__=='__main__':
    for a,b in [(56,34),(57,33),(57,34)]:
        S=[C for C in range(6,M,8) if accepts(C,a,b)]
        print("left",a,"right",b,"surviving mod 512",S)
        assert bool(S)==((a,b)!=(57,34))
