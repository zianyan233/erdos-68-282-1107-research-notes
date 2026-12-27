# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Compute polynomial square-root parts in Q[X] independently of evaluating a word."""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
if not __debug__:raise RuntimeError()
def mul(A,B):
    C=[Q(0)]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):C[i+j]+=a*b
    return C
def monic_square(A):
    A=[a/A[-1] for a in A]
    assert len(A)%2
    m=len(A)//2
    S=[Q(0)]*m+[Q(1)]
    for j in range(1,m+1):
        S[-1-j]=(A[-1-j]-sum(S[-1-i]*S[-1-(j-i)] for i in range(1,j)))/2
    return mul(S,S)==A
count=0
for P in [[1,16,64,64,16],[1,64,1024,4096,4096],[2,8,5,7,11],[3,6,3,5,20],[1,4,4,1,1]]:
    B=[Q(-P[1]),Q(0),Q(P[0])]
    fs=[B]
    for i in range(len(P)-1):
        f=[c/P[i] for c in B];f[0]+=Q(P[i+1],P[i])
        B=mul(B,f)
        if i:fs.append(f)
    for mask in range(1,2**len(fs)):
        A=[Q(1)];ok=True
        for i,f in enumerate(fs):
            if mask>>i&1:
                A=mul(A,f)
                ok &= i>0 and P[i]**2==4*P[i-1]*P[i+1]
        assert monic_square(A)==ok
        count+=1
print('products',count)
