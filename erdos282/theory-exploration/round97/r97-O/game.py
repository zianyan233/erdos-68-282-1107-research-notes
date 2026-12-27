# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Exact minimization in R97-O, including infeasible color strings."""
from fractions import Fraction as F
from itertools import product
from collections import Counter

def words(n):
    ext={'P':['QP','DQ','DP'],'Q':['PQ','DP','DQ']}
    for choices in product(range(3),repeat=n):
        s='P'
        for c in choices:s+=ext[s[-1]][c]
        yield s

def scores(s):
    u=d=F(0)
    for i in range(len(s)-1,-1,-1):
        if s[i]=='Q':u+=1
        elif i+1<len(s) and s[i+1]!='Q':u/=2
        if s[i]=='D':d+=1
        if not i%2 and i+1<len(s) and s[i+1]!='D':d/=2
    j=s.rindex('P')
    p=1
    while j>0:
        if j>=6 and s[j-6:j+1]=='PDQPQDP':
            p=1+(p+2)//2
            j-=6
        else:
            i=s.rindex('P',0,j)
            L=j-i-1
            e=1 if L==3 else max(0,L-1)
            p=1+(p+(1<<e)-1)//(1<<e)
            j=i
    return p,u,d

cases=((6,F(6),'PDQPQDQDPQPQP'),(8,F(49,8),'PDQPQDQDPQPDPQPQP'))

def main():
    for n,target,example in cases:
        hist=Counter()
        seen=False
        for w in words(n):
            s=scores(w)
            hist[sum(s)]+=1
            if w==example:
                assert sum(s)==target
                seen=True
        assert seen and sum(hist.values())==3**n and min(hist)==target
        print('rows',2*n+1,'strings',3**n,'min',min(hist),'ties',hist[target],
              'example',example,tuple(map(str,scores(example))))

if __name__=='__main__':main()

