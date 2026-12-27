# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Finite sign and reachability certificates for the moving terminal length."""
from fractions import Fraction as F
from math import gcd,isqrt,prod
from collections import Counter
from itertools import combinations
if not __debug__: raise RuntimeError("asserts required")
letters=range(1,1000,2)
def sq(n):return n>=0 and isqrt(n)**2==n
def triple(x,y,z):
    s=4*(x*x+y*y)*y*z
    return sq(y**4+s) or sq(y**4-s)
def budget(values):
    # 64 times the density guaranteed by all-minus signs
    assert len(values)<=6
    rel=0
    for k in range(len(values)+1):
        for part in combinations(values,k):
            if sq(prod(part)):
                if k%2:return 0
                rel+=1
    return 64*rel//(2**len(values))
def reverse(x,z):
    live={-F(z,x)**2};bad=[]
    for j in range(1,6):
        nxt=set()
        for y in live:
            D=(j-1)**2-4*j*y
            a=D.numerator*D.denominator
            if not sq(a):bad.append(a);continue
            d=F(isqrt(a),D.denominator)
            nxt.update(((j-1-d)/2,(j-1+d)/2))
        live=nxt
    assert not live and len(bad)<=5
    return budget(bad)
def shifted(x,z,j):
    return budget([-i*(3*i+4) for i in range(1,j-1)]+[
        (j-1)*(j+3)*z*z+4*x*x,-(j-1)*(3*(j-1)*z*z+4*x*x)])
def main():
    ratios={(x,z):reverse(x,z) for x in letters for z in letters
            if x!=z and gcd(x,z)==1 and triple(x,x,z)}
    assert len(ratios)==296 and min(ratios.values())>=2
    cheap={(x*k,z*k) for (x,z),v in ratios.items() if v<8
           for k in range(1,1000//max(x,z)+1,2) if k*max(x,z)<=999}
    todo=list(cheap);reach=cheap.copy()
    while todo:
        x,y=todo.pop()
        for z in letters:
            if (y,z) not in reach and triple(x,y,z):
                reach.add((y,z));todo.append((y,z))
    assert (len(cheap),len(reach))==(46,65)
    print('PASS exit density x64',sorted(Counter(ratios.values()).items()),'weak starts/closure',len(cheap),len(reach))
    exceptional=set();low=64;normal=64
    for x in letters:
        for z in letters:
            if x==z or gcd(x,z)>1:continue
            if sq(4*x*x+5*z*z):
                exceptional.add((x,z))
                b=sum(shifted(x,z,j) for j in range(3,7))
                low=min(low,b)
            else:
                b=shifted(x,z,2)+shifted(x,z,3)
                if b<22:b+=shifted(x,z,4)
                normal=min(normal,b)
    assert not any((x//gcd(x,z),z//gcd(x,z)) in exceptional for x,z in reach if x!=z)
    assert len(exceptional)==279 and low>=15 and normal>=20
    print('PASS exceptional ratios',len(exceptional),'min post-center budgets x64 (exceptional, ordinary)',low,normal)
if __name__=='__main__':main()
