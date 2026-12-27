# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


from fractions import Fraction as Q
from itertools import product
from math import isqrt


def local():
    for x in map(Q,range(-35,36)):
        m=x*x-Q(1,3)
        l=x*(x*x-1)
        b=m*(m-1)
        d=m*l*l-b*m*m
        assert d == Q(4,27)*m
        assert Q(27,4)*l*l*(l*l-Q(4,27)) == b*m*m*l*l/d
    print("isolated degree-four composition, exact evaluations",71)


def principal():
    # Independent exact check of the normalized matching at b and the fiber formulas.
    good=bad=0
    for v in [Q(i,7) for i in range(-100,101) if i not in (0,14,-14)]:
        l1,l2=v-1,4/v-1
        assert (l1+1)*(l2+1)==4
        assert 2*(2-l1-l2)==(1-l1)*(1-l2)
        b=2*v
        for L in [v*l1,v*l2]:
            p=2*v-L
            disc=L*(4*v-3*L)
            assert p*p-disc==(b-2*L)**2
            for z in map(Q,(0,1,3,5)):
                assert (z-2*L)*((z-p)**2-disc) == z*(z-b)**2-2*L*(2*L-b)**2
        good+=1
    print("scaled fiber checks",good)


def actual():
    for seed in range(9,19):
        x=seed
        ns=[]
        for i in range(5):
            ns.append(x*x+i)
            ns.append((2+i)*x**3+1)
            x=x**3+i+1
        r=Q(0)
        for n in reversed(ns):
            r+=Q(1,n*n)
            assert 1+isqrt((r.denominator-1)//r.numerator)==n
    print("moving cubic actual tails",10,"of length",10)


if __name__=="__main__":
    assert __debug__
    local()
    principal()
    actual()

