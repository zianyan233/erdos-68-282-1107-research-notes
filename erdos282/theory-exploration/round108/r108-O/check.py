# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent exact checks of the automatic AP ball and the excursion generator."""
from build import factor,ball
from math import gcd
from walk import walks,weights
from excursion import walk
from fractions import Fraction as F

def check_ap():
    tests=0
    for x in range(3,94):
        for u in range(2,2*x):
            if gcd(x,u)>1:continue
            v=2*u-x
            if v<2:continue
            for m in range(1,8):
                w=m*x-u
                if not 1<w<2*v or x>=2*w:continue
                A=(x,u,v,w)
                for p,e in factor(x).items():
                    if p==2:continue
                    q=p**e
                    assert ball(A,p,1,q)
                    mod=q*q
                    for j in {0,1,p-1,q-1}:
                        # At U, b=-U modulo q. Unit steps computed modulo q squared.
                        b=-u+q*j
                        for h,r in [(u,v),(v,w),(w,x)]:
                            assert gcd(b*r if r!=x else b,p)==1
                            b=b*(b+r)*pow(h,-1,mod)%mod
                        assert (b+u-x)%mod==0
                        num=b*(b+u)
                        assert num%q==0 and (num//q*pow(x//q,-1,q)+u)%q==0
                        tests+=1
    return tests

def check_walks():
    from itertools import product
    observed=set()
    for eta in product([F(1),F(-1)],repeat=8):
        if sum(eta)!=0:continue
        z=walk(eta)
        if z:observed.add(z)
    expected={(1,K,weights(K)) for K in walks(8) if min(weights(K))<0<max(weights(K))}
    assert observed==expected
    return len(expected)

if __name__=='__main__':
    print('AP center lifts:',check_ap())
    print('nontrivial signed eight-step shapes:',check_walks())
