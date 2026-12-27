# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


from fractions import Fraction as Q
from itertools import product


def budgets():
    # Check the overlap calculation on synthetic factorizations.
    count = 0
    for i,j,k in product(range(6), range(0,5,2), range(0,7,2)):
        if not i+j+k:
            continue
        q = Q(1,3**i) - Q(1,3**j) - Q(1,3**k)
        assert 3**max(i,j,k) % q.denominator == 0
        assert 3**(i+j+k)//q.denominator >= 3**(i+j+k-max(i,j,k))
        count += 1
    assert [h for h in range(4,10) if 10-2*h >= 0] == [4,5]
    assert [o for o in (1,3,5) if 3*o-4 <= o] == [1]
    print("overlap controls",count)


def chebyshev():
    count = 0
    for d,sign,t in product([Q(i,3) for i in range(-12,13) if i], (-1,1), range(-9,10)):
        T = sign*(4*t**3/d-3*t)
        dT = sign*(12*t*t/d-3)
        ddT = sign*24*t/d
        assert 9*(T*T-d) == (t*t-d)*dT*dT
        assert (t*t-d)*ddT + t*dT == 9*T
        count += 1
    print("Chebyshev identities",count)


def final_branch():
    count = 0
    for h,m,sign in product([Q(j,7) for j in range(1,50)],range(1,8),(-1,1)):
        a,b = 3*h/4,h/4
        l_inv_sq = (2*a-h)/m**2
        lhs_zero = Q(8,9)/(m*m*h)
        rhs_zero = l_inv_sq/(b*b)
        assert rhs_zero == 9*lhs_zero
        for t in map(Q,(-3,-1,1,2,4)):
            T = sign*t*(3+4*t*t/h)
            assert T*T+h == (t*t+h)*(1+4*t*t/h)**2
            B = m*m*t*t*(t*t+h)
            BT = m*m*T*T*(T*T+h)
            M = m*(t*t+a)
            L2 = t*t*(t*t+b)**2/l_inv_sq
            assert B*M*M*L2/BT == m*m*t*t*(h/4)**4/l_inv_sq
        count += 1
    print("last-branch exact checks",count,"zero coefficient ratio",rhs_zero/lhs_zero)


def actual():
    for x,f in ((3,0),(9,1)):
        roots = []
        for _ in range(5):
            roots.extend((x*x+f,(1+f)*x**3+f))
            x = x**3+f
        s = Q(0)
        for n in reversed(roots):
            s += Q(1,n*n)
            assert s*(n-1)**2 < 1 <= s*n*n
        print("actual finite prefix",len(roots),"last bit length",roots[-1].bit_length())


if __name__ == "__main__":
    assert __debug__
    budgets()
    chebyshev()
    final_branch()
    actual()

