# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""R95-X: exact direct checks on true windows, formal series, and thresholds."""
from collections import Counter
from fractions import Fraction as F
from math import gcd, isqrt, prod


def mul(a, b, lim):
    z = [0] * min(lim + 1, len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b[:lim+1-i]):
            z[i+j] += x*y
    return z


def series(C, s, sel, odd):
    """Use 2T, integral normalized polynomials, then undo the rescaling."""
    J = sum(2**(i-2) for i in sel)
    lim = J + 1
    z = [1, -C*C]
    G = [1]
    for i in range(1, max(sel)+1):
        k = 2**(i-1)
        f = z.copy()
        if k <= lim:
            f[k] += (4**k)*s[i]
        if i in sel:
            G = mul(G, f, lim)
        z = mul(z, f, lim)
    ell = -C*C + (0 if odd else 4*s[1])
    b = [F(1)]
    sq = [F(1)]
    for r in range(1, lim+1):
        target = G[r] - ell*sq[-1]
        b.append((target-sum(b[j]*b[r-j] for j in range(1, r)))/2)
        sq.append(target)
    c = [x/4**j for j, x in enumerate(b)]
    assert all((2**(4*j)*x).denominator == 1 for j, x in enumerate(c))
    return c


def check_window(A, B, roots, raw, d, sel, odd, counts):
    C = raw[1]
    U = A*roots[0]**2
    T = U-F(C,2)
    Z = U*B
    s, f = {}, {}
    for i in range(1,d+1):
        p = prod(raw[j]**(2**(i-1-j)) for j in range(i))
        s[i] = p*raw[i+1]
        value = s[i] + Z*prod(f.values())
        assert value == p*raw[i]*roots[i]**2
        if i >= 2:
            assert value % (A*A) == 0
        f[i] = value
    G = prod(f[i] for i in sel)
    D,L,M = (A*B,Z,A*B*roots[0]) if odd else (f[1],f[1],f[1])
    E = isqrt(D*G)
    assert E**2 == D*G and M**2 == D*L
    J = sum(2**(i-2) for i in sel)
    b = series(C,s,sel,odd)
    Q = sum(b[r]*T**(2*J-1-2*r) for r in range(J))
    assert (2**(4*J)*Q).denominator == 1
    I = (E-M*Q)**2/D - b[J]**2
    assert I == L*(F(E,M)-Q)**2 - b[J]**2
    assert (2**(8*J)*I).denominator == 1
    if not I:
        if b[J]:
            assert isqrt(D)**2 == D
        else:
            assert (2**(8*J)*prod(s[i] for i in sel)) % L == 0
        counts["zero"] += 1
    counts[f"d{d}-{'odd' if odd else 'even'}"] += 1


def windows():
    counts = Counter()
    for n in range(5,60):
        for a in range(1,7):
            for c in range(1,a*(2*n-1)):
                B = a*n*n-c
                if gcd(a,B) != 1:
                    continue
                P,Q = a,B
                labels, raw, roots = [a*B],[a],[]
                for i in range(5):
                    j = isqrt((Q-1)//P)+1
                    p = P*j*j-Q
                    if not p:
                        break
                    if not i:
                        assert j == n
                    roots.append(j)
                    raw.append(p)
                    labels.append(p*P)
                    P,Q = p,Q*j*j
                for d in range(2,len(roots)):
                    for mask in range(1<<(d-2)):
                        sel = [d]+[i for i in range(2,d) if mask & (1<<(i-2))]
                        g = prod(labels[i] for i in sel)
                        for odd in (True,False):
                            v = g*labels[0 if odd else 1]
                            if isqrt(v)**2 == v:
                                check_window(a,B,roots,raw,d,sel,odd,counts)
    assert all(counts[f"d{d}-{p}"] for d in (2,3,4) for p in ("odd","even"))
    print("actual windows", dict(sorted(counts.items())))


def extremal():
    for d in range(2,8):
        sel = list(range(2,d+1))
        J = 2**(d-1)-1
        for odd in (False,True):
            # By weighted degree, this mixed finite difference picks exactly
            # the coefficient of s_1 ... s_{d-1}, with no repeated parameter.
            coef = 0
            for mask in range(1<<(d-1)):
                s = {i: (mask>>(i-1))&1 for i in range(1,d+1)}
                coef += (-1)**(d-1-sum(s.values())) * series(0,s,sel,odd)[J]
            assert coef == F(int(odd),2)
            s = {i: int(i==d) for i in range(1,d+1)}
            assert series(0,s,sel,odd)[J+1] == F(1,2)
    print("extremal coefficients d=2..7: OK")


def thresholds():
    prev = F(18,10)
    for d in range(2,17):
        def sign(t):
            return (t-1)*(t**(d+1)-t)-(2**(d+1)-4)
        lo,hi = F(1),F(2)
        for _ in range(90):
            t = (lo+hi)/2
            if sign(t)<0:
                lo = t
            else:
                hi = t
        assert sign(lo)<0<sign(hi) and lo>prev
        assert (2-lo)*hi**(d-1)<1
        assert hi*(hi-1)<2/(hi-1)
        assert (2**(d+1)-6)/(lo-1)<lo**(d+1)-lo**2
        if d <= 6:
            print("root", d, f"{float(hi):.12f}")
        prev = hi
    print("threshold and strict margins d=2..16: OK")


if __name__ == "__main__":
    thresholds()
    extremal()
    windows()

