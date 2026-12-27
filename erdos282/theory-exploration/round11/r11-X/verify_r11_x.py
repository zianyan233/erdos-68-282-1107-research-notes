# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Finite exact controls for R11-X. No disk I/O, network, or third-party imports."""

from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, lcm, prod


def inv(n):
    return F(1, n*n)


def width(n):
    return inv(n-1) - inv(n)


def ceil(x):
    return -(-x // 1)


def root(x):
    return isqrt((x.denominator-1)//x.numerator)+1


def greedy(x, cap):
    rows = []
    while x and len(rows) < cap:
        n = root(x)
        assert inv(n) <= x < inv(n-1)
        rows.append((n, x))
        x -= inv(n)
    return rows


def pair(roots):
    return sum((inv(n) for n in roots), F(0))


def advance(M, H, J, n):
    return lcm(M, n), lcm(H, gcd(M, n)), lcm(J, gcd(H, n))


def grids(D, roots):
    M = H = J = D
    prod = 1
    for n in roots:
        M, H, J = advance(M, H, J, n)
        prod *= n
    K, rem = divmod(D*D*prod, M*H)
    assert not rem and M % H == H % J == 0
    return M, H, J, K


def crowded(prefix, previous, H):
    offset = 1 - ((prefix*H*H) % 1)
    return H*H*width(previous) > 1+offset


def candidate(prefix, n, g, previous):
    # First point of g^-2 Z strictly above the translated left endpoint.
    x = F(((prefix+inv(n))*g*g)//1+1, g*g)
    ceiling = inv(n-1) if previous is None else min(inv(n-1), width(previous))
    return x if x < prefix+ceiling else None


def sf(n):
    f, b, p = 1, 1, 2
    while p*p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        b *= p**(e//2)
        if e % 2:
            f *= p
        p += 1
    return f*n, b


def exposed(D, past, M, H, r):
    E = M//H
    A, B = r.numerator, r.denominator
    assert B % (E*E) == 0
    U = r*M*M
    assert U.denominator == 1 and gcd(U.numerator, E) == 1
    pieces = []
    for j, n in enumerate(past):
        rivals = lcm(D, *past[:j], *past[j+1:])
        d = n//gcd(n, rivals)
        if d > 1:
            assert (U+(M//n)**2) % (d*d) == 0
            pieces.append((d, M//n))
    cat = 1
    for d, _ in pieces:
        assert gcd(cat, d) == 1
        cat *= d
    assert cat == E
    if E == 1 or max(A, B).bit_length() > 28:
        return 0
    S, a = sf(A)
    T, b = sf(B)
    assert M % (T*b) == 0
    z = a*(M//(T*b))
    C = S*T
    assert U == C*z*z and gcd(z, E) == 1
    # CRT at full squared orders, including powers of two.
    witness = 0
    for d, val in pieces:
        part = (E//d)**2
        witness += val*part*pow(z*part, -1, d*d)
    assert (witness*witness+C) % (E*E) == 0
    return 1


def rational_controls():
    nonsquare = 0
    cuts = roots_checked = windows = blocks = 0
    for q in range(50, 302):
        for p in range(1, (q-1)//49+1):
            if gcd(p, q) > 1:
                continue
            x = F(p, q)
            rows = greedy(x, 8)
            ns = [n for n, _ in rows]
            history = [grids(q, ns[:i]) for i in range(len(ns)+1)]
            W = q
            for i, (n, r) in enumerate(rows):
                cuts += 1
                M, H, J, K = history[i]
                N, G, _, K1 = history[i+1]
                t = N//M
                assert G % H == K1 % K == 0 and (N//G) % t == 0
                roots_checked += exposed(q, ns[:i], M, H, r)
                if r > inv(n):
                    prev = ns[i-1] if i else None
                    g = J if i and crowded(x-r, prev, H) else H
                    assert (x*g*g).denominator == 1
                    if g*g*width(n) <= 1:
                        assert candidate(x-r, n, g, prev) == x
                for scale, mult in ((W, n*n), (M*M, t*t)):
                    u = scale*r
                    c = (scale*mult)//(n*n)
                    assert u.denominator == 1 and c*n*n == scale*mult
                    assert (r-inv(n))*scale*mult == mult*u-c
                    if i+3 >= len(rows):
                        continue
                    Z = scale*pair(ns[i:i+2])
                    tail = scale*rows[i+2][1]
                    assert Z+tail == u
                    Z1 = scale*mult*pair(ns[i+1:i+3])
                    h = ceil(Z1)-mult*ceil(Z)+c
                    assert h == scale*mult*inv(ns[i+2])-mult*(ceil(Z)-Z)+ceil(Z1)-Z1
                    if tail < 1 and scale*mult*rows[i+3][1] < 1:
                        windows += 1
                        assert ceil(Z) == u and h == 0
                        small = mult*(ceil(Z)-Z) < 1
                        z = ns[i+2]
                        assert small == (scale*mult*rows[i+2][1] < 1)
                        if isqrt(scale*mult)**2 == scale*mult:
                            assert small == (scale*mult < z*z)
                        elif (z-1)**2 < scale*mult < z*z and not small:
                            if not nonsquare:
                                print("nonsquare boundary: p,q,i,F_next,n_next2 =", p,q,i,scale*mult,z)
                            nonsquare += 1
                    Z3 = scale*pair(ns[i:i+3])
                    if scale*rows[i+3][1] < F(1, 2):
                        assert (Z3+F(1, 2))//1 == u
                W *= n*n
                for j in range(i+1, min(i+5, len(rows))):
                    blocks += 1
                    B = history[j][0]
                    U, V = int(M*M*r), int(B*B*rows[j][1])
                    diff = (B//M)**2*U-V
                    terms = [B//s for s in ns[i:j]]
                    assert diff == sum(v*v for v in terms)
                    d = B//lcm(*ns[i:j])
                    assert diff % (d*d) == 0 and valuation(diff//(d*d), 2) <= 2
    assert min(nonsquare, cuts, roots_checked, windows, blocks) > 0
    print("rational cuts, nontrivial CRT witnesses, decoded pairs, short blocks:",
          cuts, roots_checked, windows, blocks)


def valuation(x, p):
    assert x > 0
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def plateau():
    a, b, c, d = ns = [13, 34, 221, 3509]
    x, y = F(1, 147), F(20932, 3076983)
    assert [n for n, _ in greedy(y, 4)] == ns
    assert [n for n, _ in greedy(x, 3)] == ns[:3]
    M, H, J, _ = grids(21, ns[:2])
    N, G, L, _ = grids(21, ns[:3])
    assert (M, H, J, N, G, L) == (9282, 21, 21, 9282, 4641, 21)
    assert G*G*width(c) == F(194481, 48400) and L*L*width(c) < 1
    P, Q = pair(ns[:2]), pair(ns[:3])
    assert not crowded(P, b, H) and crowded(Q, c, G)
    assert x-Q == F(1, 28718508) and root(x-Q) == 5359
    assert 5358**2 < 147*a*a*b*b == 28718508 < 5359**2
    assert candidate(P, c, H, b) == x and candidate(Q, d, G, c) == y
    assert candidate(Q, d, L, c) is None and (y-x)*G*G == 1
    U, V = M*M*(x-P), N*N*(y-Q)
    assert (U, V, V-U+(N//c)**2, M*M*(x-Q)) == (1767, 7, 4, 3)
    assert U < ceil(M*M*pair(ns[2:])) == 1771
    # Entire infinite continuation d,d^2,d^4,... fits this prefix.
    hi = Q+F(1, d*d-1)
    for k, n in enumerate(ns):
        assert hi-pair(ns[:k]) < inv(n-1)
    print("plateau: t=1, exposed-only jump=4, extra rank rejects")


def five():
    for s in range(3, 25):
        mod = 1 << s
        z = 1
        for k in range(3, s):
            if (z*z+7) % (1 << (k+1)):
                z += 1 << (k-1)
        assert (z*z+7) % mod == 0
        u = pow(z, -1, mod)
        ns = []
        for residue in (2*u, 2, 2, 2, 1):
            bound = ns[-1]**2 if ns else 8
            ns.append(bound+(residue-bound) % (2*mod))
        L = lcm(*ns)
        terms = [L//n for n in ns]
        assert valuation(L, 2) == 1 and gcd(*terms) == 1
        assert sum(t*t for t in terms) % mod == 0
        assert [n for n, _ in greedy(pair(ns), 5)] == ns
    print("five-square boundary: primitive greedy norms divisible by 2^s, s=3..24")


def iroot(x, k):
    lo, hi = 0, 1 << ((x.bit_length()+k-1)//k)
    while hi-lo > 1:
        m = (hi+lo)//2
        if m**k <= x:
            lo = m
        else:
            hi = m
    assert lo**k <= x < (lo+1)**k
    return lo


def next_factor(n, used):
    n += (1-n) % 16
    while gcd(n, used) > 1:
        n += 16
    return n


def triples():
    # kappa=2^(-1/6). Factors target (2T)^(1/8), (T^7/2)^(1/8),
    # (T^33/2^7)^(1/24); integer floors followed by a progression search.
    D = T = 1 << 160
    used, ns = D, []
    for _ in range(3):
        a = next_factor(iroot(2*T, 8), used)
        b = next_factor(iroot(T**7//2, 8), used*a)
        c = next_factor(iroot(T**33//128, 24), used*a*b)
        assert a % 16 == b % 16 == c % 16 == 1
        used *= a*b*c
        ns.extend((a*b, a*c, b*c))
        T = iroot(ns[-1]**9//2, 6)
    for n, m in zip(ns, ns[1:]):
        assert inv(m-1) < width(n)
        assert abs(2*m**6-n**9)*1024 < n**9
    risk = []
    for i in range(1, len(ns)+1):
        M, H, J, K = grids(D, ns[:i])
        assert J == D and K == 1
        if crowded(pair(ns[:i]), ns[i-1], H):
            risk.append(i)
        if i % 3 == 0:
            assert M == H == grids(D, ns[:i-1])[0]
    assert risk == [3, 6, 9]
    for i in (0, 3):
        x = grids(D, ns[:i])[0]**2*inv(ns[i])
        y = grids(D, ns[:i+3])[0]**2*inv(ns[i+3])
        assert abs(y-2*x) < F(1, 1024)
    print("paired triples: exact crowded indices", risk, "for nine roots")


def paired_residues():
    # Odd rates in (1,8); no restriction to 1 modulo 16 in this check.
    cases = 0
    for a, b, c in product(range(1, 8, 2), repeat=3):
        S = a*a+b*b+c*c
        for m in (3, 7):
            v = (a*b*c)**2-m
            assert v % 4 == 2 and S % 4 == 3
            assert (v//2) % 4 == ((1-m)//2) % 4
            for unit in (1, 3):
                r = S*unit*pow(v//2, -1, 4) % 4
                assert r*m % 4 != r
                cases += 1
    for a, b, c in product(range(1, 5), repeat=3):
        assert (a*a+b*b+c*c) % 5
        cases += 1
    print("paired odd-rate residue controls:", cases)


def intermediate():
    # True T(i), not a manufactured log schedule. Check the order jump
    # implication on all rational windows including primes of the seed.
    links = drops = 0
    for q in range(50, 191):
        rows = greedy(F(1, q), 9)
        ns = [n for n, _ in rows]
        for i, (_, r) in enumerate(rows):
            P = prod(ns[:i])
            M, H, _, K = grids(q, ns[:i])
            T = q*P*r
            assert T == F(K, q*q*(M//H))*(q*M*M*r)
            assert (q*q*(M//H)) % T.denominator == 0
            for j in range(i+1, min(i+5, len(ns))):
                B = prod(ns[i:j])
                T1 = q*P*B*rows[j][1]
                assert T1 == B*T-q*P*B*pair(ns[i:j])
                links += 1
                for p in (2, 3, 5, 7, 11, 13, 17, 19):
                    t = valuation(T.numerator, p)-valuation(T.denominator, p)
                    u = valuation(T1.numerator, p)-valuation(T1.denominator, p)
                    if u < t < 0:
                        e = max(valuation(n, p) for n in ns[i:j])
                        b = valuation(P, p)
                        assert 2*e > b+valuation(B, p) and e > b
                        drops += 1
    assert drops > 0
    print("intermediate links, strictly falling negative orders:", links, drops)


def powers():
    exps = [4]
    for _ in range(12):
        exps.append((3*exps[-1]+1)//2)
    ns = [1 << e for e in exps]
    for i in range(1, len(ns)-2):
        n, m = ns[i:i+2]
        M, H, _, _ = grids(1, ns[:i])
        assert M == ns[i-1] and m*m >= n**3
        t = n//M
        Z = M*M*(inv(n)+inv(m))
        assert Z < F(1, 2) and t*t*Z == 1+F(n*n, m*m)
    print("nested powers: ten exact two-root boundary controls")


def counts():
    Y = X = 320
    forward, backward = set(), set()
    total = 0
    for q in range(50, Y+1):
        for p in range(1, (q-1)//49+1):
            if gcd(p, q) > 1:
                continue
            total += 1
            x = r = F(p, q)
            while r and root(r) <= X:
                r -= inv(root(r))
            if not r:
                forward.add(x)

    def prepend(first, r):
        if r.denominator <= Y:
            backward.add(r)
        for n in range(8, first):
            if r >= width(n):
                break
            prepend(n, inv(n)+r)

    for n in range(8, X+1):
        prepend(n, inv(n))
    assert forward == backward and (total, len(forward)) == (629, 16)
    assert F(4, 9)*F(9, 4) == 1 and F(4, 3)*F(3, 2) == 2
    assert F(16, 81)*F(9, 4) == F(4, 9)
    assert (F(9, 4)-F(222, 100))*F(1, 3) == F(1, 100)
    print("capped enumeration: 16 of 629, forward = backward, X=Y=320")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    rational_controls()
    plateau()
    five()
    triples()
    paired_residues()
    intermediate()
    powers()
    counts()
    print("[EXACT COMPUTATION] R11-X PASS")
