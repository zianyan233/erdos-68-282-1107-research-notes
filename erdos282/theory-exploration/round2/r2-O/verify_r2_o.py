# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""[EXACT COMPUTATION] R2-O finite checks. Run with python3 -B, without -O."""
from fractions import Fraction as R
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("assertions required")


def val(n, p):
    assert n > 0 and p > 1
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


def lcm(a, b):
    return a // gcd(a, b) * b


def replay(x, count, square=False):
    # All examples have fresh unconstrained minima, including the upper-window 1.
    states, digits, fees = [x], [], []
    for _ in range(count):
        assert x > 0
        a, b = x.numerator, x.denominator
        if square:
            d = isqrt((b - 1) // a) + 1
            n = d*d
            assert (d-1)**2*a < b <= n*a
        else:
            d = n = ((b-1)//a + 1) | 1
            assert b % 2 and (n-2)*a < b <= n*a
        assert not digits or d > digits[-1]
        digits.append(d)
        y = x - R(1, n)
        g = gcd(a*n-b, b*n)
        assert (a*n-b, b*n) == (g*y.numerator, g*y.denominator)
        assert b*n % y.denominator == 0 and lcm(b, n) % y.denominator == 0
        if not square and y:
            assert g % 2 and 0 < g*y.numerator < 2*a
            assert n*n % g == 0
        fees.append(g)
        states.append(y)
        x = y
    return states, digits, fees


def strip(n, bad):
    while True:
        d = gcd(n, bad)
        if d == 1:
            return n
        n //= d


def inventory(trace):
    states, choices, fees = trace
    assert states[-1] > 0
    B = [x.denominator for x in states]
    A = [x.numerator for x in states]
    src = [B[0]] + choices
    m = len(choices)
    G = prod(fees)
    assert prod(src) == G*B[-1] and G*A[-1] < (A[0] << m)
    # Assign each final prime power to the last source covering its full exponent.
    left = B[-1]
    chunks = [1]*len(src)
    for i in reversed(range(len(src))):
        chunks[i] = strip(left, left//gcd(left, src[i]))
        left //= chunks[i]
        assert src[i] % chunks[i] == 0 and gcd(left, chunks[i]) == 1
        assert all(b % chunks[i] == 0 for b in B[i:])
        assert all(gcd(a, chunks[i]) == 1 for a in A[i:])
    assert left == 1 and prod(chunks) == B[-1]
    assert G % prod(s for s, d in zip(src, chunks) if d == 1) == 0
    assert sum(d > 1 for d in chunks[1:]) >= sum(n > G for n in choices)
    if choices[0] >= 5:
        assert all(2*y > x*(x-2) and 4*y > x*x
                   for x, y in zip(choices, choices[1:]))
    assert prod(s//d for s, d in zip(src, chunks)) == G
    for i in range(1, m):
        u, v, w = A[i-1:i+2]
        g, h = fees[i-1:i+1]
        assert u*choices[i-1]**2 + g*h*w == g*v*(choices[i-1]+choices[i])
        D = (g*v)**2 - 4*u*g*h*w
        assert ((2*B[i-1]+g*v)**2-D) % choices[i] == 0
    for i in range(m):
        common = B[i]
        for j in range(i+1, m+1):
            common = gcd(common, B[j])
            assert prod(fees[i:j]) % (B[i]//common)**2 == 0
    # Small cancellation products suffice even for large digits.
    r, primes = G, []
    for p in range(3, isqrt(G)+1, 2):
        if r % p == 0:
            primes.append(p)
            r = strip(r, p)
    if r > 1:
        primes.append(r)
    for Y in (1, 5, 17):
        small = [p for p in range(3, Y+1, 2)
                 if all(p % j for j in range(2, isqrt(p)+1))]
        forbidden = sorted(set(primes+small))
        owners = set()
        for p in forbidden:
            k = max(range(m+1), key=lambda i: val(src[i], p))
            if src[k] % p == 0:
                owners.add(k)
        core = [strip(s, G*prod(small)) for s in src]
        loss = prod(s//d for i, (s, d) in enumerate(zip(src, core)) if i not in owners)
        assert G % loss == 0
        assert len(owners) <= len(small) + sum(p > Y for p in primes)
        for i, d in enumerate(core):
            assert gcd(d, prod(src[:i]+src[i+1:])) == 1
            assert all(b % d == 0 for b in B[i:])
    return chunks


def local_valuations():
    # Exhaust finite levels, including ties, partial erasures and overbids.
    for p in (3, 5, 7):
        for e in range(5):
            for f in range(5):
                for a in (1, 2, 4):
                    for u in (1, 2, 4, 8, 16):
                        b, n = p**e, p**f*u
                        z = a*n-b
                        g = gcd(z, b*n)
                        t = val(b*n//g, p)
                        assert t <= max(e, f)
                        if e != f:
                            assert t == max(e, f)
                        assert val(g, p) >= 2*max(e-t, 0)
                        if e == 0 or f == 0:
                            assert g % p
                        if e and f:
                            assert g % p == 0


Q = 26**2*129
def poly(b):
    t = b*(b+43)
    return t*(t+2028)


def start(turns):
    system = [(3, 4), (0, 9)]
    for p, x, z, slope in [(13, 113, 13, 7), (43, 123, 1, 41)]:
        m = p*p
        assert (poly(x)-Q*x) % (z*m) == 0
        derivative = (2*x+43)*(2*x*(x+43)+2028)-Q
        assert derivative % z == 0 and derivative//z % p == slope
        for _ in range(turns-1):
            lifts = [t for t in range(x, x+p*m, m)
                     if (poly(t)-Q*t) % (p*m*z) == 0]
            assert len(lifts) == 1
            x, = lifts
            m *= p
        system.append((x, m))
    M = prod(m for _, m in system)
    b = sum(x*(M//m)*pow(M//m, -1, m) for x, m in system) % M
    assert b > 26*5 and all(b % m == x for x, m in system)
    return b


def compressed(turns):
    # [EXACT COMPUTATION] Track literal divisions, losing precision at each edge.
    b = start(turns)
    mod = (26*129)**turns * (4*9*13*43*5*11*29*41)
    x = b % mod
    for j in range(turns):
        for a, c, g in [(26, 43, 1), (43, 26, 3)]:
            assert mod % (2*a*g*c) == 0
            assert x % 2 and gcd(a, x) == 1 and 0 < g*c < 2*a
            assert (x+g*c) % (2*a) == a
            n = (x+g*c)//a
            assert x*n % g == 0
            mod //= a*g
            x = x*n//g % mod
            assert gcd(c, x) == 1 and x % 2
        assert x % 9 == 0
        for p, depth in [(5, 2), (11, 4), (29, 7), (41, 9)]:
            if j+1 >= depth:
                assert x % p == 0
    return b


def index5():
    assert (pow(3, 21, 43), pow(-3, 21, 43), pow(3, 6, 13)) == (42, 1, 1)
    assert [j for j in range(43) if (j*j+3) % 43 == 0] == [13, 30]
    assert [j for j in range(13) if (j*j+3) % 13 == 0] == [6, 7]
    assert -3 % 4 == 1
    assert 78**2-4*43*3*43 == -16104
    assert 43**2-4*26*3*26 == -6263
    assert all((b+43) % 4 == 2 for b in (3, 7, 11, 15))
    assert all((y*(y+78)*pow(129, -1, 4)) % 4 == 3 for y in (1, 3))
    for z in (13, 43):
        b = 113 if z == 13 else 123
        y = (b*(b+43)//13 * pow(2, -1, 13) % 13 if z == 13
             else b*(b+43)*pow(26, -1, 43**2) % (43**2))
        if z == 13:
            assert (b+43) % 13 == 0 and y == 2
            assert y*(y+78)*pow(129, -1, 13) % 13 == b % 13
        else:
            assert y % 43 == 8 and (y+78) % 43 == 0
            assert y*((y+78)//43)*pow(3, -1, 43) % 43 == b % 43
    assert [(x*(x+1)) % 3 for x in range(3)] == [0, 2, 0]
    for x in range(27):
        y = x*(3*x+43)*pow(26, -1, 27) % 27
        assert (y*(y+26)*pow(43, -1, 27)-x*(x+1)) % 3 == 0
    sizes = {5:[5, 2, 1], 11:[11, 5, 3, 2, 1],
             29:[29, 11, 6, 5, 4, 3, 2, 1],
             41:[41, 16, 12, 9, 6, 5, 4, 3, 2, 1]}
    for p, expected in sizes.items():
        assert all(p % j for j in range(2, isqrt(p)+1))
        S = set(range(p))
        actual = [p]
        for _ in expected[1:]:
            S = {poly(x)*pow(Q, -1, p) % p for x in S}
            actual.append(len(S))
        assert S == {0} and actual == expected
    for p in [3]+list(sizes):
        assert 3877 % p
        for e in (1, 2, 3):
            for u in (1, 2):
                z = u*p**e
                mod = p**(2*e+5)
                x = z
                for h in range(1, 2*p+1):
                    if p == 3:
                        y = x*(3*x+43)*pow(26, -1, mod) % mod
                        x = y*(y+26)*pow(43, -1, mod) % mod
                    else:
                        x = poly(x)*pow(Q, -1, mod) % mod
                    assert val((x-z) % mod, p) == 2*e+val(h, p)
    H = 9*prod(sizes)
    assert H == 588555 and H*H == 346396988025
    assert (H*H//26).bit_length() == 34
    assert (H*H*3*prod(sizes)//26).bit_length() == 52
    b = compressed(5)
    assert b == 798826915100096307
    t = replay(R(26, b), 13)
    assert [x.numerator for x in t[0]] == [26, 43]*6 + [26, 23]
    assert t[2] == [1, 3]*6 + [1]
    inventory(replay(R(26, b), 8))
    for i in range(6):
        x, y = (s.denominator for s in t[0][2*i:2*i+3:2])
        assert poly(x) == Q*y and y % x == 0
        assert prod(t[2][:2*i+2]) == 3**(i+1)
        assert val(y, 3) == val(x, 3) >= 2
        assert gcd(y//x, x) == 1
    assert compressed(9) == 2124490080715827776682046299
    compressed(32)
    print("[EXACT COMPUTATION] index 5: 6 full turns then 23; 9/32-turn division replays; absorption and return tests OK")


def odd_runs():
    tests = [(395, 3719, [395,626,1033,1712,1117,2078,2587,5024,2927,1018,283,2,1],
              [1,1,1,3,1,1,1,3,5,7,25,1]),
             (157, 1137, [157,92,59,28,47,4,7,2,1], [3,3,3,1,15,1,3,3])]
    for a, b, A, G in tests:
        t = replay(R(a, b), len(A))
        assert [x.numerator for x in t[0]] == A+[0] and t[2][:-1] == G
        inventory(replay(R(a, b), len(G)))
    for b in range(7, 100, 2):
        for a in range(1, b//5+1):
            if gcd(a, b) != 1:
                continue
            k = 0
            while k < 6:
                t = replay(R(a, b), k+1)
                if not t[0][-1]:
                    break
                inventory(t)
                k += 1
    print("[EXACT COMPUTATION] adaptive odd seeds: stopped at 13 and 9; inventory checks OK")


def debts(t):
    states, roots, _ = t
    E = [val(x.denominator, 3) for x in states]
    H = [2*val(n, 3) for n in roots]
    for x, n, e, h, f in zip(states, roots, E, H, E[1:]):
        if e != h:
            assert f == max(e, h)
        elif e:
            u = x.numerator*pow(x.denominator//3**e, -1, 3) % 3
            assert (f < e) == (u == 1)
            w = x.numerator*(n//3**(e//2))**2-x.denominator//3**e
            assert f == (max(0, e-val(abs(w), 3)) if w else 0)
    return E, H


def square_runs():
    for a, b, E, H in [
        (73, 1089, [2,2,1,1,2,2,1,1,4,4,4,2,2,0,4,4,4,4,4,4,4],
         [0,2,0,2,2,2,0,4,0,4,4,0,2,4,0,0,0,0,0,0]),
        (109, 1182, [1,1,2,2,4,6,6,6,6,6,6,8,10,10,10,10,10,10,10,10,10],
         [0,2,0,4,6,0,0,0,0,2,8,10,0,2,0,2,0,0,0,6])]:
        x = R(a, b)
        assert 0 < x < R(1, 2)
        t = replay(x, 20, True)
        assert t[0][-1] > 0 and debts(t) == (E, H)
        if a == 109:
            assert sum(h > e for h, e in zip(H, E)) == 5
        s = replay(1+x, 21, True)
        assert s[1] == [1]+t[1] and s[0][1:] == t[0]
        if a == 73:
            assert t[1][:6] == [4,15,106,1371,223869,153797703]
            assert all(t[0][i].denominator % (7*11*23) == 0 for i in (13, 14))
    print("[EXACT COMPUTATION] square seeds: 20 positive steps in both tails; 3-debt 2 -> 0 -> 4 at steps 13-14")


def tower():
    # [EXACT COMPUTATION] First three blocks of the stripped-height construction.
    roots = [2**128, 2**224+1]
    M = prod(roots)
    assert gcd(*roots) == 1 and M % 3 and roots[1]**2 > 4*roots[0]**3
    history = [M]
    for i in range(1, 10):
        e = (i+2)//3
        k, mod = 3**e, 3**(2*e)
        residue = 1
        if i % 3 == 0:
            residue = min(j for j in range(1, mod) if (2*j*j+1) % mod == 0)
        u = (M-1)//k
        u -= (u-residue) % mod
        while gcd(u, M) != 1:
            u -= mod
        n = k*u
        assert M >= 2**(64*(i+1))
        assert isqrt(M) > 4**6*(i+2)*3**(3*e)*2
        assert (i+1)*M < (i+2)*n and n < M
        assert n*n > 4*roots[-1]**3
        assert n > roots[-1]
        roots.append(n)
        M *= u
        history.append(M)
    # Integer tail sums with a common denominator avoid large Fraction normalizations.
    L = 1
    for n in roots:
        L = lcm(L, n)
    W = L*L
    suffix = [0]
    for n in reversed(roots):
        r = (L//n)**2+suffix[-1]
        assert (n-1)**2*r < W <= n*n*r
        suffix.append(r)
    suffix.reverse()
    assert 2*suffix[0] < W
    assert [max(0, val(W, 3)-val(t, 3)) if t else 0 for t in suffix] == [0,0,0,2,2,0,4,4,0,6,6,0]
    L = 1
    for j, n in enumerate(roots, 1):
        L = lcm(L, n)
        if j >= 2 and (j-2) % 3 == 0:
            i = j-2
            assert L == history[i]*3**(i//3)
            assert ((suffix[0]-suffix[j])*history[i]**2) % W == 0
            assert W//gcd(W, suffix[0]-suffix[j]) == history[i]**2
            if j < len(roots):
                assert W < history[i]**2*suffix[j]
    print("[EXACT COMPUTATION] tower: two anchors and three debt triples, exact terminal truncation OK")


def shadow(x, count, square, m):
    t = replay(x, count, square)
    states, digits, fees = t
    B = states[-1].denominator
    length = states[-1].numerator
    assert length in (1, 2) and (not square or isqrt(B)**2 == B)
    base = 2*m*B
    for r in states:
        base = lcm(base, 2*m*r.denominator)
    U, tail, extra = 1, R(0), []
    for _ in range(length):
        h = 1+base*U*U
        assert gcd(h, U) == 1 and h % (2*m) == 1
        tail += R(1, B*h*h)
        extra.append(isqrt(B)*h if square else B*h*h)
        U *= h
    delta = states[-1]-tail
    y = x-delta
    w = replay(y, count+length, square)
    assert 0 < y < x and w[0][-1] == 0 and w[1] == digits+extra
    assert w[2][:count] == fees
    assert U % (2*m) == 1 and U > 1
    j = delta*U**2/m
    assert j.denominator == 1 and gcd(j.numerator, U) == 1
    for a, b in zip(states, w[0]):
        assert a-b == delta and b > 0
        assert (b.numerator-a.numerator) % m == 0
        assert b.denominator == U*U*a.denominator
        assert (b.denominator-a.denominator) % m == 0
    if not square:
        inventory(t)
        inventory((w[0][:count+1], digits, fees))
        assert w[0][0].numerator != x.numerator
    else:
        assert debts(t)[0] == debts(w)[0][:count+1]
        assert debts(w)[0] == [1,2,2,0,4,4,0]
    return t


def shadows():
    m = 8*3**4*5*11*13*29*41*43
    t = shadow(R(26, 22149592695), 6, False, m)
    assert [r.numerator for r in t[0]] == [26,43,26,43,26,43,2]
    assert t[2] == [1,3,1,3,1,39]
    shadow(R(157, 1137), 7, False, m)
    roots = [6, 15, 51, 333, 5013, 360351]
    x = sum(R(1, d*d) for d in roots)
    assert x < R(1, 2)
    t = replay(x, 6, True)
    assert t[1] == roots and t[0][-1] == 0
    assert debts(t)[0] == [1,2,2,0,4,4,0]
    shadow(x, 5, True, m)
    print("[EXACT COMPUTATION] square-multiplier shadows: 6+2, 7+2 odd; 5+1 square; congruences and stops OK")


if __name__ == "__main__":
    local_valuations()
    index5()
    odd_runs()
    square_runs()
    tower()
    shadows()
