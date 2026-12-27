# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""[EXACT COMPUTATION] Finite controls for R3-O. Run with python3 -B."""
import sys
from fractions import Fraction as F
from math import factorial, gcd, isqrt, lcm, prod

if not __debug__:
    raise SystemExit("Assertions are required; do not use -O.")
sys.dont_write_bytecode = True

FIELDS = (5, 11, 29, 41)
H = 9 * prod(FIELDS)


def crt(a, m, b, n):
    assert gcd(m, n) == 1
    return a % m + m * (((b - a % m) * pow(m, -1, n)) % n)


def odd(a, b):
    n = (b + a - 1) // a
    return n + 1 - n % 2


def exact(a, b, limit=24):
    """[EXACT COMPUTATION] Stop at the last positive cut; verify its subtraction."""
    aa, bb, nn, gg = [a], [b], [], []
    assert b > 3 * a > 0 and b % 2 and gcd(a, b) == 1
    while a != 1:
        assert len(nn) < limit
        n = odd(a, b)
        gap = a * n - b
        g = gcd(gap, b * n)
        assert g == gcd(gap, b * b)
        assert n >= 5 and (not nn or n > nn[-1])
        assert 0 < gap < 2 * a and gcd(a, gap) == 1
        old_a, old_b = a, b
        a, b = gap // g, b * n // g
        assert 2 * b * old_a ** 2 > a * old_b ** 2
        assert gcd(a, b) == 1 and b % 2
        aa.append(a)
        bb.append(b)
        nn.append(n)
        gg.append(g)
    assert odd(a, b) == b and (not nn or b > nn[-1]) and F(a, b) - F(1, b) == 0
    return aa, bb, nn, gg


def mask(aa, gg, seed, obs):
    """[EXACT COMPUTATION] Integer certificate, returning cuts/digits modulo obs."""
    assert len(aa) == len(gg) + 1 and seed > 3 * aa[0] and obs > 0
    m = 2 * prod(aa) * prod(gg) * obs
    b = seed % m
    cuts, digits = [b % obs], []
    for a, c, g in zip(aa, aa[1:], gg):
        assert b % 2 and gcd(a, b) == 1 and g % 2 and 0 < g * c < 2 * a
        n, rem = divmod(b + g * c, a)
        assert rem == 0 and n % 2 and (b * n) % g == 0
        assert m % (2 * a * g * obs) == 0
        m //= a * g
        b = (b * n // g) % m
        assert b % 2 and gcd(c, b) == 1
        cuts.append(b % obs)
        digits.append(n % obs)
    assert m == 2 * aa[-1] * obs
    return cuts, digits


def remove(x, y):
    """Strip the entire part of x supported on primes dividing y."""
    while (z := gcd(x, y)) > 1:
        x //= z
        y = z * z
    return x


def branch_costs(trace):
    """[EXACT COMPUTATION] Test (9) on all aligned blocks that occur."""
    aa, bb, _, gg = trace
    for u, a in enumerate(aa):
        if a != 26:
            continue
        marks = []
        for j in range(u, len(gg)-1, 2):
            if aa[j:j+3] != [26, 43, 26] or gg[j:j+2] != [1, 3]:
                break
            marks.append((bb[j+1] % 13, bb[j] % 43))
        for r in range(1, len(marks)):
            delta = bb[u+2*r] - bb[u]
            assert delta > 0
            for L in range(1, len(marks)-r+1):
                if marks[:L] != marks[r:r+L]:
                    break
                cost = 13 * 559 ** L
                assert delta % cost == 0
                if bb[u] % 9 == 0:
                    assert delta % (bb[u] ** 2 // 3 * cost) == 0


def audit(trace):
    """[EXACT COMPUTATION] All subintervals, not just the endpoints."""
    aa, bb, nn, gg = trace
    branch_costs(trace)
    m = len(gg)
    gaps = [g * a for g, a in zip(gg, aa[1:])]
    obs = 8 * H * 13 * 43
    modulus = 2 * prod(aa) * prod(gg)
    ref = [b % obs for b in bb], [n % obs for n in nn]
    for seed in (bb[0], bb[0] + modulus * obs):
        assert mask(aa, gg, seed, obs) == ref
    for u in range(m):
        a, B = aa[u], bb[u]
        A, G, common = [a], 1, B
        P = J = C = 1
        products = [1]
        D = remove(B, prod(gg[u:]))
        assert gcd(D, B // D) == 1
        for j in range(u, m):
            assert gcd(D, aa[j] * gaps[j] * nn[j]) == 1
            assert bb[j + 1] % D == 0
            G *= gg[j]
            P *= nn[j]
            products.append(P)
            J *= gaps[j]
            assert gcd(B, P) == gcd(B, G)
            C *= gcd(B * B // C, gg[j])
            assert C == gcd(B * B, J) == gcd(B * B, G)
            assert C * aa[j+1] < (a << (j+1-u))
            A.append(G * aa[j + 1])
            common = gcd(common, bb[j + 1])
            assert G % (B // common) ** 2 == 0
            assert A[-1] < (a << (j + 1 - u))
            assert (nn[j] * A[-2] - A[-1]) % B == 0
        for k in range(u, m):
            Q = L = 1
            S = F(0)
            V, cofactor_sum = 1, 0
            for j in range(k + 1, m):
                # [EXACT COMPUTATION] Pair of choices k,j; sum includes k,...,j-1.
                x, y = k - u, j - u
                cofactor_sum = cofactor_sum * nn[j-1] + V
                V *= nn[j-1]
                Q = lcm(Q, A[y])
                L = lcm(L, gaps[j - 1])
                S += F(aa[j - 1], gaps[j - 1])
                assert S > 0 and Q % S.denominator == L % S.denominator == 0
                dn = nn[j] - nn[k]
                det = A[x] * A[y + 1] - A[y] * A[x + 1]
                W, r = divmod(A[x] * A[y] * dn - det, B * B)
                assert r == 0 and W == products[x] ** 2 * cofactor_sum > 0
                mass = A[x] * A[y] * int(Q * S)
                assert (a * a * Q * W - mass) % B == 0
                t = j + 1 - u
                T = a << t
                assert mass < t * T ** (t + 3) and abs(det) < 2 * T * T
                if dn % (B ** 3) == 0 and B * B > 2 * T * T:
                    assert det == 0 and mass % B == 0
                if B > 2 * t * T ** (t + 3):
                    assert dn % (B ** 3)
                # [EXACT COMPUTATION] Clean unitary divisor, including its full powers.
                z = aa[k] * aa[j] * dn - aa[k] * gaps[j] + aa[j] * gaps[k]
                assert z % (D * D) == 0
                assert (a * a * L * (z // (D * D))
                        - aa[k] * aa[j] * (B // D) ** 2 * int(L * S)) % D == 0
                same = (aa[k], gaps[k]) == (aa[j], gaps[j])
                if same:
                    assert dn % (D * D) == 0
                    assert (dn % (D ** 3) == 0) == (int(L * S) % D == 0)
                if D > 2 * max(aa[k], aa[j]) ** 2:
                    assert (dn % D == 0) == same
                    assert (dn % (D * D) == 0) == same
    # [EXACT COMPUTATION] Bounded-window exceptional large powers, no factoring.
    cap = max(aa)
    for p in (3, 5, 7, 11, 13, 29, 41, 43, 53):
        v = p
        while v <= 2 * cap:
            v *= p
        assert sum(n % v == 0 for n in nn) <= 1
        for j, n in enumerate(nn):
            if p > 2 * cap and n % p == 0:
                assert bb[j] % p and all(b % p == 0 for b in bb[j + 1:])
                assert all(x % p for x in nn[j + 1:])


def cascades():
    for t in [exact(2, 15), exact(14, 183)]:
        audit(t)
        a, b, n, g = (v[0] for v in t)
        if a == 2:
            assert gcd(b ** 2, n) == 9 and gcd(b ** 2, g) == 3
        else:
            assert gcd(b ** 3, a*n-b) == 27 and gcd(b ** 3, g) == 9
    tests = [
        (395, 3719, [395,626,1033,1712,1117,2078,2587,5024,2927,1018,283,2,1],
         [1,1,1,3,1,1,1,3,5,7,25,1]),
        (157, 1137, [157,92,59,28,47,4,7,2,1], [3,3,3,1,15,1,3,3]),
        (3751, 71289, [3751,2494,757,464,163,46,11,2,1], [3,3,3,3,7,5,7,3]),
        (19636, 373095, [19636,13087,6274,731,452,157,58,31,2,1],
         [3,3,9,3,3,3,3,15,3])]
    for a, b, heads, fees in tests:
        tr = exact(a, b)
        assert tr[0] == heads and tr[3] == fees
        audit(tr)
    print("[EXACT COMPUTATION] Cascades: 13, 9, 9, 10 subtractions; last has 9 paid edges.")


def shadows():
    mod = 8 * 3 ** 4 * prod(FIELDS) * 13 * 43
    for a, b, cut in [(26, 22149592695, 6), (157, 1137, 7)]:
        orig = exact(a, b)
        audit(orig)
        aa, bb, nn, gg = orig
        B, t = bb[cut], aa[cut]
        assert t == 2
        L = 2 * mod * lcm(*bb[:cut+1])
        U, tail = 1, []
        for _ in range(t):
            h = 1 + L * U * U
            assert h % 2 and gcd(h, U * L) == 1
            tail.append(B * h * h)
            U *= h
        delta = F(t, B) - sum(F(1, n) for n in tail)
        y = F(a, b) - delta
        j = delta * U * U / mod
        assert 0 < y < F(a, b) and 0 < delta < F(2, cut + 2)
        assert U > 1 and U % mod == 1 and j.denominator == 1 and gcd(int(j), U) == 1
        tr = exact(y.numerator, y.denominator)
        audit(tr)
        cc, dd, ns, gs = tr
        assert ns + [dd[-1]] == nn[:cut] + tail and gs[:cut] == gg[:cut]
        for i in range(cut + 1):
            assert F(aa[i], bb[i]) - F(cc[i], dd[i]) == delta
            assert dd[i] == bb[i] * U * U and (dd[i] - bb[i]) % mod == 0
            assert (cc[i] - aa[i]) % mod == 0
        assert cc[0] != aa[0] and len(cc) == cut + t
    print("[EXACT COMPUTATION] Shadows: Shift, Match, Tracks, EndAt at cuts 6 and 7.")


def towers():
    for m in (1, 2, 5, 9):
        ns = [9 ** (1 << j) for j in range(m + 1)]
        x = sum(F(1, n) for n in ns)
        tr = exact(x.numerator, x.denominator)
        audit(tr)
        aa, bb, nn, gg = tr
        assert nn + [bb[-1]] == ns and nn == gg and bb == [ns[-1]] * (m + 1)
        assert aa[-1] == 1 and aa[0] > ns[-1] // 9
    print("[EXACT COMPUTATION] One-base squaring towers: m=1,2,5,9.")


def forced():
    Q = 26 * 26 * 129
    expected = [[5,2,1], [11,5,3,2,1], [29,11,6,5,4,3,2,1],
                [41,16,12,9,6,5,4,3,2,1]]
    for p, sizes in zip(FIELDS, expected):
        X = set(range(p))
        for size in sizes:
            assert len(X) == size
            X = {z * (z + 2028) * pow(Q, -1, p) % p for z in (x*(x+43) for x in X)}
        assert X == {0}
    assert all((lambda y: y*(y+1) % 3)(x*(x+1) % 3) == 0 for x in range(3))
    assert H == 588555 and H * H == 346396988025
    for minimum, first in [(3, 37), (H // 3, 53)]:
        assert next(t for t in range(1, 60)
                    if (26 << t) > H * H * minimum * (1 if t % 2 else 2)) == first
    print("[EXACT COMPUTATION] Index 5 absorption: 2,4,7,9 turns; necessary delays 37/53.")


def pturn(x, p, M):
    """[EXACT COMPUTATION] Return F(x) modulo M from x modulo p*M."""
    if p == 13:
        assert (x + 43) % 13 == 0
        y = x * ((x + 43) // 13) * pow(2, -1, M) % M
        return y * (y + 78) * pow(129, -1, M) % M, y % 13
    assert p == 43
    y = x * (x + 43) * pow(26, -1, p * M) % (p * M)
    assert (y + 78) % 43 == 0
    return y * ((y + 78) // 43) * pow(3, -1, M) % M, y % 43


def local_lift(p, K, stop, flip=False):
    start = 9 if p == 13 else (6 if flip else 37)
    x = start
    M = p
    for j in range(K):
        final = stop and j + 1 == K
        dest = (10 if p == 13 else 1) if final else start
        mark = 4 if final else (11 if flip else 2)
        xs = []
        for d in range(p):
            v, m = x + d * M, M
            for _ in range(j + 1):
                v, y = pturn(v, p, m)
                m //= p
            if v == dest and (p != 13 or y == mark):
                xs.append(x + d * M)
        x, = xs
        M *= p
    if not stop:
        assert pturn(x, p, M // p)[0] == x % (M // p)
    return x


def index_seed(K, flip=False):
    b, M = 27, 36
    for p in (13, 43):
        x, y = local_lift(p, K, True, flip), local_lift(p, K, False, flip)
        assert (x - y) % (p ** K) == 0 and x != y
        P = p ** (K + 1)
        b = crt(b, M, x, P)
        M *= P
    return b if b > 130 else b + M


def five(K, stop):
    return [26, 43] * K + [26] + ([1] if stop else []), [1, 3] * K + ([3] if stop else [])


def norm_profile(seed, K):
    """[EXACT COMPUTATION] Rational external coordinate; not a greedy orbit past cut 2K."""
    orig = exact(26, seed)
    audit(orig)
    aa, bb, nn, gg = orig
    assert (aa, gg) == five(K, True)
    z = F(seed)
    private = remove(seed, 3)
    for j in range(2 * K + 5):
        a, gap, g, c = (26, 43, 1, 13) if j % 2 == 0 else (43, 78, 3, 43)
        q = (z + gap) / a
        B, E, N = z.numerator, z.denominator, q.numerator
        assert q.denominator == E * (1 if j < 2*K else c)
        assert gcd(B * N, 2 * 13 * 43) == 1 and B % 9 == 0
        assert N % g == 0 and gcd(N // g, 3 * private) == 1
        private *= N // g
        assert gcd(a * N - B, B * N) == g and gcd(a, B) == 1
        if j < 2 * K:
            assert E == 1 and B == bb[j] and N == nn[j] == odd(a, B)
        else:
            assert a * N == c * (B + gap * E) and a * N - B > 2 * a
            assert B < 2 * N and N < 2 * B
            if j == 2 * K:
                assert B == bb[j] and (B % 13, B % 43) == (10, 1)
                assert odd(a, B) == (B + 3) // 26
        z *= q / g
        assert z.numerator == B * N // g


def index_tests():
    alt = exact(26, index_seed(5, flip=True))
    assert (alt[0], alt[3]) == five(5, True)
    assert all((alt[1][i+1] % 13, alt[1][i] % 43) == (11, 6)
               for i in range(0, 8, 2))
    branch_costs(alt)
    D = 5 ** 60
    b = crt(index_seed(3), 36 * (13 * 43) ** 4, D, 5 * D)
    tr = exact(26, b)
    assert (tr[0], tr[3]) == five(3, True)
    audit(tr)
    dn = tr[2][2] - tr[2][0]
    assert dn % (D * D) == 0 and dn % (5 * D * D) != 0
    assert F(26, 43) + F(43, 78) == F(3877, 3354)
    for K in (1, 2, 3, 9, 32, 64):
        seed = index_seed(K)
        assert (seed * seed + 86 * seed + 3877) % (13 * 559 ** K) == 0
        if K <= 3:
            assert seed == (3855159, 1113371775, 1279823121495)[K-1]
            norm_profile(seed, K)
        aa, gg = five(K, True)
        obs = H * 13 * 43
        bs, _ = mask(aa, gg, seed, obs)
        assert (bs[-2] % 13, bs[-2] % 43, bs[-2] % 9) == (10, 1, 0)
        if K >= 9:
            assert bs[-2] % H == 0 and (13 * 43 - 43) % 5 != 0
        if K == 9:
            assert seed == 105159082494399505107392401047
        # [EXACT COMPUTATION] Same good-place data, actual longer integer prefix.
        aa2, gg2 = five(K + 2, True)
        R = 4 * H ** 3 * 17 ** 3
        M0 = R * 6 ** K  # [EXACT COMPUTATION] Keep precision at 2 and 3.
        B0 = seed % M0
        for p in (13, 43):
            T = p ** (K + 3)
            B0 = crt(B0, M0, local_lift(p, K + 2, True), T)
            M0 *= T
        B0 += M0
        cuts, digits = mask(aa2, gg2, B0, R)
        assert (cuts[:2*K+1], digits[:2*K]) == mask(*five(K, False), seed, R)
        assert cuts[2*K] % 9 == 0
        # [EXACT COMPUTATION] Rational ghost's first projected digit is (B+43)/2.
        X = cuts[2*K]
        assert X % 4 == 3 and (26 * digits[2*K] - X - 43) % R == 0
        if K >= 9:
            assert (26 * ((X + 43) // 2) - X - 43) % 5 == 1
    print("[EXACT COMPUTATION] Index 5: K=1,2,3,9,32,64 stops and longer siblings; finite content checks K=1,2,3; square lag v5=120.")


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def ramp(p):
    return list(range(2, p)) + [1], [1] * (p - 3) + [p]


def ramp_tests():
    # [EXACT COMPUTATION] First acquisition at head h, payment at head p-1.
    for p, h, r in [(11,4,3), (13,3,3), (19,12,4), (101,46,14)]:
        assert prime(p)
        seed = crt(-1, 2 * factorial(p-1), r, p)
        aa, gg = ramp(p)
        cuts, digits = mask(aa, gg, seed, p)
        assert [j+2 for j, n in enumerate(digits) if n == 0] == [h, p-1]
        assert all(cuts[:h-1]) and not any(cuts[h-1:])
        if p <= 13:
            tr = exact(2, seed)
            assert (tr[0], tr[3]) == (aa, gg)
            audit(tr)
    # [EXACT COMPUTATION] A common huge private prime power, different terminal heights.
    D = 53 ** 512
    for p in (11, 47):
        m = 2 * factorial(p-1)
        x = crt(-1, m, -3, p)
        b = crt(x, m * p, 2 * D - 3, 53 * D)
        bs, ns = mask(*ramp(p), b, 53 * D * p)
        n = odd(2, b)
        assert n % (53 * D) == D and n % p == 0 and n ** 9 < D ** 10
        assert b % 53 and all(x % 53 for x in ns[1:]) and all(x % D == 0 for x in bs[1:])
        assert ns[-1] % p == 0 and all(t % p for t in ns[1:-1])
    print("[EXACT COMPUTATION] Paid ramps: p=11,13,19,101; 11/47 siblings share 53^512.")


def tagged_splice():
    # [EXACT COMPUTATION] Choose two distinct tags for each of six birth slots.
    prefix, fees = five(3, False)
    used, pairs = set(), []
    x, R = 0, 1
    for slot in range(6):
        for _ in range(2):
            for p in range(47, 5000):
                if p in used or not prime(p):
                    continue
                roots = []
                for b in range(1, p):
                    z = b
                    for i in range(slot + 1):
                        a, g, c = prefix[i], fees[i], prefix[i+1]
                        n = (z + g*c) * pow(a, -1, p) % p
                        z = z * n * pow(g, -1, p) % p
                    if n == 0:
                        roots.append(b)
                        break
                if roots:
                    break
            assert roots and p not in used
            used.add(p)
            pairs.append((slot, p))
            x, R = crt(x, R, roots[0], p), R * p
    for K in (3, 10):
        a, g = five(K, True)
        M = 2 * prod(a) * prod(g)
        b = crt(index_seed(K), M, x, R)
        bs, ns = mask(a, g, b, R)
        for slot, p in pairs:
            assert [i for i, n in enumerate(ns) if n % p == 0] == [slot]
            assert all(b0 % p for b0 in bs[:slot+1]) and all(b0 % p == 0 for b0 in bs[slot+1:])
    print("[EXACT COMPUTATION] Twelve synchronized tags on two continuations:", pairs)


def main():
    forced()
    index_tests()
    cascades()
    shadows()
    towers()
    ramp_tests()
    tagged_splice()
    print("[EXACT COMPUTATION] R3-O finite checks passed.")


if __name__ == "__main__":
    main()

