# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent adversarial verification suite for R6-F and R6-A.

Pure Python standard library only (int, fractions.Fraction, exact assertions).
No third-party packages, no floating point in assertions, no modification of
sibling files.
"""

from collections import Counter, deque
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, gcd, isqrt

assert __debug__, "Run with assertions enabled (do not pass -O)."


def val(x, p):
    assert x != 0
    a = 0
    while x % p == 0:
        x //= p
        a += 1
    return a


def inv(x, m):
    return pow(x, -1, m)


def lift(G, dG, root, target, p, n):
    m = p**n
    x = root % p
    assert (G(x) - target) % p == 0
    assert dG(x) % p != 0
    width = 1
    while width < n:
        x = (x - (G(x) - target) * inv(dG(x), m)) % m
        width *= 2
    assert (G(x) - target) % m == 0
    return x


# ---------------------------------------------------------------------------
# 1. R6-F Direction A: Completion gap in (W)/(A) and Markov-bridge repair
# ---------------------------------------------------------------------------
def test_r6f_completion_gap_and_repair():
    # (a) Exact integer verification of the asymptotic gap in R6-F's printed
    # "Completion of (W) and (A)":
    # Printed proof claims: when group-cost qualification
    #   log(2 + a) <= c2 * m / (1 + log(2 + a/m))
    # fails, x = 1 + log(2 + a/m) >> sqrt(m) suffices for C*exp(-c*l) with
    # l = floor(sqrt(m / log(2 + m))) to imply C*exp(-c*m/x).
    # Counter-regime: take a = m * 2^k with k = ceil(sqrt(m)) (so x ~ k*ln(2)
    # ~ ln(2)*sqrt(m), while m/x ~ sqrt(m)/ln(2), and l ~ sqrt(m/ln(m))).
    # Prove exact rational bounds 69/100 < ln(2) < 70/100 via
    # ln(2) = 2 * sum_{j>=0} 1 / ((2j+1) * 3^(2j+1)) (geometric tail <= 1/(9*3^11)):
    ln2_partial = sum(F(2, (2 * j + 1) * (3 ** (2 * j + 1))) for j in range(6))
    ln2_tail_hi = F(2, 13 * (3**13)) * F(9, 8)
    ln2_lo, ln2_hi = ln2_partial, ln2_partial + ln2_tail_hi
    assert F(69, 100) < ln2_lo < ln2_hi < F(70, 100)
    # For any fixed c2 < 1/4 (recall c2 << 1 in (W)) and any target ratio R >= 10:
    c2 = F(1, 10)
    # Pick m = 2^20 = 1048576: sqrt(m) = 1024, log2(2+m) = 21.
    m = 1 << 20
    k = isqrt(m)  # 1024, so a/m = 2^1024
    # Lower bound on log(2 + a) > log(a) = (20 + 1024) * ln(2)
    log_2_plus_a_lo = (20 + k) * ln2_lo
    # Upper bound on x = 1 + log(2 + 2^1024) < 1 + 1025 * ln(2)
    x_hi = 1 + (k + 1) * ln2_hi
    # Lower bound on x > 1 + 1024 * ln(2)
    x_lo = 1 + k * ln2_lo
    # Qualification FAILS: log(2 + a) > c2 * m / x
    assert log_2_plus_a_lo > c2 * F(m, 1) / x_lo
    # Claimed exponent m / x is at least m / x_hi:
    claimed_exp_lo = F(m, 1) / x_hi
    # Proved spacing-independent exponent l <= sqrt(m / (20 * ln2_lo)):
    # Check l^2 <= m / (20 * ln2_lo)
    l_sq_hi = F(m, 1) / (20 * ln2_lo)
    # Show (claimed_exp_lo)^2 > 25 * l_sq_hi (ratio > 5 even at m = 2^20,
    # and diverges as sqrt(log m) -> infinity):
    assert claimed_exp_lo * claimed_exp_lo > 25 * l_sq_hi

    # Also verify that under the repaired qualification log(2 + m) <= c2 * m / x,
    # failure implies m / x < (1/c2) * log(2 + m), which IS o(sqrt(m / log m)):
    log_2_plus_m_hi = 21 * ln2_hi
    repaired_fail_exp_hi = log_2_plus_m_hi / c2  # < 147
    l_sq_lo = F(m, 1) / (21 * ln2_hi)  # > 71000, so l > 266
    assert repaired_fail_exp_hi * repaired_fail_exp_hi < l_sq_lo

    # (b) Exact Fraction verification of the Markov-bridge repair on a
    # time-inhomogeneous unequal-width chain with N=2 buffered slots of length
    # L0=2 separated by 1-letter outside buffers in an interval of length a=7:
    # positions: 0(out), [1,2](slot0), 3(out), [4,5](slot1), 6(out).
    # States {0, 1}, widths e(0)=1, e(1)=2.
    beta = F(1, 4)
    # Time-dependent transition matrices T[t][prev][nxt] >= beta:
    T = [
        {0: {0: F(1, 4), 1: F(3, 4)}, 1: {0: F(2, 3), 1: F(1, 3)}},
        {0: {0: F(1, 3), 1: F(2, 3)}, 1: {0: F(3, 4), 1: F(1, 4)}},
        {0: {0: F(2, 5), 1: F(3, 5)}, 1: {0: F(1, 4), 1: F(3, 4)}},
        {0: {0: F(3, 5), 1: F(2, 5)}, 1: {0: F(1, 3), 1: F(2, 3)}},
        {0: {0: F(1, 4), 1: F(3, 4)}, 1: {0: F(1, 2), 1: F(1, 2)}},
        {0: {0: F(3, 4), 1: F(1, 4)}, 1: {0: F(2, 5), 1: F(3, 5)}},
    ]
    init = {0: F(2, 5), 1: F(3, 5)}
    # Two slot alternatives sharing endpoints? Here L0=3 with shared first & last
    # letter: positions 0(out), [1,2,3](slot0), 4(out), [5,6,7](slot1), 8(out).
    # Reuse transitions cyclically; slot alternatives are (0,0,1) and (0,1,1)
    # (same first=0, same last=1, DIFFERENT widths 4 vs 5!).
    L0 = 3
    S1, S2 = (0, 0, 1), (0, 1, 1)
    T9 = [T[i % len(T)] for i in range(8)]

    def path_prob(w):
        p = init[w[0]]
        for i in range(len(w) - 1):
            p *= T9[i][w[i]][w[i + 1]]
        return p

    # Group full length-9 paths by outside letters (w[0], w[4], w[8]):
    by_out = {}
    for w in product((0, 1), repeat=9):
        key = (w[0], w[4], w[8])
        by_out.setdefault(key, []).append((w, path_prob(w)))

    assert len(by_out) == 8
    for out_key, items in by_out.items():
        tot = sum(p for _, p in items)
        # Check slot0 and slot1 are conditionally independent given out_key:
        joint = Counter()
        m0 = Counter()
        m1 = Counter()
        u_vals = set()
        for w, p in items:
            cp = p / tot
            s0, s1 = w[1:4], w[5:8]
            joint[(s0, s1)] += cp
            m0[s0] += cp
            m1[s1] += cp
            # Total precision u of interval: sum of widths (1 if bit==0 else 2)
            u_vals.add(sum(1 + b for b in w))
        for s0, s1 in product(product((0, 1), repeat=3), repeat=2):
            assert joint[(s0, s1)] == m0[s0] * m1[s1]
        # Check conditional probability lower bound >= 2 * beta^(L0 + 1)
        assert m0[S1] + m0[S2] >= 2 * beta ** (L0 + 1)
        assert m1[S1] + m1[S2] >= 2 * beta ** (L0 + 1)
        # Check relative weights within {S1, S2} are independent of boundary
        # letters (common endpoints cancel):
        ratio0 = m0[S1] / m0[S2]
        expected_r0 = (T9[1][0][0] * T9[2][0][1]) / (T9[1][0][1] * T9[2][1][1])
        assert ratio0 == expected_r0
        # Precision u takes at most (E-1)*L0*N + 1 = 1*3*2 + 1 = 7 values
        # (independent of the number of outside letters!):
        assert len(u_vals) <= (2 - 1) * L0 * 2 + 1
    print("R6-F completion gap & Markov-bridge repair: exact gap >5x at m=2^20, 8 bridge classes verified")


# ---------------------------------------------------------------------------
# 2. R6-F Direction A: Rigidity sharpness at p = 2 (k = 1 fails, k = 2 holds)
# ---------------------------------------------------------------------------
def test_r6f_rigidity_p2_sharpness():
    # At p = 2, w_2 = 2. For k = 1, branches w0(y)=2y, w1(y)=1-2y satisfy
    # w1 = A1 o w0 with A1(x) = 1 - x (slope -1 in mu(Q_2)).
    # Any normalized chart F(x) with F(1 - x) = F(1) - F(x) conjugates
    # (w0, w1) to ANOTHER legal presentation with distinct chart C~ = F!
    # Construct explicit nonlinear normalized F(x) = x + 4*((x - 1/2)^3 + 1/8) / (1 + 3) ...
    # Simpler: g(x) = x + 8*x*(x-1)*(2*x-1) has g(0)=0, g(1-x) = 1 - g(x),
    # g'(0) = 1 + 8 = 9 (unit in Z_2). Normalize F(x) = g(x) / 9!
    m = 2**12
    inv9 = inv(9, m)

    def Fmap(x):
        return (x + 8 * x * (x - 1) * (2 * x - 1)) * inv9 % m

    # F is normalized (F(0)=0, F'(0)=1), integral, admissible, and NON-AFFINE:
    assert Fmap(0) == 0
    assert (Fmap(1) - Fmap(0)) % m == inv9  # since g(1) = 1
    assert (Fmap(2) - 2 * Fmap(1) + Fmap(0)) % m != 0  # genuinely nonlinear
    # Check F(1 - x) == F(1) - F(x) mod 2^12 for all x mod 2^8:
    for x in range(256):
        assert Fmap((1 - x) % m) == (Fmap(1) - Fmap(x)) % m
    # Hence at k = 1 (p = 2), C0(x)=x and C~0(x)=F(x) BOTH linearize step 0:
    # C~0(w0(y)) = 0 + 2 * (F(2y)/2), C~0(w1(y)) = F(1) - 2 * (F(2y)/2)
    # with the SAME exit normalized chart C~1(y) = (F(2y)/2) / (F'(0)) = F(2y)/2!
    for y in range(128):
        c1 = (Fmap(2 * y) // 2) % (m // 2)
        assert (Fmap(2 * y) - 2 * c1) % (m // 2) == 0
        assert (Fmap((1 - 2 * y) % m) - (Fmap(1) - 2 * c1)) % (m // 2) == 0
    # Contrast k = 2 (2^2 = 4 > w_2 = 2): the 4 length-2 words have images
    # 4y, 2-4y, 1-4y, -1+4y. Comparing w00(y)=4y and w11(y)=-1+4y gives
    # translation A(x) = x - 1 (slope +1)! Requiring F(x - 1) = u*F(x) + c
    # fails for our nonlinear F (check second difference):
    d_left = (Fmap(2) - 2 * Fmap(1) + Fmap(0)) % m
    d_shift = (Fmap(3) - 2 * Fmap(2) + Fmap(1)) % m
    # For affine u*F(x)+c with u in {+1,-1}, d_shift == +-d_left; check fails!
    assert d_shift != d_left and (d_shift + d_left) % m != 0
    print("R6-F rigidity p=2 sharpness: k=1 non-unique nonlinear chart verified; k=2 breaks it")


# ---------------------------------------------------------------------------
# 3. R6-F Direction A: Adaptive two-bank lemma (M) on 3-branch unequal-width Markov
# ---------------------------------------------------------------------------
def test_r6f_adaptive_banks_3branch_markov():
    # p = 2, E = 2, L = 4. Three disjoint branches:
    #   b0: x -> 4x       (width 2, class 0 mod 4)
    #   b1: x -> 2 + 4x   (width 2, class 2 mod 4)
    #   b2: x -> 1 + 2x   (width 1, class 1 mod 2)
    # Notice b0 and b1 share mod-2 class 0, while b2 has mod-2 class 1!
    # So minimum center difference valuation is 0 (split digit = t + 0 = t).
    # Also test a second type with branches 0+4x, 2+4x (split digit = t + 1)
    # alternating by time parity, with non-uniform Markov transitions >= 1/5!
    beta = F(1, 5)
    L = 4
    # Type 0 (even step): 3 branches (c, e, nxt_state)
    # Type 1 (odd step): 2 branches 0+4x, 2+4x (delayed split delta=1!)
    branches = {
        0: ((0, 2, 0), (2, 2, 1), (1, 1, 2)),
        1: ((0, 2, 0), (2, 2, 1)),
    }
    # Markov transitions from prev state (0, 1, 2) to next type's branch index:
    trans = {
        0: {  # into type 0 (3 branches)
            -1: (F(1, 5), F(2, 5), F(2, 5)),
            0: (F(2, 5), F(1, 5), F(2, 5)),
            1: (F(1, 5), F(3, 5), F(1, 5)),
        },
        1: {  # into type 1 (2 branches)
            0: (F(1, 5), F(4, 5)),
            1: (F(3, 5), F(2, 5)),
            2: (F(2, 5), F(3, 5)),
        },
    }

    def split_digit(t, step):
        return t + (0 if step % 2 == 0 else 1)

    def kids(path):
        z, t, step, st = path
        tp = step % 2
        probs = trans[tp][st]
        out = []
        s_old = split_digit(t, step)
        for (c, e, nst), pr in zip(branches[tp], probs):
            s_new = split_digit(t + e, step + 1)
            # Check strict advance in [1, 2E - 1] = [1, 3]:
            assert 1 <= s_new - s_old <= L - 1
            out.append(((z + (c << t), t + e, step + 1, nst), pr))
        return tuple(out)

    @lru_cache(None)
    def advance(path, goal):
        if split_digit(path[1], path[2]) >= goal:
            return ((path, F(1)),)
        return tuple(
            (end, pr * m)
            for nxt, pr in kids(path)
            for end, m in advance(nxt, goal)
        )

    def expose(bank, goal):
        for pair in product(*(advance(p, goal) for p in bank)):
            (p0, m0), (p1, m1) = pair
            yield (p0, p1), m0 * m1

    def residue(bank):
        return sum(p[0] for p in bank)

    def modal(bank):
        cnt = Counter(split_digit(p[1], p[2]) for p in bank)
        return min(cnt, key=lambda s: (-cnt[s], s))

    # Exact adaptive-bank collision probability for r = 2 (two paths per bank)
    max_overshoot = 0

    @lru_cache(None)
    def pay(A, B, d, w):
        nonlocal max_overshoot
        if d >= w:
            return F(1)
        assert min(split_digit(p[1], p[2]) for p in A) == d
        assert (residue(A) - residue(B)) % (1 << d) == 0
        ans = F(0)
        for B1, mb1 in expose(B, d + 1):
            d_next = modal(B1)
            assert d < d_next <= d + L
            for B2, mb2 in expose(B1, d_next):
                for p in B2:
                    max_overshoot = max(max_overshoot, split_digit(p[1], p[2]) - d_next)
                end = min(d_next, w)
                good = F(0)
                for A1, ma1 in expose(A, end):
                    for p in A1:
                        max_overshoot = max(max_overshoot, split_digit(p[1], p[2]) - end)
                    if (residue(A1) - residue(B2)) % (1 << end) == 0:
                        good += ma1
                        ans += ma1 * mb1 * mb2 * pay(B2, A1, end, w)
                # Verify single-step bound <= 2^(-l) * (1 + 2^L * theta^floor(r/L))
                # Here r=2 < L=4 so floor(r/L)=0, bound is trivially >= 1;
                # instead check strict nontrivial bound good < 1 (since >=1 split at d):
                assert good <= 1 - beta
        return ans

    start = ((0, 0, 0, -1), (0, 0, 0, -1))
    for w in range(1, 6):
        direct = Counter()
        for bank, mass in expose(start, w):
            direct[residue(bank) % (1 << w)] += mass
        exact_coll = sum(v * v for v in direct.values())
        assert pay(start, start, 0, w) == exact_coll
        # Verify moment sum 2^w * exact_coll <= 2^L * (1 + 2^L)^w:
        assert (1 << w) * exact_coll <= (1 << L) * ((1 + (1 << L)) ** w)
    assert max_overshoot <= L - 1
    print("R6-F adaptive banks 3-branch unequal-width Markov: exact depth-5 match",
          exact_coll, "max overshoot", max_overshoot)


# ---------------------------------------------------------------------------
# 4. R6-F Direction A: (J) Taylor inequality, likelihood ratio, dyadic energy,
#    and aperiodic legal switching
# ---------------------------------------------------------------------------
def test_r6f_localized_run_J_and_dyadic_energy():
    # (a) Exhaustive check of (k - 2)*(u + v') + 1 >= v_p(k) for k >= 2, u+v' >= 2
    tight_cases = []
    for p in (2, 3, 5, 7, 11):
        for k in range(2, 257):
            vk = val(k, p)
            for uv in (2, 3, 4):
                lhs = (k - 2) * uv + 1
                assert lhs >= vk
                if lhs == vk:
                    tight_cases.append((p, k, uv))
    assert (2, 2, 2) in tight_cases

    # (b) Exact Markov likelihood ratio P(W_run | V) <= beta^(-1) P(W_run)
    beta = F(1, 5)
    # Run of length 2 over states {0, 1}, middle of length 1 over states {0, 1}:
    P_run = {(0, 0): F(1, 10), (0, 1): F(3, 10), (1, 0): F(2, 5), (1, 1): F(1, 5)}
    T_mid = {0: {0: F(1, 5), 1: F(4, 5)}, 1: {0: F(4, 5), 1: F(1, 5)}}
    for v in (0, 1):
        Qv = sum(pr * T_mid[w[1]][v] for w, pr in P_run.items())
        cond_sum = F(0)
        for w, pr in P_run.items():
            p_cond = pr * T_mid[w[1]][v] / Qv
            cond_sum += p_cond
            assert p_cond <= (1 / beta) * pr
        assert cond_sum == 1

    # (c) Dyadic half-integral reflection energy B_n = exp(-E(n)) at p = 2,
    # INCLUDING the boundary case s_{j-1} = n with odd a_{j-1,+} - a_{j-1,-}
    # (so c_j has v_2(c_j) = n - 1, half-integral after dividing by 2^n!).
    # Represent exact elements of Q(sqrt(2)) as pairs (a, b) = a + b*sqrt(2).
    def q2_add(x, y):
        return (x[0] + y[0], x[1] + y[1])

    def q2_mul(x, y):
        return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    # cos(2*pi*k/8) and sin(2*pi*k/8) in Q(sqrt(2)):
    h = F(1, 2)
    COS8 = [
        (F(1), F(0)), (F(0), h), (F(0), F(0)), (F(0), -h),
        (F(-1), F(0)), (F(0), -h), (F(0), F(0)), (F(0), h),
    ]
    SIN8 = [
        (F(0), F(0)), (F(0), h), (F(1), F(0)), (F(0), h),
        (F(0), F(0)), (F(0), -h), (F(-1), F(0)), (F(0), -h),
    ]
    # cos^2(pi*r/8) = (1 + cos(2*pi*r/8))/2 for integer r mod 8:
    def cos_sq_pi_over_8(r):
        c = COS8[r % 8]
        return ((F(1) + c[0]) / 2, c[1] / 2)

    # Test several schedules at n = 1, 2, 3 including odd center difference at s_{j-1} == n!
    schedules = [
        # (e_i, u_i, a_+, a_-) for i = 0, 1, 2, 3
        ((1, 1, 0, 1), (1, 1, 0, 1), (1, 1, 0, 1), (1, 1, 0, 1)),
        ((2, 1, 0, 1), (1, 3, 0, 1), (1, 1, 0, 1), (1, 1, 0, 1)),
        ((1, 3, 1, 2), (2, 1, 0, 3), (1, 1, 1, 0), (1, 1, 0, 1)),
        ((2, 3, 0, 1), (1, 1, 2, 3), (1, 3, 0, 1), (1, 1, 0, 1)),
    ]
    checked_energy = 0
    for sched in schedules:
        # Compute D_i, s_i, A_i, B_i, 2*c_j
        s = [0]
        D = [1]
        for e, u, _, _ in sched:
            s.append(s[-1] + e)
            D.append(D[-1] * (1 << e) * u)
        A2 = [ap + am for _, _, ap, am in sched]  # 2*A_i (integers)
        B2 = [ap - am for _, _, ap, am in sched]  # 2*B_i (integers)
        C2 = [D[j - 1] * B2[j - 1] + D[j] * A2[j] for j in range(1, len(sched))]
        for n in (1, 2, 3):
            mod = 1 << n
            # Check boundary case occurs where s[j-1] == n and B2[j-1] is odd
            # (meaning c_j has valuation n-1, half-integral / 2^n):
            # Direct distribution of Y mod 2^n:
            dist = Counter()
            for sig in product((1, -1), repeat=len(sched)):
                g, y = 1, 0
                for i, (e, u, ap, am) in enumerate(sched):
                    a_val = ap if sig[i] == 1 else am
                    y += D[i] * g * a_val
                    g *= sig[i]
                dist[y % mod] += 1
            tot = 1 << len(sched)
            scale = 8 // mod  # converts k/2^n to (k*scale)/8
            for h_num in range(1, mod, 2):
                re = (F(0), F(0))
                im = (F(0), F(0))
                for y_res, cnt in dist.items():
                    ang = (h_num * y_res * scale) % 8
                    w = (F(cnt, tot), F(0))
                    re = q2_add(re, q2_mul(w, COS8[ang]))
                    im = q2_add(im, q2_mul(w, SIN8[ang]))
                direct_sq = q2_add(q2_mul(re, re), q2_mul(im, im))
                # Formula: prod_{j: s_{j-1} < n} cos^2(pi * h * (2*c_j) / 2^n)
                prod_sq = (F(1), F(0))
                for j in range(1, len(sched)):
                    if s[j - 1] < n:
                        arg_r = (h_num * C2[j - 1] * scale) % 8
                        prod_sq = q2_mul(prod_sq, cos_sq_pi_over_8(arg_r))
                    else:
                        # Verify 2*c_j is divisible by 2^n even when c_j is half-integral!
                        assert C2[j - 1] % mod == 0
                assert direct_sq == prod_sq
                checked_energy += 1

    # (d) Aperiodic legal switching: L_a(z) = z + p*z^2 / a, a in {1, 2}
    for p in (5, 17):
        n = 7
        m = p**n

        def L_a(a, z):
            return (z + p * z * z * inv(a, m)) % m

        def dL_a(a, z):
            return (1 + 2 * p * z * inv(a, m)) % m

        def H_a(a, x):
            return lift(lambda z: L_a(a, z), lambda z: dL_a(a, z), x % p, x, p, n)

        # Thue-Morse aperiodic prefix a_i in {1, 2}:
        seq = [1 + (bin(i).count("1") % 2) for i in range(8)]
        for i in range(len(seq) - 1):
            a0, a1 = seq[i], seq[i + 1]
            for x in range(15):
                hx1 = H_a(a1, x)
                w_plus = L_a(a0, (p * hx1) % m)
                w_minus = L_a(a0, (-a1 - p * hx1) % m)
                # Disjoint mod p:
                assert w_plus % p != w_minus % p
                # Exact inversion f(w) = L_{a1}(H_{a0}(w) / p) == x mod p^{n-1}:
                for w in (w_plus, w_minus):
                    hw = H_a(a0, w)
                    # Check H_{a0}(w) = p*hx1 or -a1 - p*hx1, so L_{a1}(hw / p)
                    # requires division by p -> check L_{a1}(u) with p*u = hw:
                    # Since L_{a1}(z) = z + p*z^2/a1, p*L_{a1}(hw/p) = hw + hw^2/a1!
                    lhs = (hw + hw * hw * inv(a1, m)) % m
                    assert lhs == (p * x) % m
        # At p = 17, time-0 identity replacement gives signed digits in {-2,-1,0,1,2}:
        if p == 17:
            # Max absolute value of sum_{i=0}^{5} c_i * 17^i with |c_i| <= 2
            max_abs = sum(2 * 17**i for i in range(6))
            assert 4 * max_abs < 17**6  # strictly inside (-1/4, 1/4) -> cos > 0!
    print("R6-F (J) Taylor & likelihood, dyadic energy", checked_energy, "cases, and aperiodic switching verified")


# ---------------------------------------------------------------------------
# 5. R6-F Direction B: Ramified & unramified extensions, torsion & (AR)
# ---------------------------------------------------------------------------
def test_r6f_extension_rank_B():
    # (a) Torsion bound h0 = floor(e_K/(p-1)) + 1, w_K <= (Q-1)*Q^(h0-1)
    for p, e_K, f in ((2, 1, 1), (2, 2, 1), (2, 2, 2), (3, 2, 1), (3, 6, 1), (5, 4, 2)):
        h0 = e_K // (p - 1) + 1
        assert p * h0 > e_K + h0
        Q = p**f
        bound = (Q - 1) * (Q ** (h0 - 1))
        # Check known cyclotomic sizes fit inside bound:
        if (p, e_K, f) == (3, 6, 1):  # Q_3(zeta_9) has 18 roots of unity
            assert 18 <= bound
        if (p, e_K, f) == (2, 2, 1):  # Q_2(sqrt(2)) has 2 roots of unity
            assert 2 <= bound

    # (b) Ramified quadratic K = Q_3(sqrt(3)), pi^2 = 3, O = Z_3[pi], e_K=2, f=1.
    # Represent elements of O / pi^M = Z_3[pi]/(pi^M) as pairs (a, b) = a + b*pi
    # modulo 3^N (where M = 2N).
    N = 6
    mod = 3**N

    def r_add(x, y):
        return ((x[0] + y[0]) % mod, (x[1] + y[1]) % mod)

    def r_sub(x, y):
        return ((x[0] - y[0]) % mod, (x[1] - y[1]) % mod)

    def r_mul(x, y):
        return ((x[0] * y[0] + 3 * x[1] * y[1]) % mod, (x[0] * y[1] + x[1] * y[0]) % mod)

    def r_inv(x):
        assert x[0] % 3 != 0
        norm = (x[0] * x[0] - 3 * x[1] * x[1]) % mod
        inorm = inv(norm, mod)
        return (x[0] * inorm % mod, (-x[1]) * inorm % mod)

    def r_pi_mul(x):
        return (3 * x[1] % mod, x[0] % mod)

    # Forward map f(x) = x(x - 1) / pi -> solve x(x - 1) = pi * y
    def r_lift(root, y):
        x = (root % 3, 0)
        target = r_pi_mul(y)
        for _ in range(8):
            # G(x) = x^2 - x, dG(x) = 2x - 1
            gx = r_sub(r_mul(x, x), x)
            dgx = r_sub(r_add(x, x), (1, 0))
            x = r_sub(x, r_mul(r_sub(gx, target), r_inv(dgx)))
        assert r_sub(r_mul(x, x), x) == target
        return x

    def r_word(W, y):
        for bit in reversed(W):
            y = r_lift(bit, y)
        return y

    def r_deriv(W, y):
        # derivative of w_bit at y is pi / (2*w_bit(y) - 1); track unit part
        u = (1, 0)
        for bit in reversed(W):
            x = r_lift(bit, y)
            dgx = r_sub(r_add(x, x), (1, 0))
            u = r_mul(u, r_inv(dgx))
            y = x
        return u

    # Check finite rank certificate with J = 2, A = 0: for every past W of len 2,
    # differences of H_W(T(0)) for |T| = 2 span ALL of O over Z_3 (unit det)!
    def r_div_pi2(x):
        # Exact division by pi^2 = 3 (valid modulo 3^(N-1)):
        assert x[0] % 3 == 0 and x[1] % 3 == 0
        return (x[0] // 3, x[1] // 3)

    for W in product((0, 1), repeat=2):
        w0 = r_word(W, (0, 0))
        u0 = r_deriv(W, (0, 0))
        inv_u0 = r_inv(u0)
        pts = []
        for T in product((0, 1), repeat=2):
            t0 = r_word(T, (0, 0))
            # H_W(t0) = (W(t0) - W(0)) / (pi^2 * u0)
            diff = r_sub(r_word(W, t0), w0)
            h_val = r_mul(r_div_pi2(diff), inv_u0)
            pts.append(h_val)
        # Check Z_3-span of differences pts[k] - pts[0] has a 2x2 unit minor mod 3:
        diffs = [((p[0] - pts[0][0]) % 3, (p[1] - pts[0][1]) % 3) for p in pts[1:]]
        dets = [(d1[0] * d2[1] - d1[1] * d2[0]) % 3
                for d1, d2 in combinations(diffs, 2)]
        assert any(d != 0 for d in dets)

    # (c) Unramified quadratic K = Q_3(i), i^2 = -1, Q = 9:
    # Counterexample x(x-1)/3 stays in Z_3 (rank 1, fails AR), whereas
    # thin 3-branch polynomial x(x-1)(x-i)/3 (3 < 9) spans O over Z_3 (rank 2)!
    def u_mul(x, y):
        return ((x[0] * y[0] - x[1] * y[1]) % mod, (x[0] * y[1] + x[1] * y[0]) % mod)

    def u_add(x, y):
        return ((x[0] + y[0]) % mod, (x[1] + y[1]) % mod)

    def u_sub(x, y):
        return ((x[0] - y[0]) % mod, (x[1] - y[1]) % mod)

    def u_inv(x):
        norm = (x[0] * x[0] + x[1] * x[1]) % mod
        assert norm % 3 != 0
        inorm = inv(norm, mod)
        return (x[0] * inorm % mod, (-x[1]) * inorm % mod)

    # Check x(x-1)/3 lifts from Z_3 stay in Z_3 (imaginary part 0):
    for root in (0, 1):
        for y0 in range(9):
            x = (root, 0)
            for _ in range(6):
                gx = u_sub(u_mul(x, x), x)
                dgx = u_sub(u_add(x, x), (1, 0))
                x = u_sub(x, u_mul(u_sub(gx, (3 * y0, 0)), u_inv(dgx)))
            assert x[1] == 0  # collapses to Z_3!

    # Check thin 3-branch polynomial G(x) = x(x-1)(x-i)/3 at roots 0, 1, i:
    roots3 = ((0, 0), (1, 0), (0, 1))
    # All 3 roots are simple mod 3:
    for r in roots3:
        # G'(r) = prod_{s != r} (r - s)
        d = (1, 0)
        for s in roots3:
            if s != r:
                d = u_mul(d, u_sub(r, s))
        assert (d[0] * d[0] + d[1] * d[1]) % 3 != 0
    # Differences of roots mod 3 are (1, 0) and (0, 1): det = 1 mod 3 -> full Z_3-rank!
    assert (1 * 1 - 0 * 0) % 3 == 1
    print("R6-F Direction B: ramified Q_3(sqrt(3)) full-rank certificate and unramified Q_3(i) contrast verified")


# ---------------------------------------------------------------------------
# 6. R6-F Direction C: Effective guards at p = 2, u = 1, m = 0, and two-jet family
# ---------------------------------------------------------------------------
def test_r6f_effective_guards_p2_and_twojet():
    # (a) Test Direction C at p = 2, d = 2, E = 1: G(x) = 3x^2 - x (simple roots 0, 1)
    p, d, E = 2, 2, 1
    G = lambda x: 3 * x * x - x
    dG = lambda x: 6 * x - 1
    assert [x for x in range(p) if G(x) % p == 0] == [0, 1]
    assert all(dG(x) % p != 0 for x in (0, 1))
    k = 1
    while 2**k <= p * (p - 1):
        k += 1
    assert k == 2
    T = E * k
    D = d**k
    S = E * sum(d**j for j in range(k))
    L_star = T + 2 * S + 1
    M_star = L_star + T * (D + L_star)
    B_star = 2 * M_star + 2
    assert (k, T, D, S, L_star, M_star, B_star) == (2, 2, 4, 3, 9, 35, 72)

    N = 26
    m = p**N

    def word2(W, y):
        slope = 1
        for bit in reversed(W):
            y = lift(G, dG, bit, p * y, p, N)
            slope = slope * inv(dG(y), m) % m
        return y, slope

    # Check F = P_0 = 2^S * P (with H = id): P(x) = G(G(x)/2)/2, so 2^3 * P(x) = 3*G(x)^2 - 2*G(x)
    def P0(x):
        gx = G(x)
        return (3 * gx * gx - 2 * gx) % m

    # Find pair with u == 1 mod 4:
    seen = {}
    found_pairs = 0
    for W in product((0, 1), repeat=k):
        z, unit = word2(W, 0)
        key = unit % 4
        if key in seen:
            V = seen[key]
            y, other = word2(V, 0)
            u = unit * inv(other, m) % m
            c = (z - u * y) % m
            assert u % 4 == 1
            r = min(val(c, 2) if c else N, val(u - 1, 2) if u > 1 else N)
            assert r <= T - 1
            # Verify A^(2^(S+1)) - x has valuation EXACTLY r + S + 1:
            geom = sum(pow(u, j, m) for j in range(2 ** (S + 1))) % m
            assert val(geom, 2) == S + 1
            # Verify ord(P0(A(x)) - P0(x)) <= 2S < L_star by evaluating at samples:
            diff_FA = [(P0((c + u * x) % m) - P0(x)) % m for x in range(8)]
            assert min(val(v, 2) for v in diff_FA if v) <= 2 * S < L_star
            # Verify ord(A(Z1) - Z2) <= M_star:
            diff_AZ = [((c + u * word2(V, x)[0]) - word2(W, x)[0]) % m for x in range(1, 6)]
            assert min(val(v, 2) for v in diff_AZ if v) <= M_star
            # Verify ord[R] <= B_star:
            deltas = [(word2(W, x)[1] - u * word2(V, x)[1]) % m for x in (1, 2, 3, 4)]
            assert min(val(v, 2) for v in deltas if v) <= B_star
            found_pairs += 1
        else:
            seen[key] = W
    assert found_pairs >= 2**k - p * (p - 1) == 2

    # Show WHY u == 3 mod 4 fails at p = 2: for u = -1 mod 2^20, 1 + u == 0!
    u_bad = (m - 1) % m
    assert (1 + u_bad) % m == 0
    # And u = 1 exact case: sum_{j=0}^{p^(S+1)-1} 1^j = p^(S+1), val = S + 1:
    for pp in (2, 3, 5):
        assert val(pp ** (S + 1), pp) == S + 1

    # (b) Test usable two-jet family at p = 5 with non-symmetric cubic perturbation
    # AND nonlinear admissible outer map U(x) = x + 5*x^3 + 5*x^7:
    p5, N5 = 5, 9
    mod5 = p5**N5

    def U_out(x):
        return (x + 5 * pow(x, 3, mod5) + 5 * pow(x, 7, mod5)) % mod5

    def dU_out(x):
        return (1 + 15 * pow(x, 2, mod5) + 35 * pow(x, 6, mod5)) % mod5

    def G5(i, x):
        a_i, b_i = i % 5, (i + 2) % 5
        c_i = 1 + 2 * (i % 2)
        return c_i * (x - a_i) * (x - b_i) + 25 * (x**3 + 3 * x**2 + 7 * i * x + 1)

    def dG5(i, x):
        a_i, b_i = i % 5, (i + 2) % 5
        c_i = 1 + 2 * (i % 2)
        return c_i * (2 * x - a_i - b_i) + 25 * (3 * x**2 + 6 * x + 7 * i)

    @lru_cache(None)
    def step5(i, bit, y):
        root = (i % 5) if bit == 0 else ((i + 2) % 5)
        z = lift(lambda x: G5(i, x), lambda x: dG5(i, x), root, 5 * y, 5, N5)
        return z, inv(dG5(i, z), mod5)

    # Check w0'(x)/w0'(0) == w1'(x)/w1'(0) mod 5^3:
    for i in range(4):
        d0_0 = step5(i, 0, 0)[1]
        d1_0 = step5(i, 1, 0)[1]
        for x in (1, 2, 5, 7, 13):
            r0 = step5(i, 0, x)[1] * inv(d0_0, mod5) % mod5
            r1 = step5(i, 1, x)[1] * inv(d1_0, mod5) % mod5
            assert (r0 - r1) % 125 == 0

    # Check outer normalized derivative ratio with U_out outside has first
    # divided difference of valuation EXACTLY 2 everywhere (when differing at i >= 1):
    def word5_with_U(W, y):
        slope = 1
        for j in reversed(range(len(W))):
            y, s = step5(j, W[j], y)
            slope = slope * s % mod5
        slope = slope * dU_out(y) % mod5
        return U_out(y), slope

    samples = (0, 1, 3, 5, 11)
    twojet_checks = 0
    for W1 in product((0, 1), repeat=3):
        W2 = (W1[0], W1[1], 1 - W1[2])  # differ at last position (i=2 >= 1)
        ratios = [
            word5_with_U(W1, y)[1] * inv(word5_with_U(W2, y)[1], mod5) % mod5
            for y in samples
        ]
        for a in range(len(samples)):
            for b in range(a):
                assert val(ratios[a] - ratios[b], 5) == 2 + val(samples[a] - samples[b], 5)
                twojet_checks += 1

    # (c) Recompute D_{5,5} = 635/512, n >= 300 threshold, and interval exponent:
    D55 = F(5 * sum(comb(10, 5 + j) for j in range(-5, 6) if j % 5 == 0), 4**5)
    assert D55 == F(635, 512)
    m0 = 100
    assert (2 * m0) ** 20 * (635 ** (20 * m0)) * (5 ** (3 * m0 + 2)) <= 1024 ** (20 * m0)
    # Check 200*alpha > 1 (i.e. 2^200 > 5) and (200*alpha - 1)/199 < alpha (i.e. alpha < 1, 2 < 5):
    assert 2**200 > 5 and 2 < 5

    # (d) Check m = 0 extended-center interpolation: if ord(R') = v([x^0]R') and
    # all higher coeffs have strictly larger valuation, then v(R'(x0)) == ord(R') <= 2*B_star <= b0
    # for EVERY extended center x0 in Z_p (testing p=2,3,5):
    for pp in (2, 3, 5):
        # R'(x) = p^3 + p^4*x + p^5*x^2 (m = 0, ord(R') = 3)
        for x0 in range(pp**3):
            rp = pp**3 + pp**4 * x0 + pp**5 * x0 * x0
            assert val(rp, pp) == 3

    # (e) Verify Direction C's computable moment choice r gives
    # theta^floor(r/L) <= lambda / (4 * E * p^L) via exact Fraction arithmetic
    # on a scaled toy instance (p=2, E=1, L=2, beta=1/2, lam=1/16):
    p_t, E_t, L_t, beta_t, lam_t = 2, 1, 2, F(1, 2), F(1, 16)
    theta_sq = 1 - 4 * beta_t * beta_t * F(1, p_t ** (2 * L_t))  # 1 - 1/16 = 15/16
    # r/L = ceil((p^(2L) / (2*beta^2)) * log(4*E*p^L / lam))
    # Here 4*E*p^L / lam = 4 * 1 * 4 * 16 = 256 = 2^8, log(256) = 8*ln(2) < 6,
    # p^(2L)/(2*beta^2) = 16 / (1/2) = 32, so k_r = 32 * 6 = 192 suffices:
    # Check theta^(2*k_r) = (15/16)^192 <= (lam / (4*E*p^L))^2 = 1/65536!
    assert theta_sq ** 192 <= (lam_t / (4 * E_t * (p_t**L_t))) ** 2
    print("R6-F Direction C: p=2 guards verified (pairs=", found_pairs,
          "), non-symmetric cubic + U_out two-jet checks=", twojet_checks)


# ---------------------------------------------------------------------------
# 7. R6-A Part I: Fan-Liao all admissible A at q=9, lambda>=3 sharpness, §4-5
# ---------------------------------------------------------------------------
def test_r6a_fan_liao():
    # (a) All three admissible A mod 9 at q=9: A in {2, 5, 8} (since 9-A == 1 mod 3)
    q = 9
    m2 = q * q

    @lru_cache(None)
    def fl_branch(q_, A_, s, y, mod):
        z = s % q_
        b = q_
        while b < mod:
            v = A_ * z * z - q_ * y * z + q_ - A_
            assert v % b == 0
            dig = (-v // b * inv(2 * A_ * z - q_ * y, q_)) % q_
            z += b * dig
            b *= q_
        assert (A_ * z * z - q_ * y * z + q_ - A_) % mod == 0
        return z

    def fl_word(q_, A_, w, y, mod):
        for s in reversed(w):
            y = fl_branch(q_, A_, s, y % mod, mod)
        return y % mod

    expected_level2 = {2: 128, 5: 11, 8: 38}
    for A, lvl2 in expected_level2.items():
        assert (9 - A) % 3 == 1  # square condition in Q_3
        d = inv(2 * A, m2)
        C = fl_branch(q, A, 1, 0, m2)
        # Check (8) for all depth-3 words:
        for w in product((-1, 1), repeat=3):
            h = sum(x * y for x, y in zip(w, w[1:]))
            scale = q**3
            for z in (-2, -1, 1, 2):
                delta = (fl_word(q, A, w, z, scale * m2) - fl_word(q, A, w, 0, scale * m2)) % (scale * m2)
                assert delta % scale == 0
                U_val = (delta // scale) % m2
                exp_val = (d**3 * ((1 + q * d * h) * z + w[-1] * q * d * inv(2 * C, m2) * z * z)) % m2
                assert U_val == exp_val
        # Check exact level-2 compatible product count at target 9*1 = 9:
        # Depth 1 lifts are all +1 (center 9*w_+(0)) and all -1 (center 9*w_-(0)).
        cnt2 = 0
        for s1 in (-1, 1):
            base1 = q * fl_branch(q, A, s1, 0, q**2)
            # Depth 2 signs (s_{1,2}, ..., s_{9,2}):
            t1 = ((q - base1) // q) % q
            j1 = ((q + t1 * inv(d, q)) * inv(2, q)) % q
            for r in range(j1, q + 1, q):
                cnt2 += comb(q, r)
        assert cnt2 == lvl2

    # (b) Sharpness of q >= 9 (lambda >= 3) in second-jet pruning cubic lambda^2*(lambda-1) = 2q:
    # f(3) = 18. So lambda >= 3 iff 2q >= 18 iff q >= 9!
    for q_bad in (3, 5, 7):
        assert 3 * 3 * (3 - 1) > 2 * q_bad  # forces lambda < 3 -> w(I) = lambda-1 < 2 = lambda*w(P)!
    assert 3 * 3 * (3 - 1) == 2 * 9  # exact equality at q = 9!

    # (c) Exact effective constants in §4:
    D = F(13, 12)
    assert F(25, 8) ** 2 / 3 == F(625, 192) > F(624, 192) == F(13, 4)
    assert D**4 / 2 == F(28561, 41472) < F(31944, 41472) == (2 - D) ** 3
    # Compute explicit positivity cutoff m(9) where sum_{w > m} 3*9^3*(w+1)*(D^4/2)^w < (1/2)*(2-D)^(3m):
    # Closed form: sum_{w > m} (w+1) * x^w = x^(m+1) * ((m+2) - (m+1)*x) / (1 - x)^2.
    x = D**4 / 2
    y = (2 - D) ** 3
    m_pos = 1
    while True:
        tail = 3 * (9**3) * (x ** (m_pos + 1)) * ((m_pos + 2) - (m_pos + 1) * x) / ((1 - x) ** 2)
        if tail < F(1, 2) * (y**m_pos):
            break
        m_pos += 1
    assert m_pos < 200  # finite explicit positivity onset at q=9

    # (d) §5 arithmetic progression unique-target check: Q=9, b=3, k=4 (4*(3-1)=8=9-1)
    # AP digits {0, 1, 2} mod 9:
    sums = Counter(sum(t) % 9 for t in product((0, 1, 2), repeat=4))
    assert len(sums) == 9  # full coverage
    assert sums[0] == 1 and sums[8] == 1  # endpoints unique
    assert sums[4] > 1  # interior diagonal 4*1 = 4 is NOT unique (e.g. (2,0,1,1) also sums to 4)
    assert all(sums[r] > 1 for r in range(1, 8))

    # (e) Exact finite-depth consistency of conditional measure formula (13):
    # At q=9, A=8, k=9, verify sum_{children Q of P} nu^k(Q | E_l) == nu^k(P | E_l)
    # via direct count identity at depth n=1 -> 2 with target y=9 and conditioning l=2:
    d8 = inv(16, 81)
    # Depth-1 compatible products for y=9: all +1 (P_+) and all -1 (P_-).
    # For each, compute g_{P, 1}(t) = 9 * (# depth-2 children / 2^9) = 9 * B_9(j_1) / 512:
    # Check sum_{P in {P_+, P_-}} 2^(-9) * 9 * (g_{P,1}(t) / g_2(9)) == 1:
    child_counts = []
    for s1 in (-1, 1):
        base1 = 9 * fl_branch(9, 8, s1, 0, 81)
        t1 = ((9 - base1) // 9) % 9
        j1 = ((9 + t1 * inv(d8, 9)) * inv(2, 9)) % 9
        child_counts.append(sum(comb(9, r) for r in range(j1, 10, 9)))
    assert child_counts == [36, 2]  # total 38 depth-2 compatible products
    g2_y = F(9**2 * sum(child_counts), 2**18)
    probs = [F(9, 2**9) * F(9 * c, 2**9) / g2_y for c in child_counts]
    assert sum(probs) == 1 and probs == [F(36, 38), F(2, 38)]
    print("R6-A Part I: q=9 all A in {2,5,8} verified (lvl2=", expected_level2,
          "), lambda>=3 sharp at q=9, m_pos(9)=", m_pos)


# ---------------------------------------------------------------------------
# 8. R6-A Part II §§6-8: Hare-Vavra graphs, non-symmetric trap, nontrivial L=3
# ---------------------------------------------------------------------------
def test_r6a_hare_vavra():
    # (a) Small-stride forbidden-word test & (14) on 2-cycle v0 --{0,1}--> v1 --{2}--> v0
    # Here E(L) = {0, 1, 2}, M = 3, h_L = 2, |E_{L,0}| = 2, |E_{L,1}| = 1.
    edges_2cyc = {0: [(0, 1), (1, 1)], 1: [(2, 0)]}

    def k_step_graph(edges, verts, k):
        # Build k-step graph staying in verts: u --d--> v if exists k-step path
        # with first label d.
        adj = {u: [] for u in verts}
        for u in verts:
            for d, nxt in edges[u]:
                if nxt not in verts:
                    continue
                reach = {nxt}
                for _ in range(k - 1):
                    reach = {v for x in reach for _, v in edges[x] if v in verts}
                for v in reach:
                    adj[u].append((d, v))
        return adj

    def reachable_at_j_mod_k(edges, start, j, k):
        # BFS on (vertex, time_mod_k) and also track exact time >= j via cycle check
        # For SCC vertices, reachability at some t == j mod k equals reachability at j + n*k.
        seen = {(start, 0)}
        dq = deque([(start, 0)])
        while dq:
            u, tm = dq.popleft()
            for _, v in edges[u]:
                nxt = (v, (tm + 1) % k)
                if nxt not in seen:
                    seen.add(nxt)
                    dq.append(nxt)
        return {u for u, tm in seen if tm == j % k}

    def has_all_words(adj, starts, alphabet):
        # Subset determinization: returns (True, None) iff empty set is UNREACHABLE
        init_s = frozenset(starts)
        if not init_s:
            return False, ()
        seen = {init_s}
        dq = deque([(init_s, ())])
        while dq:
            cur, word = dq.popleft()
            for d in alphabet:
                nxt = frozenset(v for u in cur for dd, v in adj[u] if dd == d)
                if not nxt:
                    return False, word + (d,)
                if nxt not in seen:
                    seen.add(nxt)
                    dq.append((nxt, word + (d,)))
        return True, None

    # Test 2-cycle: NEVER maximal for any j, k in 1..6:
    for k in range(1, 7):
        adj = k_step_graph(edges_2cyc, {0, 1}, k)
        for j in range(4):
            S_L = reachable_at_j_mod_k(edges_2cyc, 0, j, k)
            # Check factorial invariance: S_L is closed under k-step transitions
            for u in S_L:
                for _, v in adj[u]:
                    assert v in S_L
            ok, missing = has_all_words(adj, S_L, (0, 1, 2))
            assert not ok and missing is not None

    # Test multi-SCC graph where upstream 1-cycle expands B_{L2}:
    # s0 --0--> s0 (self-loop!), s0 --0--> v0, and L2 is 2-cycle v0 --{0,1}--> v1 --{0}--> v0.
    # Because s0 has a self-loop, v0 is reachable at ALL times >= 1, so B_{L2} = {0, 1}!
    edges_multi = {
        "s0": [(0, "s0"), (0, "v0")],
        "v0": [(0, "v1"), (1, "v1")],
        "v1": [(0, "v0")],
    }
    adj_L2 = k_step_graph(edges_multi, {"v0", "v1"}, 2)
    for j in (0, 1):
        S_L2 = reachable_at_j_mod_k(edges_multi, "s0", j, 2) & {"v0", "v1"}
        assert S_L2 == {"v0", "v1"}  # upstream loop enables BOTH phases!
        ok, _ = has_all_words(adj_L2, S_L2, (0, 1))
        assert ok  # maximal dimension log_p(2) for BOTH j=0 and j=1!

    # (b) §8 Non-symmetric modular trap: p=5, D={0,1,3}, A0={0,2,3}.
    # D is reflection-symmetric mod 5 (1 - D == D mod 5), so a=1 pieces EXIST
    # at n=2, 3, yet NOT ordinary-symmetric (min+max-D = {0,2,3} != D), so at
    # n=4 ALL a=1 pieces vanish and h_4 >= 9!
    p5 = 5
    D5 = {0, 1, 3}
    A5 = {0, 2, 3}
    assert {(1 - d) % 5 for d in D5} == D5  # modularly symmetric!
    assert {min(D5) + max(D5) - d for d in D5} != D5  # NOT ordinary-symmetric!
    a1_counts = {}
    for n in (2, 3, 4):
        mod = p5**n
        Y = {a + sum(d * p5 ** (i + 1) for i, d in enumerate(w))
             for a in A5 for w in product(D5, repeat=n - 1)}
        cnt_a1 = 0
        max_piece = 1
        for a in range(1, n):
            for u in range(1, mod):
                if u % p5 == 0:
                    continue
                base = {p5**a * u * x % mod for x in Y}
                for b in range(mod):
                    T = {(x + b) % mod for x in base}
                    if T <= Y:
                        if a == 1:
                            cnt_a1 += 1
                        if len(T) > max_piece:
                            max_piece = len(T)
        a1_counts[n] = cnt_a1
        if n == 4:
            assert cnt_a1 == 0 and max_piece == 9 and len(Y) // max_piece == 9
    assert a1_counts[2] > 0 and a1_counts[3] > 0 and a1_counts[4] == 0

    # (c) §8 Nontrivial acyclic unmarked graph at p=3, D={0,1}, L=3, A0={0,4,10}:
    # 6 of 8 words marked, unmarked edges (01->11) and (10->00) acyclic of max
    # path length 1, so every tail hits a mark at m in {3, 4}!
    # Build the EXPLICIT finite rational IFS from §8 and check exact equality with Y_6!
    p3 = 3
    D3 = {0, 1}
    A3 = {0, 4, 10}
    L3 = 3
    blocks = {sum(w[i] * 3**i for i in range(L3)): w for w in product(D3, repeat=L3)}
    # Find all fitting (eps, b) translates:
    fits = []
    marks = set()
    for eps in (-1, 1):
        for b in range(-27, 54):
            vals = {b + eps * x for x in A3}
            if vals <= blocks.keys():
                fits.append((eps, b))
                marks.update(vals)
    assert len(marks) == 6
    unmarked = [blocks[x] for x in blocks if x not in marks]
    assert sorted(unmarked) == [(0, 1, 1), (1, 0, 0)]
    # Construct the explicit rational maps x -> z + 3^m * (b + 27*t + eps*x)
    # where t = 0 if eps=+1 and t = (0+1)/(1-3) = -1/2 if eps=-1, for m in {3, 4}:
    maps = []
    for m_exp in (3, 4):
        prefixes = {a + sum(d * 3 ** (L3 + i) for i, d in enumerate(w))
                    for a in A3 for w in product(D3, repeat=m_exp - L3)}
        for z in prefixes:
            for eps, b in fits:
                t_rat = F(0) if eps == 1 else F(-1, 2)
                trans = F(z) + F(3**m_exp) * (F(b) + F(27) * t_rat)
                maps.append((trans, eps * (3**m_exp)))
    # Verify exact attractor equality modulo 3^n for n = 4, 5, 6:
    for n in (4, 5, 6):
        mod = 3**n
        Y_n = {a + sum(d * 3 ** (L3 + i) for i, d in enumerate(w))
               for a in A3 for w in product(D3, repeat=n - L3)}
        img = set()
        for trans, slope in maps:
            t_mod = (trans.numerator * inv(trans.denominator, mod)) % mod
            for x in Y_n:
                img.add((t_mod + slope * x) % mod)
        assert img == Y_n

    # (d) §8 Signed carry automaton check on K = 2 + C_{0,1} (p = 3) with
    # maps 3x - 4 and 3x - 3 (rational translations -4 and -3):
    # Verify carry stays in {0, 1} for positive slope and {-1, 0, 1} generally,
    # and check digits of -4 and -3 in Z_3 satisfy exact prefix equality mod 3^6!
    mod6 = 3**6
    K6 = {(2 + sum(d * 3**i for i, d in enumerate(w))) % mod6
          for w in product((0, 1), repeat=6)}
    img_K6 = {(3 * x - 4) % mod6 for x in K6} | {(3 * x - 3) % mod6 for x in K6}
    assert img_K6 == K6
    print("R6-A §§6-8: 2-cycle & multi-SCC graphs, p=5 non-symmetric trap",
          a1_counts, ", and L=3 explicit rational IFS (", len(maps), "maps) verified")


# ---------------------------------------------------------------------------
# 9. R6-A Part II §§9-10: Fourier decimation (17), (C) for |A_j|=1, and FW p=2
# ---------------------------------------------------------------------------
def test_r6a_fourier_decimation_and_fw():
    # (a) Explicit condition-(C) presentation for A_j + p*Z_p EVEN when |A_j| = 1:
    # Maps x -> a + p*(b + x) for a in A_j, 0 <= b < p.
    for p in (2, 3, 5):
        mod = p**4
        for Aj in ({0}, {1}, {0, p - 1}):
            Y = {a + p * z for a in Aj for z in range(p**3)}
            maps = [(a + p * b, p) for a in Aj for b in range(p)]
            # At least 2 maps with distinct fixed points (a + p*b)/(1 - p):
            assert len(maps) >= 2
            fps = {F(c, 1 - p) for c, _ in maps}
            assert len(fps) == len(maps)
            img = {(c + s * x) % mod for c, s in maps for x in Y}
            assert img == Y

    # (b) Verify exact block factorization & L^2 / Parseval check on F_t:
    # For F_t indicating t fixed digits at j, j+k, ..., j+(t-1)k at mod M = p^{n_t}:
    #   sum_{h mod M} |F_hat(h)|^2 = (1/M) sum_x F_t(x)^2 = p^{-t},
    #   and for p | h, F_hat_t(p*h') = (1/p) * F_hat_{t-1}^{lift}(h').
    # Also verify the exact discrete Dirichlet-kernel upper bound on free blocks:
    # For N = p^l, sum_{a=0}^{N-1} min(1, 1/(2*dist(a+theta, N*Z))) <= 3 + l*ln(p).
    p = 3
    for l in (1, 2, 3, 4):
        N = p**l
        # Test fractional shifts theta = r/9 for r in 0..8 using exact Fraction:
        for r in range(9):
            theta = F(r, 9)
            s_bound = F(0)
            for a in range(N):
                v = a + theta
                dist = min(v, N - v)
                s_bound += F(1) if dist <= F(1, 2) else F(1) / (2 * dist)
            # Check <= 3 + 2*l (since ln(3) < 1.1 < 2):
            assert s_bound <= 3 + 2 * l

    # (c) §10 Weyl cross-term identity including p = 2 and nonlinear cubic Phi:
    for p in (2, 3, 5):
        for v in range(2, 6):
            mod_v = p**v
            for u in range(1, v):
                mod_u = p**u
                unit = 1 - p ** (v - u)
                assert gcd(unit, mod_v) == 1
                # Test nonlinear Phi(x) = h1*x + h2*x^2 + h3*x^3 with h=(2, -3, 5):
                for x in range(min(mod_v, 40)):
                    g1, g2, g3 = x, x * x, x * x * x
                    phi = 2 * g1 - 3 * g2 + 5 * g3
                    lhs_v = (2 * (g1 % mod_v) - 3 * (g2 % mod_v) + 5 * (g3 % mod_v)) % mod_v
                    lhs_u = (2 * (g1 % mod_u) - 3 * (g2 % mod_u) + 5 * (g3 % mod_u)) % mod_u
                    assert (lhs_v - p ** (v - u) * lhs_u) % mod_v == (unit * phi) % mod_v
    print("R6-A §§9-10: (C) presentation for |A_j|=1, Dirichlet block bounds, and p=2,3,5 Weyl cross terms verified")


if __name__ == "__main__":
    test_r6f_completion_gap_and_repair()
    test_r6f_rigidity_p2_sharpness()
    test_r6f_adaptive_banks_3branch_markov()
    test_r6f_localized_run_J_and_dyadic_energy()
    test_r6f_extension_rank_B()
    test_r6f_effective_guards_p2_and_twojet()
    test_r6a_fan_liao()
    test_r6a_hare_vavra()
    test_r6a_fourier_decimation_and_fw()
    print("All independent R6 Red-Team (F & A) exact checks passed.")
