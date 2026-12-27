# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independent hostile Red-Team verifier for R12-F (R12-RT-F).

Standard library only; exact integer and Fraction arithmetic throughout.
Run with: python3 -B theory-exploration/round12/r12-redteam/verify_r12_rt_f.py
"""

from fractions import Fraction
from itertools import product
from math import gcd, isqrt, lcm

if not __debug__:
    raise RuntimeError("Run without -O so all assertions execute.")

CYCLE_O = (8, 11, 16, 13, 16, 11, 8, 13)
DISKS_13 = {0: (4, 11), 4: (6, 9)}
DISKS_11_SIMPLE = {2: (4, 5), 6: (1, 3, 6, 8)}
DISKS_2_PAIR = {8: (1, 7), 16: (7, 9)}


# ---------------------------------------------------------------------------
# Exact integer / rational helpers (built from scratch)
# ---------------------------------------------------------------------------

def ceil_frac(q: Fraction) -> int:
    """Exact ceiling of a Fraction."""
    return -((-q.numerator) // q.denominator)


def floor_frac(q: Fraction) -> int:
    """Exact floor of a Fraction."""
    return q.numerator // q.denominator


def ceil_sqrt_frac(q: Fraction) -> int:
    """Exact ceil(sqrt(q)) for nonnegative Fraction q."""
    assert q >= 0
    r = isqrt(q.numerator // q.denominator)
    while Fraction(r * r, 1) < q:
        r += 1
    while r > 0 and Fraction((r - 1) * (r - 1), 1) >= q:
        r -= 1
    return r


def floor_sqrt_frac(q: Fraction) -> int:
    """Exact floor(sqrt(q)) for nonnegative Fraction q."""
    assert q >= 0
    r = isqrt(q.numerator // q.denominator)
    while Fraction((r + 1) * (r + 1), 1) <= q:
        r += 1
    while Fraction(r * r, 1) > q:
        r -= 1
    return r


def v_p(n: int, p: int) -> int:
    """Exact p-adic valuation of nonzero integer n."""
    assert n != 0
    n = abs(n)
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def v_p_frac(q: Fraction, p: int) -> int:
    """Exact p-adic valuation of nonzero Fraction q."""
    assert q != 0
    return v_p(q.numerator, p) - v_p(q.denominator, p)


def ceil_log_3_2(target: int) -> int:
    """Exact smallest integer h >= 0 such that (3/2)^h >= target."""
    assert target >= 1
    num, den, h = 1, 1, 0
    while num < target * den:
        num *= 3
        den *= 2
        h += 1
    return h


def crt_pair(a1: int, m1: int, a2: int, m2: int) -> tuple[int, int]:
    """Exact CRT for coprime moduli m1, m2."""
    assert gcd(m1, m2) == 1
    inv = pow(m1, -1, m2)
    t = ((a2 - a1) * inv) % m2
    m = m1 * m2
    return (a1 + m1 * t) % m, m


def simplest_in_closed_interval(lo: Fraction, hi: Fraction) -> Fraction:
    """Simultaneous min-numerator/min-denominator fraction in closed [lo, hi] >= 0."""
    assert 0 <= lo <= hi
    cf_terms = []
    cur_lo, cur_hi = lo, hi
    while True:
        c = ceil_frac(cur_lo)
        if c <= cur_hi:
            res = Fraction(c, 1)
            break
        a = floor_frac(cur_lo)
        assert a >= 0 and a < cur_lo <= cur_hi < a + 1
        cf_terms.append(a)
        cur_lo, cur_hi = Fraction(1, 1) / (cur_hi - a), Fraction(1, 1) / (cur_lo - a)
    for a in reversed(cf_terms):
        res = a + Fraction(1, 1) / res
    assert lo <= res <= hi
    return res


def gauss_reduce_2d(v1: tuple[int, int], v2: tuple[int, int]) -> tuple[tuple[int, int], tuple[int, int]]:
    """Exact 2D Lagrange-Gauss lattice basis reduction (no float)."""
    def n2(v: tuple[int, int]) -> int:
        return v[0] * v[0] + v[1] * v[1]

    a, b = v1, v2
    while True:
        if n2(a) > n2(b):
            a, b = b, a
        dot = a[0] * b[0] + a[1] * b[1]
        na = n2(a)
        # Nearest integer to dot / na using exact integer arithmetic (ties -> 0 when |2*dot| == na)
        if 2 * abs(dot) <= na:
            break
        # Standard nearest integer k
        if dot >= 0:
            k = (2 * dot + na) // (2 * na)
        else:
            k = -((2 * (-dot) + na) // (2 * na))
        assert k != 0
        b_new = (b[0] - k * a[0], b[1] - k * a[1])
        assert n2(b_new) < n2(b)
        b = b_new
    assert n2(a) <= n2(b)
    assert 2 * abs(a[0] * b[0] + a[1] * b[1]) <= n2(a)
    return a, b


def delta_sq(n: int) -> Fraction:
    return Fraction(1, (n - 1) ** 2) - Fraction(1, n * n)


def build_cells(roots: list[int]) -> list[tuple[Fraction, Fraction]]:
    s = Fraction(0, 1)
    hi = Fraction(1, 1)
    out = []
    for n in roots:
        hi = min(hi, s + Fraction(1, (n - 1) ** 2))
        s += Fraction(1, n * n)
        assert s < hi
        out.append((s, hi))
    return out


# ---------------------------------------------------------------------------
# PROBE 1: X12 (10-root mod-5 price, eqs. (1)-(5), §3 infinite word, 8-cut)
# ---------------------------------------------------------------------------

def probe_1_x12() -> None:
    # 1.1 Basic cell bounds: Delta(n) < 4/n^3 and n^3 Delta(n) > 2
    for n in range(3, 400):
        d = delta_sq(n)
        assert d < Fraction(4, n ** 3)
        assert n ** 3 * d > 2

    # 1.2 Forced 5-unit deduction & exhaustive mod-5 graph for both signs and all 8 (t0, t1, t2)
    edges_by_sign_t = {}
    for sign in (1, -1):
        sign_mod = sign % 5
        union_edges = set()
        for t in (2, 3):
            # v_5(1 - t) == 0 check
            assert (1 - t) % 5 != 0
            inv_1mt = pow(1 - t, -1, 5)
            e_set = set()
            count_triples = 0
            for n0, n1, n2 in product((1, 2, 3, 4), repeat=3):
                sig = pow(n0 * n1 * n2, -2, 5)
                if sig != sign_mod:
                    continue
                count_triples += 1
                rhs = (pow(n0, -2, 5) + pow(n1, -2, 5) + pow(n2, -2, 5)) % 5
                # Forced 5-unit deduction: sum of 3 signs mod 5 is NEVER 0
                assert rhs != 0
                if sign == 1:
                    assert rhs in (3, 4)
                else:
                    assert rhs in (1, 2)
                rj = (rhs * inv_1mt) % 5
                rj3 = (t * rj) % 5
                assert rj != 0 and rj3 != 0
                e_set.add((rj, rj3))
            assert count_triples == 32
            edges_by_sign_t[(sign, t)] = e_set
            union_edges |= e_set
        if sign == 1:
            assert edges_by_sign_t[(1, 2)] == {(1, 2), (2, 4)}
            assert edges_by_sign_t[(1, 3)] == {(1, 3), (3, 4)}
            assert union_edges == {(1, 2), (1, 3), (2, 4), (3, 4)}
        else:
            assert edges_by_sign_t[(-1, 2)] == {(4, 3), (3, 1)}
            assert edges_by_sign_t[(-1, 3)] == {(4, 2), (2, 1)}
            assert union_edges == {(4, 3), (4, 2), (3, 1), (2, 1)}

        # Check all 8 combinations of (t0, t1, t2) in {2, 3}^3
        for t0, t1, t2 in product((2, 3), repeat=3):
            # 2-edge path exists iff t0 == t1 (1->2->4 or 1->3->4 for +1; 4->3->1 or 4->2->1 for -1);
            # 3-edge path NEVER exists for any of the 8 combinations!
            reach1 = {v for _, v in edges_by_sign_t[(sign, t0)]}
            reach2 = {v for u, v in edges_by_sign_t[(sign, t1)] if u in reach1}
            reach3 = {v for u, v in edges_by_sign_t[(sign, t2)] if u in reach2}
            if t0 == t1:
                assert reach2 == ({4} if sign == 1 else {1})
            else:
                assert len(reach2) == 0
            assert len(reach3) == 0

    # 1.3 Boundary witness: t == 4 mod 5 closes a 3-cycle for sigma = +1
    e_t4 = set()
    for rhs in (3, 4):
        rj = (rhs * pow(1 - 4, -1, 5)) % 5
        e_t4.add((rj, (4 * rj) % 5))
    assert (4, 1) in e_t4  # closes 1 -> 2 -> 4 -> 1

    # 1.4 Boundary witness: t == 1 mod 5 allows v_5(r_j) < 0 (breaks 5-unit deduction)
    # Example: t = 1/6 == 1 mod 5 => 1 - t = 5/6 has v_5 = +1, forcing v_5(r_j) = -1 < 0.
    t_bad = Fraction(1, 6)
    rhs_ex = Fraction(1, 1) + Fraction(1, 1) + Fraction(1, 1)  # 3 (5-unit)
    r_bad = rhs_ex / (1 - t_bad)
    assert v_p_frac(r_bad, 5) == -1

    # 1.5 Parity-switch extension: exhaustive over ALL sign sequences of lengths 2..8
    union_pos = {(1, 2), (1, 3), (2, 4), (3, 4)}
    union_neg = {(4, 2), (4, 3), (2, 1), (3, 1)}
    for K in range(2, 9):
        for signs in product((1, -1), repeat=K):
            # DP for existence of length-K path in the union graph
            states = {1, 2, 3, 4}
            for s in signs:
                E = union_pos if s == 1 else union_neg
                states = {v for u, v in E if u in states}
            path_exists = bool(states)
            # Check internal boundaries m = 1 .. K-1
            odd_nonswitch = any(signs[m - 1] == signs[m] for m in range(1, K) if m % 2 == 1)
            even_nonswitch = any(signs[m - 1] == signs[m] for m in range(1, K) if m % 2 == 0)
            both_parities_nonswitch = odd_nonswitch and even_nonswitch
            assert path_exists == (not both_parities_nonswitch)

    # Explicitly verify alternating-pair 4-cycle 1 -> 2 -> 4 -> 3 -> 1 on (+, +, -, -)
    cyc_path = [1, 2, 4, 3, 1]
    cyc_signs = [1, 1, -1, -1]
    for u, v, s in zip(cyc_path, cyc_path[1:], cyc_signs):
        assert (u, v) in (union_pos if s == 1 else union_neg)

    # 1.6 Mod-5 solubility iff statement (line 76) for K = 3 and K = 4
    for K in (3, 4):
        for Bs in product((1, 2, 3, 4), repeat=K):
            for ts in product((2, 3), repeat=K):
                # Direct brute-force check over all (r_0, ..., r_K) in (Z/5Z)^(K+1)
                solvable = False
                for r0 in range(5):
                    rs = [r0]
                    ok = True
                    for m in range(K):
                        if ((1 - ts[m]) * rs[-1] - Bs[m]) % 5 != 0:
                            ok = False
                            break
                        rs.append((ts[m] * rs[-1]) % 5)
                    if ok:
                        solvable = True
                        break
                # Condition: u_m = B_m / (1 - t_m) mod 5, t_m * u_m == u_{m+1} mod 5 at internal joins
                us = [(Bs[m] * pow(1 - ts[m], -1, 5)) % 5 for m in range(K)]
                join_cond = all((ts[m] * us[m] - us[m + 1]) % 5 == 0 for m in range(K - 1))
                assert solvable == join_cond

    # 1.7 Section 3 concrete ratios in [6/5, 99/50]
    lo_b, hi_b = Fraction(6, 5), Fraction(99, 50)
    rat_3 = (Fraction(3, 2), Fraction(7, 5), Fraction(10, 7))
    rat_7 = (Fraction(19, 10), Fraction(19, 10), Fraction(700, 361))
    assert rat_3[0] * rat_3[1] * rat_3[2] == 3
    assert rat_7[0] * rat_7[1] * rat_7[2] == 7
    for x in rat_3 + rat_7:
        assert lo_b <= x <= hi_b

    # 1.8 Inclusion-exclusion lower bound sanity check on concrete prime products
    primes_small = [2, 3, 5, 7, 11]
    for k in range(1, len(primes_small) + 1):
        ps = primes_small[:k]
        B = 1
        for p in ps:
            B *= p
        L = 2 ** (2 * k + 3)
        X = 10007
        actual = sum(1 for x in range(X + 1, X + L + 1) if gcd(x, B) == 1)
        exact_density = Fraction(1, 1)
        for p in ps:
            exact_density *= Fraction(p - 1, p)
        assert actual >= L * exact_density - (1 << k)
        assert actual >= Fraction(L, 1 << k) - (1 << k)

    # 1.9 Multi-triple aperiodic construction (4 triples = 13 roots, m = (3, 7, 7, 3))
    # Test BOTH D = 2**160 (5-unit scale) AND D = 25 * 2**160 (5 | W_0, testing no a priori 5-integrality!)
    for D_mult in (1, 25):
        D = D_mult * (2 ** 160)
        T = Fraction(D, 1)
        avoid = 10 * D
        schedule = (3, 7, 7, 3)
        roots = []
        triples = []
        for m in schedule:
            l0, l1, l2 = rat_3 if m == 3 else rat_7
            T1 = Fraction(floor_sqrt_frac(T ** 3 / l0), 1)
            T2 = Fraction(floor_sqrt_frac(T1 ** 3 / l1), 1)
            T3 = Fraction(floor_sqrt_frac(T2 ** 3 / l2), 1)
            # Pick a, b, c just above targets, coprime to avoid
            facs = []
            for target_sq in (T * T1 / T2, T * T2 / T1, T1 * T2 / T):
                cand = floor_sqrt_frac(target_sq) + 1
                while gcd(cand, avoid) != 1:
                    cand += 1
                facs.append(cand)
                avoid *= cand
            a, b, c = facs
            assert gcd(a, b) == 1 and gcd(a, c) == 1 and gcd(b, c) == 1
            assert gcd(a * b * c, 10) == 1
            roots.extend([a * b, a * c, b * c])
            triples.append((a, b, c, m))
            T = T3
        # Add 13th root (successor of 4th triple); deliberately make it divisible by 5 when D_mult == 25
        # to prove n_{i+9} does NOT need to be a 5-unit!
        last_root = int(T)
        if D_mult == 25:
            last_root += (5 - last_root % 5) % 5
            assert last_root % 5 == 0
        roots.append(last_root)

        # Strict greedy condition (n_{h+1} - 1)^(-2) < Delta(n_h) everywhere
        for n_prev, n_next in zip(roots, roots[1:]):
            assert Fraction(1, (n_next - 1) ** 2) < delta_sq(n_prev)

        I = build_cells(roots)
        # Compute LCM scale W_h = lcm(D, roots[:h])^2
        Ws = []
        cur_M = D
        for h in range(len(roots) + 1):
            Ws.append(cur_M * cur_M)
            if h < len(roots):
                cur_M = lcm(cur_M, roots[h])

        # Verify A_j = (abc)^2 = n_j n_{j+1} n_{j+2}, 5-unit A_j, and Y_{j+3}/Y_j close to m_j
        Es = {}
        for idx, (a, b, c, m) in enumerate(triples):
            j = 3 * idx
            Aj = Ws[j + 3] // Ws[j]
            assert Aj == (a * b * c) ** 2 == roots[j] * roots[j + 1] * roots[j + 2]
            assert Aj % 5 in (1, 4)
            assert (m * pow(Aj, -1, 5)) % 5 in (2, 3)
            # Check Y_{j+3}/Y_j = m_j + O(T_j^{-1/16}); at T_0 = 2^160, T_0^{-1/16} = 2^{-10}
            Yj = Fraction(Ws[j], roots[j] ** 2)
            Yj3 = Fraction(Ws[j + 3], roots[j + 3] ** 2)
            ratio_Y = Yj3 / Yj
            assert abs(ratio_Y - m) < Fraction(1, 1000)
            # Compute eq. (1) error E_j with d_j = 1
            Ej = Ws[j] * (
                abs(Fraction(Aj, roots[j + 3] ** 2) - Fraction(m, roots[j] ** 2))
                + Aj * delta_sq(roots[j + 3])
                + m * delta_sq(roots[j])
            )
            assert 0 < Ej < 1
            Es[j] = Ej

        # Test both overlapping 10-root windows i = 0, 3 (rates (3,7,7) and (7,7,3))
        for i in (0, 3):
            E_win = max(Es[i], Es[i + 3], Es[i + 6])
            price = ceil_frac(Fraction(1, 1) / E_win)
            assert price > 1000
            lo, hi = I[i + 9]
            # Test multiple rationals in I_{i+9}: left endpoint, right endpoint, midpoint,
            # AND a rational inside (lo, hi) with negative 5-adic valuation!
            mid = (lo + hi) / 2
            # Construct a rational in (lo, hi) whose denominator has a higher power of 5 than W_i
            step5 = Fraction(1, 5 ** (v_p(Ws[i], 5) + 4) * max(1, ceil_frac(Fraction(4, 1) / (hi - lo))))
            # Make sure v_5(z_neg5) < -v_5(Ws[i]) so even W_i*z_neg5 is NOT 5-integral
            # Wait: z_neg5 = lo + step5 -> if v_5(lo) > v_5(step5), v_5(z_neg5) == v_5(step5) < 0
            k_pow = max(v_p(lo.denominator, 5), v_p(Ws[i], 5)) + 5
            # Choose m_scale so 1 / (5^k_pow * m_scale) < (hi - lo) / 2 and 5 nmid m_scale
            denom_need = ceil_frac(Fraction(2, 1) / ((hi - lo) * (5 ** k_pow)))
            if denom_need % 5 == 0:
                denom_need += 1
            z_neg5 = lo + Fraction(1, (5 ** k_pow) * denom_need)
            assert lo < z_neg5 < hi
            assert v_p_frac(z_neg5, 5) == -k_pow < 0
            assert v_p_frac(Ws[i] * z_neg5, 5) < 0

            for z in (lo, hi, mid, z_neg5):
                # Check eq. (2) directly with ACTUAL remaining denominators q_j = den(W_j z)
                vals = []
                for j in (i, i + 3, i + 6):
                    qj = (Ws[j] * z).denominator
                    rj = z - sum(Fraction(1, roots[h] ** 2) for h in range(j))
                    rj3 = z - sum(Fraction(1, roots[h] ** 2) for h in range(j + 3))
                    Aj = Ws[j + 3] // Ws[j]
                    mj = triples[j // 3][3]
                    hj = qj * Ws[j] * (Aj * rj3 - mj * rj)
                    assert hj.denominator == 1
                    assert abs(hj) <= qj * Es[j]
                    vals.append((hj, Es[j] * qj))
                assert any(h != 0 for h, _ in vals)
                assert max(v for _, v in vals) >= 1
                assert (Ws[i] * z).denominator >= price
                assert z.denominator >= (Ws[i] * z).denominator >= price

            # Check 8-cut localization on i = 0 (compute exact c_h = C(h, h+2) for h = 0..7)
            if i == 0 and D_mult == 1:
                ys = []
                cs = []
                for h in range(8):
                    lo_h, hi_h = I[h + 2]
                    z_sc = simplest_in_closed_interval(Ws[h] * lo_h, Ws[h] * hi_h)
                    ys.append(z_sc / Ws[h])
                    cs.append(z_sc.denominator)
                # Either there is an adjacent change satisfying eq. (4), or all coincide and eq. (2) fires
                adj_change = False
                for a in range(7):
                    if ys[a] != ys[a + 1]:
                        adj_change = True
                        L_ab = lcm(cs[a] // gcd(cs[a], Ws[a + 1] // Ws[a]), cs[a + 1])
                        assert L_ab * Ws[a + 1] * (I[a + 2][1] - I[a + 2][0]) >= 1
                        assert cs[a] * cs[a + 1] * Ws[a + 1] * delta_sq(roots[a + 2]) >= 1
                if not adj_change:
                    assert max(Es[j] * cs[j] for j in (0, 3, 6)) >= 1

    # 1.9b D = 1 fresh-triple realization (matching §3 exact D = 1 setup)
    D_one = 1
    T = Fraction(2 ** 160, 1)
    avoid = 10
    roots_d1 = []
    triples_d1 = []
    for m in (3, 7, 3):
        l0, l1, l2 = rat_3 if m == 3 else rat_7
        T1 = Fraction(floor_sqrt_frac(T ** 3 / l0), 1)
        T2 = Fraction(floor_sqrt_frac(T1 ** 3 / l1), 1)
        T3 = Fraction(floor_sqrt_frac(T2 ** 3 / l2), 1)
        facs = []
        for target_sq in (T * T1 / T2, T * T2 / T1, T1 * T2 / T):
            cand = floor_sqrt_frac(target_sq) + 1
            while gcd(cand, avoid) != 1:
                cand += 1
            facs.append(cand)
            avoid *= cand
        a, b, c = facs
        roots_d1.extend([a * b, a * c, b * c])
        triples_d1.append((a, b, c, m))
        T = T3
    roots_d1.append(int(T))
    I_d1 = build_cells(roots_d1)
    Ws_d1 = []
    cur_M = D_one
    for h in range(len(roots_d1) + 1):
        Ws_d1.append(cur_M * cur_M)
        if h < len(roots_d1):
            cur_M = lcm(cur_M, roots_d1[h])
    assert Ws_d1[0] == 1
    Es_d1 = {}
    for idx, (a, b, c, m) in enumerate(triples_d1):
        j = 3 * idx
        Aj = Ws_d1[j + 3] // Ws_d1[j]
        assert Aj == (a * b * c) ** 2
        Yj = Fraction(Ws_d1[j], roots_d1[j] ** 2)
        Yj3 = Fraction(Ws_d1[j + 3], roots_d1[j + 3] ** 2)
        assert abs(Yj3 / Yj - m) < Fraction(1, 1000)
        Ej = Ws_d1[j] * (
            abs(Fraction(Aj, roots_d1[j + 3] ** 2) - Fraction(m, roots_d1[j] ** 2))
            + Aj * delta_sq(roots_d1[j + 3])
            + m * delta_sq(roots_d1[j])
        )
        assert 0 < Ej < 1
        Es_d1[j] = Ej
    mid_d1 = (I_d1[9][0] + I_d1[9][1]) / 2
    assert max(Es_d1[j] * (Ws_d1[j] * mid_d1).denominator for j in (0, 3, 6)) >= 1

    # 1.9c Non-fresh-triple X12 test with sigma = -1 and d_j > 1 (product scale)
    roots_neg = []
    cur_n = 11
    for j_blk in range(3):
        # Pick 3 roots congruent to (1, 1, 2) mod 5 => prod n^{-2} == 1*1*(-1) == -1 mod 5
        for target_r in (1, 1, 2):
            cand = cur_n
            while cand % 5 != target_r:
                cand += 1
            roots_neg.append(cand)
            cur_n = ceil_sqrt_frac(Fraction(cand ** 3, 1)) + 5
    roots_neg.append(cur_n)
    for n_prev, n_next in zip(roots_neg, roots_neg[1:]):
        assert Fraction(1, (n_next - 1) ** 2) < delta_sq(n_prev)
    I_neg = build_cells(roots_neg)
    Ws_neg = [1]
    for n in roots_neg:
        Ws_neg.append(Ws_neg[-1] * n * n)
    # Choose d_j in {2, 3, 4} (5-units, > 1) and m_j so t_j = m_j / (d_j A_j) in {2, 3} mod 5
    dm_choices = []
    Es_neg = {}
    for idx, dj in enumerate((2, 3, 4)):
        j = 3 * idx
        Aj = Ws_neg[j + 3] // Ws_neg[j]
        assert Aj % 5 == 4  # since sigma_j = -1 => prod n_h^2 == -1 == 4 mod 5
        t_want = 2 if idx % 2 == 0 else 3
        mj = (t_want * dj * Aj) % 5
        if mj == 0:
            mj = 5
        # Make mj an arbitrary positive integer in the right residue class
        mj += 5 * (idx + 1)
        assert (mj * pow(dj * Aj, -1, 5)) % 5 == t_want
        dm_choices.append((dj, mj))
        Ej = Ws_neg[j] * (
            abs(Fraction(dj * Aj, roots_neg[j + 3] ** 2) - Fraction(mj, roots_neg[j] ** 2))
            + dj * Aj * delta_sq(roots_neg[j + 3])
            + mj * delta_sq(roots_neg[j])
        )
        assert Ej > 0
        Es_neg[j] = Ej
    for z in (I_neg[9][0], I_neg[9][1], (I_neg[9][0] + I_neg[9][1]) / 2):
        vals = []
        for idx, (dj, mj) in enumerate(dm_choices):
            j = 3 * idx
            qj = (Ws_neg[j] * z).denominator
            rj = z - sum(Fraction(1, roots_neg[h] ** 2) for h in range(j))
            rj3 = z - sum(Fraction(1, roots_neg[h] ** 2) for h in range(j + 3))
            Aj = Ws_neg[j + 3] // Ws_neg[j]
            hj = qj * Ws_neg[j] * (dj * Aj * rj3 - mj * rj)
            assert hj.denominator == 1 and abs(hj) <= qj * Es_neg[j]
            vals.append((hj, Es_neg[j] * qj))
        assert any(h != 0 for h, _ in vals)
        assert max(v for _, v in vals) >= 1

    # 1.10 Exact algebraic verification of 3/10 slope function f(g) = ((9/2)g - 6)/(1 + g)
    f_slope = lambda g: (Fraction(9, 2) * g - 6) / (1 + g)
    assert f_slope(Fraction(3, 2)) == Fraction(3, 10)
    assert f_slope(Fraction(2, 1)) > f_slope(Fraction(3, 2))
    print("[RT-F PROBE 1] X12 eqs. (1)-(5), forced 5-unit, mod-5 graph/parity-switch/iff, §3 construction: PASS")


# ---------------------------------------------------------------------------
# PROBE 2: §4 Square controls (A2 unit repair, X4 boundaries, B4 plateau)
# ---------------------------------------------------------------------------

def probe_2_square_controls() -> None:
    # 2.1 R10-X A2 unit repair vs genuine 1/101 control
    for repair in (0, 1):
        W = [101]
        U = [1]
        ns = []
        steps = 12
        for i in range(steps):
            n = ceil_sqrt_frac(Fraction(W[-1], U[-1]))
            assert n >= 11
            assert U[-1] * (n - 1) ** 2 < W[-1] <= U[-1] * n * n
            ns.append(n)
            U_next = n * n * U[-1] - W[-1] + repair
            W_next = W[-1] * n * n
            assert U_next >= 1
            if repair == 1:
                # Verify upper margin and next ratio bound < Delta(n) + 1/(n^2 (n-1)^2) < 5/n^3
                margin = Fraction(W[-1], (n - 1) ** 2) - U[-1]
                assert margin >= Fraction(1, (n - 1) ** 2) > Fraction(1, n * n - 1)
                next_ratio = Fraction(U_next, W_next)
                assert next_ratio < delta_sq(n) + Fraction(1, n * n * (n - 1) ** 2) < Fraction(5, n ** 3)
            U.append(U_next)
            W.append(W_next)
        # Strict monotonicity of roots from 11
        assert all(a < b for a, b in zip(ns, ns[1:]))
        I = build_cells(ns)
        ratios = []
        changes = 0
        prev_y = None
        for i in range(steps - 2):
            lo, hi = I[i + 2]
            z_sc = simplest_in_closed_interval(W[i] * lo, W[i] * hi)
            y_i, c_i = z_sc / W[i], z_sc.denominator
            if repair == 0:
                assert y_i == Fraction(1, 101) and c_i == 1
            else:
                # Check scaled width o(n_i^{-2}) and c_i / n_i^2 -> 1^-
                scaled_w = W[i] * (hi - lo)
                if i >= 2:
                    assert scaled_w < Fraction(1, ns[i] ** 2)
                ratios.append(Fraction(c_i, ns[i] ** 2))
                if i >= 4:
                    assert Fraction(99, 100) < Fraction(c_i, ns[i] ** 2) <= 1
            if prev_y is not None and y_i != prev_y:
                changes += 1
            prev_y = y_i
        if repair == 0:
            assert changes == 0
        else:
            assert changes == steps - 3
            assert ratios[-1] > Fraction(999999, 1000000)

    # 2.2 X4 3-integrality boundary, pairwise lifting, non-3-integral 1/9 witness, gaps 81
    # Mod 27 translates for gaps 36 with roots 1 mod 27
    s0 = {(0 + 9 * t * t) % 27 for t in range(27)}
    s1 = {(36 + 9 * t * t) % 27 for t in range(27)}
    s2 = {(72 + 9 * t * t) % 27 for t in range(27)}
    assert s0 == {0, 9} and s1 == {9, 18} and s2 == {18, 0}
    assert (s0 & s1) == {9} and (s1 & s2) == {18} and (s2 & s0) == {0}
    assert (s0 & s1 & s2) == set()

    # Exact square lifting mod 3^10 for all 3 pairs using (3(d+1)/2)^2 - (3(d-1)/2)^2 = 9d
    M3 = 3 ** 10
    inv2 = pow(2, -1, M3)

    def is_sq_mod_3k(val: int, mod: int) -> bool:
        val %= mod
        if val == 0:
            return True
        k = v_p(val, 3)
        if k % 2 == 1:
            return False
        u = (val // (3 ** k)) % 3
        return u == 1

    # Verify Hensel square criterion mod 3^6 explicitly against brute force first
    M_bf = 3 ** 6
    bf_sq = {(x * x) % M_bf for x in range(M_bf)}
    for val in range(M_bf):
        assert is_sq_mod_3k(val, M_bf) == (val in bf_sq)

    for u, v in ((0, 36), (36, 72), (0, 72)):
        d = (v - u) // 9
        a = (3 * (d + 1) * inv2) % M3
        b = (3 * (d - 1) * inv2) % M3
        assert (a * a - b * b) % M3 == (v - u) % M3
        post_u = (a * a) % M3
        post_v = (b * b) % M3
        assert (post_u - (v - u)) % M3 == post_v
        # Adding ANY 3-unit root debit n^{-2} == 1 mod 3 gives a square mod 3^10
        for root_mod in (1, 2, 4, 5, 7, 8):
            debit = pow(root_mod, -2, M3)
            assert is_sq_mod_3k(post_u + debit, M3)
            assert is_sq_mod_3k(post_v + debit, M3)

    # Non-3-integral witness R_{a+1} = 1/9: multiply by 9 => 1 - 9*36*j and + 9*n^{-2}
    for j in range(25):
        post_scaled = (1 - 9 * 36 * j) % M3
        assert is_sq_mod_3k(post_scaled, M3)
        for root_mod in (1, 2, 4, 5, 7, 8):
            in_scaled = (post_scaled + 9 * pow(root_mod, -2, M3)) % M3
            assert is_sq_mod_3k(in_scaled, M3)

    # Gaps 81 with roots 1 mod 81 and initial post-state 9
    for j in range(25):
        post = (9 - 81 * j) % M3
        assert is_sq_mod_3k(post, M3)
        for r_81 in (1, 82, 163):
            debit = pow(r_81, -2, M3)
            assert is_sq_mod_3k(post + debit, M3)

    # 2.3 R11-X B4 plateau mismatch witness (line 150)
    D_b4 = 21
    roots_b4 = [13, 34, 221, 3509]
    x_star = Fraction(1, 147)
    y_star = Fraction(20932, 3076983)
    I_b4 = build_cells(roots_b4)
    # Check both in I_2, only y_star in I_3
    assert I_b4[2][0] < x_star < I_b4[2][1]
    assert I_b4[2][0] < y_star < I_b4[2][1]
    assert I_b4[3][0] < y_star < I_b4[3][1]
    assert not (I_b4[3][0] <= x_star <= I_b4[3][1])
    M2 = lcm(D_b4, 13, 34)
    M3_b4 = lcm(M2, 221)
    assert M2 == M3_b4 == 9282  # plateau t_2 == 1
    H2 = 21
    H3 = lcm(H2, gcd(M2, 221))
    assert H3 == 4641
    assert (H2 * H2 * x_star).denominator == 1
    assert (H3 * H3 * y_star).denominator == 1
    print("[RT-F PROBE 2] A2 unit repair, X4 boundaries (3-integral, 1/9, gaps-81), B4 plateau: PASS")


# ---------------------------------------------------------------------------
# PROBE 3: O12 (cylinders, guards, moduli, weight-halving, eq. (7), §6 packet)
# ---------------------------------------------------------------------------

def phase_ar(idx: int) -> tuple[int, int]:
    return CYCLE_O[idx % 8], CYCLE_O[(idx + 1) % 8]


def lift_inverse_p(target: int, target_mod: int, disk_res: int, disk_step: int,
                   fwd_fn, p: int) -> tuple[int, int]:
    """Independent p-adic Hensel-style lift via step-by-step digit search."""
    x = disk_res
    step = disk_step
    cur_mod = 2 if p == 2 else 1
    if p == 2:
        assert fwd_fn(x, cur_mod) == target % cur_mod
    while cur_mod < target_mod:
        cur_mod *= p
        hits = []
        for d in range(p):
            cand = x + d * step
            if fwd_fn(cand, cur_mod) == target % cur_mod:
                hits.append(cand)
        assert len(hits) == 1, f"expected unique lift, got {len(hits)}"
        x = hits[0]
        step *= p
    return x % step, step


def inv_odd_block(y: int, y_mod: int, p: int, start_phase: int, length: int, disk_res: int) -> tuple[int, int]:
    """Invert a simple odd-prime block of given length ending at a p-head."""
    def fwd(x: int, mod: int) -> int:
        work_mod = mod * p
        cur = x % work_mod
        for off in range(length):
            a, r = phase_ar(start_phase + off)
            if a == p:
                assert off == length - 1
                assert (cur + r) % p == 0
                return (cur * ((cur + r) // p)) % mod
            cur = (cur * (cur + r) * pow(a, -1, work_mod)) % work_mod
        raise AssertionError("No p-head reached")
    return lift_inverse_p(y, y_mod, disk_res, p, fwd, p)


def inv_2_pair(y: int, y_mod: int, odd_phase: int, disk_res: int) -> tuple[int, int]:
    """Invert an odd-phase 2-adic pair (a, R, c) with choice disk_res mod R."""
    a, R = phase_ar(odd_phase)
    _, c = phase_ar(odd_phase + 1)
    assert R in (8, 16) and disk_res in DISKS_2_PAIR[R]

    def fwd(x: int, mod: int) -> int:
        work_mod = mod * R
        v = (x * (x + R) * pow(a, -1, work_mod)) % work_mod
        assert (v + c) % R == 0
        return (v * ((v + c) // R)) % mod
    return lift_inverse_p(y, y_mod, disk_res, R, fwd, 2)


def inv_2_guard(y: int, y_mod: int) -> tuple[int, int]:
    """Invert phase-0 2-guard 13 mod 16: b1 = b0(b0 + 11)/8."""
    def fwd(x: int, mod: int) -> int:
        assert (x + 11) % 8 == 0
        return (x * ((x + 11) // 8)) % mod
    return lift_inverse_p(y, y_mod, 13, 16, fwd, 2)


def ordinary_replay_verify(b0: int, num_rows: int) -> int:
    """Strictly verify num_rows of ordinary odd greedy steps on cycle O."""
    b = b0
    for idx in range(num_rows):
        a, r = phase_ar(idx)
        assert b > 3 * a and b % 2 == 1 and gcd(b, a) == 1
        # Least odd n >= b / a
        n = (b + a - 1) // a
        if n % 2 == 0:
            n += 1
        assert a * n - b == r
        assert gcd(r, b * n) == 1
        b = b * n
    return b


def unique_short_reduced_fraction(x: int, M: int) -> tuple[int, int] | None:
    """Find the unique reduced fraction (u, v) with v>0, gcd(|u|,v)=1, gcd(v,M)=1, u=xv mod M, u^2+v^2<=M/4."""
    a, _ = gauss_reduce_2d((M, 0), (x % M, 1))
    u, v = a
    if v < 0:
        u, v = -u, -v
    if v == 0:
        return None
    if gcd(abs(u), v) != 1:
        return None
    if 4 * (u * u + v * v) > M:
        return None
    # Automatic consequence: gcd(v, M) == 1
    assert gcd(v, M) == 1
    assert (u - x * v) % M == 0
    return (u, v)


def popcount_parity(n: int) -> int:
    return n.bit_count() & 1


def probe_3_o12() -> None:
    # 3.1 Verify C1 tables, non-simple derivative failure at 10 (11, phase 6), and 2-pairs
    expected_tables = [
        (13, 0, [4, 11], []),
        (13, 4, [6, 9], []),
        (11, 2, [4, 5], []),
        (11, 6, [1, 3, 6, 8], [10]),
    ]
    for p, start, exp_simple, exp_other in expected_tables:
        got_simple, got_other = [], []
        for b0 in range(1, p):
            x = b0
            is_simple = True
            for off in range(4):
                a, r = phase_ar(start + off)
                if (2 * x + r) % p == 0:
                    is_simple = False
                if a == p:
                    if x != 0 and (x + r) % p == 0:
                        (got_simple if is_simple else got_other).append(b0)
                else:
                    x = (x * (x + r) * pow(a, -1, p)) % p
        assert got_simple == exp_simple and got_other == exp_other

    # Verify 11-guards at later laps: {1, 8} -> 2 -> 6 and {3, 6} -> 9 -> 6, both simple
    inv8_11 = pow(8, -1, 11)
    inv13_11 = pow(13, -1, 11)
    for b6, exp_guard in ((1, 2), (8, 2), (3, 9), (6, 9)):
        # phase 6: (8, 13)
        assert (2 * b6 + 13) % 11 != 0
        b7 = (b6 * (b6 + 13) * inv8_11) % 11
        # phase 7: (13, 8)
        assert (2 * b7 + 8) % 11 != 0
        b0 = (b7 * (b7 + 8) * inv13_11) % 11
        assert b0 == exp_guard
        # phase 0: (8, 11)
        assert (2 * b0 + 11) % 11 != 0
        b1 = (b0 * (b0 + 11) * inv8_11) % 11
        assert b1 == 6
        # phase 1: (11, 16)
        assert (b1 + 16) % 11 == 0
        assert (2 * b1 + 16) % 11 != 0

    # Verify 2-pairs for phases 1, 3, 5, 7
    for ph in (1, 3, 5, 7):
        a, R = phase_ar(ph)
        _, c = phase_ar(ph + 1)
        hits = [x for x in range(1, R, 2) if (x * (x + R) - a * (R - c)) % (2 * R) == 0]
        assert tuple(hits) == DISKS_2_PAIR[R]
        # Verify phase 7 pair lands on 13 mod 16 at phase 0
        if ph == 7:
            for x in hits:
                v = (x * (x + R) * pow(a, -1, 2 * R)) % (2 * R)
                assert v == 13

    # 3.2 Exhaustive bijection & exact valuation-loss check for EVERY disk type
    # Prime 11 guards 2 and 9 (phase 0 -> 2, loss 1 digit, test k = 2 -> 11^2 = 121 outputs)
    for g11 in (2, 9):
        outs = set()
        for t in range(11 * 11):
            b0 = g11 + 11 * t
            b1 = (b0 * (b0 + 11) * pow(8, -1, 11 ** 3)) % (11 ** 3)
            assert (b1 + 16) % 11 == 0
            b2 = (b1 * ((b1 + 16) // 11)) % (11 ** 2)
            outs.add(b2)
        assert len(outs) == 11 * 11

    # Prime 2 guard (13 mod 16, loss 3 bits, test m = 5 -> 2^4 = 16 odd outputs mod 32)
    outs2 = set()
    for t in range(16):
        b0 = 13 + 16 * t
        b1 = (b0 * ((b0 + 11) // 8)) % 32
        assert b1 % 2 == 1
        outs2.add(b1)
    assert len(outs2) == 16

    # Prime 2 pairs for BOTH choices at all 4 odd phases (m = 4 -> 8 odd outputs mod 16)
    for ph in (1, 3, 5, 7):
        a, R = phase_ar(ph)
        _, c = phase_ar(ph + 1)
        m_out = 16
        for d_res in DISKS_2_PAIR[R]:
            outs_p = set()
            for t in range(m_out // 2):
                x = d_res + R * t
                v = (x * (x + R) * pow(a, -1, R * m_out)) % (R * m_out)
                assert (v + c) % R == 0
                w = (v * ((v + c) // R)) % m_out
                assert w % 2 == 1
                outs_p.add(w)
            assert len(outs_p) == m_out // 2

    # 3.3 Exhaustive uniqueness check for reduced fraction with u^2 + v^2 <= M/4
    for M_test in (169, 256, 363):
        for x_test in range(M_test):
            found = []
            bound = isqrt(M_test // 4)
            for v in range(1, bound + 1):
                if gcd(v, M_test) != 1:
                    continue
                for u in range(-bound, bound + 1):
                    if u * u + v * v <= M_test // 4 and gcd(abs(u), v) == 1 and (u - x_test * v) % M_test == 0:
                        found.append((u, v))
            assert len(found) <= 1
            algo_hit = unique_short_reduced_fraction(x_test, M_test)
            if found:
                assert algo_hit == found[0]
            else:
                assert algo_hit is None

    # 3.4 Exact arrival sum bound < 1/(8B) for B in {1, 2, 5, 10} and t = 1..200
    for B in (1, 2, 5, 10):
        for t in range(1, 201):
            arr = sum(Fraction(4, 128 * B * (min(s + 1, t - s) ** 2)) for s in range(t))
            assert arr < Fraction(1, 8 * B)

    # 3.5 Full O12 Online Game runner with ARBITRARY nonperiodic 2/11 companions and ANY B >= 1
    def run_o12_stress(B: int, total_laps: int, mode: str) -> tuple[list[tuple[int, int]], dict]:
        """Run O12 online algorithm with nonperiodic 2/11 companions and verify every invariant."""
        # Pre-specify nonperiodic 2-pairs and 11-blocks (using §6 digit-sum parity rule)
        # Lap t_idx (0-based):
        #   11: block indices 2*t_idx (phase 2 in {4, 5}), 2*t_idx + 1 (phase 6 in {1, 3})
        #   2: pair indices 4*t_idx + r (r=0,1,2,3 -> phases 1,3,5,7)
        stream_11 = []
        guards_11 = [9]  # lap 0 starts with guard 9 mod 11
        stream_2 = []
        for lap in range(total_laps):
            c11_ph2 = (4, 5)[popcount_parity(2 * lap)]
            c11_ph6 = (1, 3)[popcount_parity(2 * lap + 1)]
            stream_11.append((c11_ph2, c11_ph6))
            guards_11.append(2 if c11_ph6 in (1, 8) else 9)
            p2 = (
                (7, 9)[popcount_parity(4 * lap + 0)],
                (7, 9)[popcount_parity(4 * lap + 1)],
                (1, 7)[popcount_parity(4 * lap + 2)],
                (1, 7)[popcount_parity(4 * lap + 3)],
            )
            stream_2.append(p2)
        # Confirm both 11-guards (2 and 9) are genuinely exercised
        assert 2 in guards_11[:-1] and 9 in guards_11[:-1]

        # Build non-reserved 13 symbols according to mode
        bits_13: list[tuple[int, int]] = []
        alive = []  # list of (s, kind, u, v, weight, born_t, h_ctrl)
        peak_mass = Fraction(0, 1)
        group_end_masses = []
        prev_group_mass = Fraction(0, 1)
        sharp_checked_starts = set()
        latest_windows = {}

        def compute_2_11_suffixes(t_done: int) -> dict[int, tuple[int, int]]:
            """Compute (z_2_11, mod_2_11) for all windows [s, t_done), 0 <= s < t_done."""
            out = {}
            x2, m2 = 1, 2
            y11, h11 = 0, 1
            for s in range(t_done - 1, -1, -1):
                # Pull back 2-pairs for lap s: phases 7, 5, 3, 1
                p2 = stream_2[s]
                x2, m2 = inv_2_pair(x2, m2, 7, p2[3])
                x2, m2 = inv_2_pair(x2, m2, 5, p2[2])
                x2, m2 = inv_2_pair(x2, m2, 3, p2[1])
                x2, m2 = inv_2_pair(x2, m2, 1, p2[0])
                z2, t2 = inv_2_guard(x2, m2)
                # Pull back 11-blocks for lap s: phases 6, 2
                c11_2, c11_6 = stream_11[s]
                y11, h11 = inv_odd_block(y11, h11, 11, 6, 4, c11_6)
                y11, h11 = inv_odd_block(y11, h11, 11, 2, 4, c11_2)
                w11, v11 = inv_odd_block(y11, h11, 11, 0, 2, guards_11[s])
                k = t_done - s
                assert t2 == 2 ** (4 + 10 * k)
                assert v11 == 11 ** (1 + 2 * k)
                out[s] = crt_pair(z2, t2, w11, v11)
            return out

        def compute_windows_with_13(t_done: int, cand_13: list[tuple[int, int]],
                                    suf_2_11: dict[int, tuple[int, int]]) -> dict[int, tuple[tuple[int, int], tuple[int, int]]]:
            win = {}
            x13, m13 = 0, 1
            for s in range(t_done - 1, -1, -1):
                b0, b1 = cand_13[s]
                x13, m13 = inv_odd_block(x13, m13, 13, 4, 4, DISKS_13[4][b1])
                x13, m13 = inv_odd_block(x13, m13, 13, 0, 4, DISKS_13[0][b0])
                k = t_done - s
                assert m13 == 169 ** k
                z211, m211 = suf_2_11[s]
                xj, mj = crt_pair(z211, m211, x13, m13)
                assert mj == (2 ** (4 + 10 * k)) * (11 ** (1 + 2 * k)) * (13 ** (2 * k))
                win[s] = ((x13, m13), (xj, mj))
            return win

        for t in range(1, total_laps + 1):
            lap_idx = t - 1
            is_reserved = (t % B == 0)
            suf_2_11 = compute_2_11_suffixes(t)

            if mode == "packet_B5":
                assert B == 5
                j_grp = lap_idx // 5
                pos_in_grp = lap_idx % 5
                u_j = popcount_parity(j_grp)
                v_j = (j_grp * 7 + 3) % 2  # arbitrary free bit
                # Packet: 1, 0, 0, 0, 1, u_j, 1, v_j, 1, w_j
                if pos_in_grp == 0:
                    fixed_pair = (1, 0)
                elif pos_in_grp == 1:
                    fixed_pair = (0, 0)
                elif pos_in_grp == 2:
                    fixed_pair = (1, u_j)
                elif pos_in_grp == 3:
                    fixed_pair = (1, v_j)
                else:
                    fixed_pair = (1, None)
            elif mode == "b1_nonperiodic":
                assert B == 1
                fixed_pair = (popcount_parity(t), None)
            elif mode == "b2_adversarial":
                assert B == 2
                if not is_reserved:
                    fixed_pair = ((lap_idx * 3 + 1) % 2, (lap_idx * 5 + 2) % 2)
                else:
                    fixed_pair = ((lap_idx + 1) % 2, None)
            else:
                raise ValueError(mode)

            if not is_reserved:
                assert fixed_pair[1] is not None
                bits_13.append(fixed_pair)
                windows = compute_windows_with_13(t, bits_13, suf_2_11)
                # Step 1: drop inconsistent old entries (NO multiplication)
                new_alive = []
                for s, kind, u, v, w, born, hc in alive:
                    zx, zm = windows[s][kind]
                    if (u - v * zx) % zm == 0:
                        new_alive.append((s, kind, u, v, w, born, hc))
                alive = new_alive
            else:
                b_first = fixed_pair[0]
                old_total = sum((e[4] for e in alive), Fraction(0, 1))
                trials = []
                for w_bit in (0, 1):
                    cand_13 = bits_13 + [(b_first, w_bit)]
                    win_cand = compute_windows_with_13(t, cand_13, suf_2_11)
                    kept = []
                    for entry in alive:
                        s, kind, u, v, w, born, hc = entry
                        zx, zm = win_cand[s][kind]
                        if (u - v * zx) % zm == 0:
                            kept.append((s, kind, u, v, w, born, hc))
                    kept_mass = sum((e[4] for e in kept), Fraction(0, 1))
                    trials.append((kept_mass, kept, win_cand))
                # Disjointness: every old entry survives at most one choice
                assert trials[0][0] + trials[1][0] <= old_total
                # Ties take bit 0
                chosen_bit = 1 if trials[1][0] < trials[0][0] else 0
                bits_13.append((b_first, chosen_bit))
                _, kept, windows = trials[chosen_bit]
                assert sum((e[4] for e in kept), Fraction(0, 1)) * 2 <= old_total
                alive = [(s, k, u, v, w * Fraction(3, 2), born, hc + 1) for s, k, u, v, w, born, hc in kept]

            # Check mass right after Step 1 (before arrivals)
            mass_mid = sum((e[4] for e in alive), Fraction(0, 1))
            assert mass_mid < Fraction(5, 8) < 1

            # Step 2: arrivals
            arr_mass = Fraction(0, 1)
            for s in range(t):
                k = t - s
                w_new = Fraction(1, 128 * B * (min(s + 1, k) ** 2))
                for kind, (x_mod, M_mod) in enumerate(windows[s]):
                    # Centered integer representative in (-M/2, M/2]
                    z_cent = x_mod if 2 * x_mod <= M_mod else x_mod - M_mod
                    alive.append((s, kind, z_cent, 1, w_new, t, 0))
                    arr_mass += w_new
                    frac = unique_short_reduced_fraction(x_mod, M_mod)
                    if frac is not None:
                        alive.append((s, kind, frac[0], frac[1], w_new, t, 0))
                        arr_mass += w_new
            assert arr_mass < Fraction(1, 8 * B)

            mass_end = sum((e[4] for e in alive), Fraction(0, 1))
            peak_mass = max(peak_mass, mass_end)
            assert mass_end < Fraction(5, 8) < 1
            if is_reserved:
                assert mass_end < Fraction(3, 4) * prev_group_mass + Fraction(1, 8)
                assert mass_end < Fraction(1, 2)
                prev_group_mass = mass_end
                group_end_masses.append(mass_end)

            # Check survival inequality for every alive entry
            for s, kind, u, v, w, born, hc in alive:
                assert Fraction(3, 2) ** hc < 128 * B * (min(s + 1, born - s) ** 2)

            # Check refinement against previous lap
            if t > 1:
                for s in range(t - 1):
                    for kind in (0, 1):
                        x_prev, m_prev = latest_windows[s][kind]
                        x_cur, m_cur = windows[s][kind]
                        assert m_cur % m_prev == 0
                        assert (x_cur - x_prev) % m_prev == 0
            latest_windows = windows

            # Check eq. (7) for EVERY s with N = t - s > D(s, N)
            for s in range(t):
                N_len = t - s
                D_sN = B * ceil_log_3_2(128 * B * (min(s + 1, N_len) ** 2))
                if N_len > D_sN:
                    n_eff = N_len - D_sN
                    # 13-only modulus check
                    x13, M13 = windows[s][0]
                    Mn_13 = 169 ** n_eff
                    assert 2 * min(x13, M13 - x13) >= Mn_13
                    # Also check reduced shortest lattice vector (and full lattice lower bound at D_s)
                    D_s = B * ceil_log_3_2(128 * B * ((s + 1) ** 2))
                    a_vec, b_vec = gauss_reduce_2d((M13, 0), (x13, 1))
                    if N_len > D_s:
                        sharp_checked_starts.add(s)
                        # Sharp rational scale at 13:
                        # 1) Every nonzero lattice vector has sup norm >= 13^(N - D_s)/3
                        assert 3 * max(abs(a_vec[0]), abs(a_vec[1])) >= 13 ** (N_len - D_s)
                        # 2) One basis vector has 13-unit second coordinate; reducing preserves congruence
                        unit_vecs = [vec for vec in (a_vec, b_vec) if vec[1] % 13 != 0]
                        assert len(unit_vecs) >= 1
                        uv = unit_vecs[0]
                        g_uv = gcd(abs(uv[0]), abs(uv[1]))
                        assert g_uv % 13 != 0
                        u_red, v_red = uv[0] // g_uv, uv[1] // g_uv
                        if v_red < 0:
                            u_red, v_red = -u_red, -v_red
                        assert (u_red - x13 * v_red) % M13 == 0
                        assert v_red > 0 and v_red % 13 != 0
                        # Height strictly > sqrt(Mn_13)/3 = 13^n_eff / 3
                        assert 3 * max(abs(u_red), v_red) > 13 ** n_eff
                        # Upper bound O_{s,B}(13^N): ||b|| <= sqrt(1/2 + 9*13^(2 D_s)) * 13^N < 4 * 13^(D_s + N)
                        assert max(abs(u_red), v_red) < 4 * (13 ** (D_s + N_len))
                    # Joint modulus check
                    xj, Mj = windows[s][1]
                    Mn_j = (2 ** (4 + 10 * n_eff)) * (11 ** (1 + 2 * n_eff)) * (13 ** (2 * n_eff))
                    assert 2 * min(xj, Mj - xj) >= Mn_j
                    aj_vec, _ = gauss_reduce_2d((Mj, 0), (xj, 1))
                    if aj_vec[1] != 0 and gcd(abs(aj_vec[0]), abs(aj_vec[1])) == 1:
                        assert 9 * (max(abs(aj_vec[0]), abs(aj_vec[1])) ** 2) > Mn_j

        # Replay checks on BOTH guard=9 and guard=2 starting windows (including 13 | b_{8N} edge case!)
        replayed_guards = set()
        for s in range(min(total_laps, 6)):
            g11 = guards_11[s]
            if g11 in replayed_guards:
                continue
            # Use window [s, s+2) if available (2 laps = 16 rows) or [s, s+1) (8 rows)
            N_rep = 1
            x_rep, M_rep = compute_windows_with_13(
                s + N_rep, bits_13[:s + N_rep], compute_2_11_suffixes(s + N_rep)
            )[s][1]
            b0 = x_rep if x_rep > 24 else x_rep + M_rep
            b_end = ordinary_replay_verify(b0, 8 * N_rep)
            assert b_end > b0
            # Also find a lift b0_div13 = b0 + k*M_rep where 13 | b_{8*N_rep} to prove 8N rows still valid!
            found_div13 = False
            for k_try in range(13):
                cand = b0 + k_try * M_rep
                b_end_c = ordinary_replay_verify(cand, 8 * N_rep)
                if b_end_c % 13 == 0:
                    found_div13 = True
                    break
            assert found_div13
            replayed_guards.add(g11)
        assert replayed_guards == {2, 9}

        return bits_13, {
            "peak_mass": peak_mass,
            "max_group_end": max(group_end_masses),
            "sharp_starts": sharp_checked_starts,
            "windows": latest_windows,
        }

    # Run all three stress regimes:
    # 1) B = 1, nonperiodic 2/11, 22 laps (exercises s = 0, 1, 2 in eq. (7) and sharp rational scale!)
    _, info_b1 = run_o12_stress(B=1, total_laps=22, mode="b1_nonperiodic")
    # 2) B = 2, adversarial non-reserved bits + nonperiodic 2/11, 30 laps (triggers N > D(0, N) = 28!)
    _, info_b2 = run_o12_stress(B=2, total_laps=30, mode="b2_adversarial")
    # 3) B = 5, actual §6 10-symbol packet + nonperiodic 2/11, 20 laps (4 full packets)
    bits_b5, info_b5 = run_o12_stress(B=5, total_laps=20, mode="packet_B5")
    assert {0, 1, 2} <= info_b1["sharp_starts"]
    assert 0 in info_b2["sharp_starts"]
    assert info_b1["peak_mass"] < Fraction(5, 8) and info_b1["max_group_end"] < Fraction(1, 2)
    assert info_b2["peak_mass"] < Fraction(5, 8) and info_b2["max_group_end"] < Fraction(1, 2)
    assert info_b5["peak_mass"] < Fraction(5, 8) and info_b5["max_group_end"] < Fraction(1, 2)

    # 3.6 Explicitly verify stripping g in sharp rational scale handles e odd AND k <= D_s AND v == 0
    for N_test in range(1, 30):
        for D_s in range(1, 15):
            for e in range(0, 2 * N_test + 2):
                k = N_test - ((e + 1) // 2)
                if k > D_s:
                    # e + (k - D_s) = N_test + floor(e/2) - D_s >= N_test - D_s
                    assert e + k - D_s == N_test + (e // 2) - D_s >= N_test - D_s
                else:
                    # g >= 13^e >= 13^(N_test - D_s) / 3 ALWAYS (for both N > D_s and N <= D_s)
                    if N_test > D_s:
                        assert e >= 2 * (N_test - D_s) - 1 >= N_test - D_s
                        assert 3 * (13 ** e) >= 13 ** (N_test - D_s)
                    else:
                        assert 3 * (13 ** e) >= 1 >= Fraction(1, 13 ** (D_s - N_test))

    # 3.7 §6 10-symbol packet `1 0001 u_j 1 v_j 1 w_j`: exhaustive `000` uniqueness + match bound < 5d + 20
    for u0, v0, w0, u1, v1, w1 in product((0, 1), repeat=6):
        two_pkts = [1, 0, 0, 0, 1, u0, 1, v0, 1, w0, 1, 0, 0, 0, 1, u1, 1, v1, 1, w1]
        pos_000 = [i for i in range(len(two_pkts) - 2) if two_pkts[i:i + 3] == [0, 0, 0]]
        assert pos_000 == [1, 11]
        # Verify even `00` never crosses outside indices 1,2 / 11,12
        pos_00 = [i for i in range(len(two_pkts) - 1) if two_pkts[i:i + 2] == [0, 0]]
        assert pos_00 == [1, 2, 11, 12]

    # Check actual B=5 output matches packet template
    flat_b5 = [b for pair in bits_b5 for b in pair]
    for j in range(4):
        pkt = flat_b5[10 * j:10 * j + 10]
        assert pkt[:5] == [1, 0, 0, 0, 1]
        assert pkt[5] == popcount_parity(j)
        assert pkt[6] == 1 and pkt[8] == 1

    # Stress-test Thue-Morse < 5d and packet stream < 5d + 20 over 300 packets (3000 symbols)
    num_pkts = 300
    u_seq = [popcount_parity(j) for j in range(num_pkts)]
    # Check Thue-Morse overlap-free (stronger than < 5d)
    for d in range(1, num_pkts // 2):
        run = 0
        for i in range(num_pkts - d):
            if u_seq[i] == u_seq[i + d]:
                run += 1
                assert run < 5 * d
            else:
                run = 0
    # Test multiple adversarial (v_j, w_j) fills (all 0, all 1, periodic, LCG)
    for fill_name, vw_fn in [
        ("all0", lambda j: (0, 0)),
        ("all1", lambda j: (1, 1)),
        ("alt", lambda j: (j % 2, (j + 1) % 2)),
        ("lcg", lambda j: (((17 * j + 5) // 3) % 2, ((29 * j + 11) // 7) % 2)),
    ]:
        stream = []
        for j in range(num_pkts):
            vj, wj = vw_fn(j)
            stream.extend([1, 0, 0, 0, 1, u_seq[j], 1, vj, 1, wj])
        L_tot = len(stream)
        for d in range(1, 250):
            limit = 5 * d + 20
            if limit > L_tot - d:
                continue
            run = 0
            for i in range(L_tot - d):
                if stream[i] == stream[i + d]:
                    run += 1
                    assert run < limit, f"match violation in {fill_name} at d={d}, i={i}, run={run}"
                else:
                    run = 0

    # 3.8 §6 Leak test: R11-O C2 exterior z_0 = 24292165005 + B2 counterexample sum 6^(i^2)
    z = Fraction(24292165005, 1)
    for row_idx in range(18):
        a, r = phase_ar(row_idx)
        assert z > 0
        # Denominator supported ONLY on {2, 11, 13}
        den_rem = z.denominator
        for p in (2, 11, 13):
            while den_rem % p == 0:
                den_rem //= p
        assert den_rem == 1
        # Active 2-order of D = 2b + r on odd b: 0 at even head (r odd), 1 at odd head (4 | r)
        if a % 2 == 0:
            assert r % 2 == 1
        else:
            assert r % 4 == 0
        z = z * (z + r) / a

    # R11-O B2 counterexample: u = sum_{i>=0} 6^{i^2} at offset h = 0 (m = 6^n)
    for n in range(1, 80):
        m = 6 ** n
        R = 0
        i = 0
        while i * i < n:
            R += 6 ** (i * i)
            i += 1
        k_m = m - R
        assert Fraction(R, m) < Fraction(1, 5)
        assert Fraction(m, k_m) < Fraction(5, 4)

    print("[RT-F PROBE 3] O12 cylinders, 11-guards (2 & 9), nonperiodic B=1,2,5 games, eq. (7), §6 packet & leaks: PASS")


def main() -> None:
    probe_1_x12()
    probe_2_square_controls()
    probe_3_o12()
    print("[EXACT COMPUTATION] R12-RT-F ALL PROBES PASS")


if __name__ == "__main__":
    main()
