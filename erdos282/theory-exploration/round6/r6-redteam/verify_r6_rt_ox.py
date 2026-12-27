# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent Red-Team adversarial verifier for Round 6 tracks R6-O and R6-X.

Pure Python standard library only (exact int and fractions.Fraction arithmetic;
zero floating-point operations, zero imports from sibling verifiers).
Run with:
    python3 -B theory-exploration/round6/r6-redteam/verify_r6_rt_ox.py
"""
from bisect import bisect_left
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd, isqrt, lcm, prod

if not __debug__:
    raise RuntimeError("assertions must be enabled (do not pass -O)")


def exact_div(a, b):
    q, r = divmod(a, b)
    assert r == 0, f"{b} does not divide {a}"
    return q


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def factor_dict(n):
    assert n > 0
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def vp(n, p):
    assert n != 0
    n = abs(n)
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def strip_set(n, primes):
    assert n > 0
    for p in primes:
        while n % p == 0:
            n //= p
    return n


# ============================================================================
# PART I: ADVERSARIAL PROBES FOR TRACK R6-O
# ============================================================================

def odd_greedy_step(a, b):
    assert a > 1 and b > 3 * a and b % 2 == 1 and gcd(a, b) == 1
    n = (b + a - 1) // a
    if n % 2 == 0:
        n += 1
    d = a * n - b
    assert 0 < d < 2 * a
    g = gcd(d, b * n)
    return n, d, g, exact_div(d, g), exact_div(b * n, g)


def odd_trace(a, b, max_rows):
    rows = []
    for _ in range(max_rows):
        if a == 1 or b <= 3 * a:
            break
        n, d, g, a_next, b_next = odd_greedy_step(a, b)
        rows.append((a, b, n, d, g))
        a, b = a_next, b_next
    return rows, (a, b)


def direct_index5(b, turns, extra=False):
    a = 26
    if b <= 78 or b % 2 == 0 or gcd(a, b) != 1:
        return False
    for i in range(2 * turns):
        exp_a, exp_d, exp_g = ((26, 43, 1), (43, 78, 3))[i % 2]
        if a != exp_a or b <= 3 * a:
            return False
        n, d, g, a, b = odd_greedy_step(a, b)
        if (d, g) != (exp_d, exp_g):
            return False
    if extra:
        if a != 26 or b <= 78:
            return False
        _, d_next, _, _, _ = odd_greedy_step(a, b)
        if d_next != 43:
            return False
    return True


def j_local(p, mod):
    """Evaluate J(x) = H(F(x)) modulo `mod` from x modulo `p * mod`."""
    if p == 13:
        pm = 13 * mod
        c1 = (26 * pow(43, -1, pm)) % pm
        c2 = (43 * pow(6, -1, mod)) % mod

        def eval_j(x):
            y = (c1 * (x * x + 3) - x) % pm
            return (c2 * exact_div(y * y + 3, 13) - y) % mod

        return eval_j
    assert p == 43
    c2 = (43 * pow(78, -1, mod)) % mod

    def eval_j(x):
        y = (26 * exact_div(x * x + 3, 43) - x) % mod
        return (c2 * (y * y + 3) - y) % mod

    return eval_j


def build_root_tree(p, max_depth):
    roots = [r for r in range(p) if (r * r + 3) % p == 0]
    assert (p == 13 and roots == [6, 7]) or (p == 43 and roots == [13, 30])
    f1 = j_local(p, p)
    slopes = [(f1(r + p) - f1(r)) % p for r in roots]
    assert all(gcd(s, p) == 1 for s in slopes)
    inv_slopes = [pow(s, -1, p) for s in slopes]
    # Verify higher Taylor coefficients in u = r + p*z are divisible by p.
    f2 = j_local(p, p * p)
    for r, s in zip(roots, slopes):
        for z in range(p):
            # Modulo p, J(r + p*z) == J(r) + s*z (mod p)
            assert (f1(r + p * z) - f1(r) - s * z) % p == 0
            # Modulo p^2, second difference in z vanishes mod p, confirming p | c_2, c_3, c_4
            d2 = f2(r + p * (z + 2)) - 2 * f2(r + p * (z + 1)) + f2(r + p * z)
            assert d2 % p == 0

    levels = [(1, [0]), (p, roots)]
    mod, cur = p, roots
    for _ in range(1, max_depth):
        fn = j_local(p, mod)
        step = mod // p
        half = len(cur) // 2
        nxt = []
        for idx, x in enumerate(cur):
            yx = fn(x)
            inv_s = inv_slopes[idx // half]
            base_j = 2 * (idx % half)
            for tgt in (cur[base_j], cur[base_j + 1]):
                t = (exact_div(tgt - yx, step) * inv_s) % p
                cand = x + mod * t
                if mod <= p ** 5:
                    assert fn(cand) == tgt
                nxt.append(cand)
        mod *= p
        cur = nxt
        levels.append((mod, cur))
    return levels


def terminal_13_nonzero(u, mod13):
    while mod13 > 1:
        u = j_local(13, mod13)(u)
        mod13 //= 13
    return (u % 13) != 0


def min_b_crt(lev13, lev43, stabilized=False, extra=False):
    m13, xs = lev13
    m43, ys = lev43
    m_small, res_small = (18, (11,)) if stabilized else (6, (3, 5))
    M = m_small * m13 * m43

    def idem(d):
        q = exact_div(M, d)
        return q * pow(q, -1, d)

    e13, e43, es = idem(m13), idem(m43), idem(m_small)
    ys_scaled = sorted((y * e43) % M for y in ys)
    L = len(ys_scaled)
    shifts = [((r * es - 5) % M) for r in res_small]
    best_u = 5 + 13 * M
    for x in xs:
        xe = (x * e13) % M
        for sh in shifts:
            t = (xe + sh) % M
            k = bisect_left(ys_scaled, M - t)
            while True:
                u = 5 + t + ys_scaled[k % L] + (k // L - 1) * M
                if u >= best_u:
                    break
                if extra or terminal_13_nonzero(u, m13):
                    best_u = u
                    break
                k += 1
    assert 5 <= best_u < 5 + 13 * M
    return 26 * best_u - 43


def audit_r6_o_t1_and_certificate():
    # 1. Exact algebraic turn identity: 26^2 * 129 * (T(b) - b) == b^2 * ((b+43)^2 + 2028)
    for b in (-43, 0, 1, 87, 2531, 6327, 1234567):
        num = b * (b + 43) * (b * (b + 43) + 2028) - (26 ** 2 * 129) * b
        rhs = (b ** 2) * ((b + 43) ** 2 + 2028)
        assert num == rhs
        if b >= 87:
            t_val = exact_div(b * (b + 43) * (b * (b + 43) + 2028), 1)
            assert t_val < (26 ** 2 * 129) * (b ** 4)  # T(b) < b^4 used in T2 eq. (2)

    # 2. 3-adic stabilization within <= 2 turns for all u == 3, 5 (mod 6)
    for u0 in range(5, 5 + 54, 2):
        if (u0 % 6) not in (3, 5):
            continue
        # Lift u0 with legal 13/43 digits for 3 turns to check actual 3-adic trajectory
        # Pure 3-adic formula: b_{t+1} = y_t * v_t / 3 where y_t = b_t * u_t, 43*v_t = y_t + 78
        b = 26 * u0 - 43
        inv26 = pow(26, -1, 3 ** 8)
        inv43 = pow(43, -1, 3 ** 8)
        turns_to_9 = None
        for t in range(4):
            if b % 9 == 0 and turns_to_9 is None:
                turns_to_9 = t
            if turns_to_9 is not None:
                # Once 9 | b, v_3(b) is strictly invariant
                v_prev = vp(b, 3)
            u = ((b + 43) * inv26) % (3 ** 8)
            y = (b * u) % (3 ** 8)
            assert y % 3 == 0
            v = ((y + 78) * inv43) % (3 ** 8)
            assert v % 3 == 0
            b_next = exact_div(y * v, 3) % (3 ** 7)
            if turns_to_9 is not None:
                assert vp(b_next, 3) == v_prev
            b = b_next
        assert turns_to_9 is not None and turns_to_9 <= 2

    # 3. Exhaustive small-N verification for N = 1, 2, 3 (unrestricted, stabilized, extra-gap)
    M1 = 6 * 559
    good1 = [u for u in range(5, 5 + M1, 2) if direct_index5(26 * u - 43, 1)]
    assert len(good1) == 12 * (4 ** 1) and 26 * min(good1) - 43 == 2531
    extra1 = [u for u in good1 if direct_index5(26 * u - 43, 1, extra=True)]
    assert len(extra1) == 2 * (4 ** 1)
    stab1 = [u + j * M1 for u in good1 for j in range(3) if (26 * (u + j * M1) - 43) % 9 == 0]
    assert len(stab1) == 6 * (4 ** 1) and 26 * min(stab1) - 43 == 6327

    M2 = 6 * (559 ** 2)
    good2 = []
    for u in good1:
        for k in range(559):
            cand = u + k * M1
            if direct_index5(26 * cand - 43, 2):
                good2.append(cand)
    good2.sort()
    assert len(good2) == 12 * (4 ** 2) and 26 * good2[0] - 43 == 223895
    extra2 = [u for u in good2 if direct_index5(26 * u - 43, 2, extra=True)]
    assert len(extra2) == 2 * (4 ** 2)
    stab2 = sorted(u + j * M2 for u in good2 for j in range(3)
                   if (26 * (u + j * M2) - 43) % 9 == 0)
    assert len(stab2) == 6 * (4 ** 2) and 26 * stab2[0] - 43 == 3729267

    M3 = 6 * (559 ** 3)
    good3 = []
    for u in good2:
        for k in range(559):
            cand = u + k * M2
            if direct_index5(26 * cand - 43, 3):
                good3.append(cand)
    good3.sort()
    assert len(good3) == 12 * (4 ** 3) and 26 * good3[0] - 43 == 5939111
    extra3 = [u for u in good3 if direct_index5(26 * u - 43, 3, extra=True)]
    assert len(extra3) == 2 * (4 ** 3)
    stab3 = sorted(u + j * M3 for u in good3 for j in range(3)
                   if (26 * (u + j * M3) - 43) % 9 == 0)
    assert len(stab3) == 6 * (4 ** 3) and 26 * stab3[0] - 43 == 291019491

    # 4. Tree + CRT solver through N = 19, comparing unrestricted vs stabilized vs extra-gap
    tree13 = build_root_tree(13, 19)
    tree43 = build_root_tree(43, 19)
    minima = {}
    for N in range(1, 20):
        b_min = min_b_crt(tree13[N - 1], tree43[N], stabilized=False, extra=False)
        minima[N] = b_min
        if N in (1, 2, 3):
            assert b_min == (2531, 223895, 5939111)[N - 1]
        if N in (1, 2, 3, 6, 13, 19):
            b_stab = min_b_crt(tree13[N - 1], tree43[N], stabilized=True, extra=False)
            if N in (1, 2, 3):
                assert b_stab == (6327, 3729267, 291019491)[N - 1]
            if N in (6, 13, 19):
                assert b_stab == b_min and b_min % 9 == 0

    assert minima[6] == 175113927842031
    assert minima[13] == 51835687852798603429136023923
    b13_extra = min_b_crt(tree13[13], tree43[13], stabilized=False, extra=True)
    assert b13_extra == 538200939041824084138448535663 and b13_extra > minima[13]

    b19 = minima[19]
    assert b19 == 84479983321351680424742952297815348917095
    assert b19 % 9 == 0
    b19_extra = min_b_crt(tree13[19], tree43[19], stabilized=False, extra=True)
    assert b19_extra == 10222214554232773224910735158587863473294099
    assert b19_extra > b19

    # 5. Direct full big-integer replay of b19 for 7 turns (14 rows, >2.1M bits)
    assert direct_index5(b19, 7)

    # 6. Widened-guard exact modular replay of b19 through all 19 turns AND row-38 exit
    guard = 2 * 26 * 43 * 9 * 35
    mod = guard * ((26 * 43 * 3) ** 19)
    cur = b19
    marks = []
    for i in range(38):
        a, d, g, next_a = ((26, 43, 1, 43), (43, 78, 3, 26))[i % 2]
        cur %= mod
        n = exact_div(cur + d, a)
        assert n % 2 == 1 and gcd(cur, a) == 1 and gcd(d, cur * n) == g
        if i % 2 == 0:
            marks.append((n % 13, n % 43))
        mod = exact_div(mod, a * g)
        cur = exact_div(cur * n, g) % mod
        assert gcd(cur, next_a) == 1
    assert mod == guard
    assert all(m13 in (6, 7) for m13, _ in marks[:-1])
    assert all(m43 in (13, 30) for _, m43 in marks)
    assert marks[-1] == (9, 30)  # non-returning terminal 13-residue 9
    # Exact row-38 exit: a_38 = 26, b_38 % 52 == 43 -> d_38 = 35 != 43, g_38 = 5, a_39 = 7
    assert cur % 52 == 43
    d38 = (26 - (cur % 52)) % 52
    assert d38 == 35
    n38_mod35 = exact_div((cur % (26 * 35)) + 35, 26) % 35
    g38 = gcd(35, (cur % 35) * n38_mod35)
    assert (d38, g38, exact_div(d38, g38)) == (35, 5, 7)
    print("R6-O T1: exhaustive N=1..3, 19-turn min + row-38 exit (26->7, d=35, g=5) PASS")


def audit_r6_o_t2_t3_and_8cycle_lookback():
    # 1. Verify critical-value negative valuation doubling (T3 local degree <= 2)
    # Test both odd-prime head (e.g. a=26, d=43, g=1 at p=13) and power-of-2 head (a=8, d=11, g=1 at p=2)
    sample_words = [
        [(26, 43, 1), (43, 78, 3), (26, 43, 1), (43, 78, 3)],
        [(8, 11, 1), (11, 16, 1), (16, 13, 1), (13, 16, 1)],
        [(2, 3, 1), (3, 4, 1), (4, 7, 1), (7, 10, 1)],
    ]
    for word in sample_words:
        for crit_idx in range(len(word)):
            a0, d0, g0 = word[crit_idx]
            val = F(-d0 * d0, 4 * a0 * g0)
            p_wit = 2 if set(factor_dict(a0).keys()) == {2} else max(factor_dict(a0).keys())
            ord_cur = vp(val.numerator, p_wit) - vp(val.denominator, p_wit)
            if p_wit == 2:
                assert ord_cur <= -3
            else:
                assert ord_cur <= -1
            for a_t, d_t, g_t in word[crit_idx + 1:]:
                assert val != F(-d_t, 2)  # never hits a later critical point
                val = val * (val + d_t) / (a_t * g_t)
                ord_nxt = vp(val.numerator, p_wit) - vp(val.denominator, p_wit)
                assert ord_nxt <= 2 * ord_cur
                ord_cur = ord_nxt

    # 2. Adversarial zero-lookback (j=0) witness on the 8-cycle showing j -> infinity is mandatory.
    # Lift a 13-adic fixed point of Phi on (8, 11, 16, 13, 16, 11, 8, 13) to B0 = 8560503484567065997
    A8 = (8, 11, 16, 13, 16, 11, 8, 13)
    B0 = 8560503484567065997
    cur, a_c = B0, 8
    for i in range(8):
        n, d, g, a_c, cur = odd_greedy_step(a_c, cur)
        assert (d, g) == (A8[(i + 1) % 8], 1)
    B1 = cur
    v13_diff = vp(B1 - B0, 13)
    assert v13_diff == 10
    # Exact log comparison without floats: (13^10)^2 = 13^20 > B0 => log[B1-B0]_{2,11,13} > (1/2) log B0
    assert (13 ** v13_diff) ** 2 > B0

    # 3. Verify T2 periodic-piece prefix divisibility p^(l-r) | (u_{t+r} - u_t)
    # Lift constant root sign 13 at p=43 for l=7 turns (period r=1)
    lev13 = build_root_tree(13, 7)[6]
    lev43_all = build_root_tree(43, 7)[7]
    # Entry 0 in lev43_all corresponds to all-0 binary word -> constant root 13 mod 43
    b_const43 = min_b_crt(lev13, (lev43_all[0], [lev43_all[1][0]]))
    rows, _ = odd_trace(26, b_const43, 14)
    u_turns = [rows[2 * t][2] for t in range(7)]
    assert all(u % 43 == 13 for u in u_turns)
    assert (u_turns[1] - u_turns[0]) % (43 ** (7 - 1)) == 0
    print("R6-O T2/T3: critical-point valuation doubling & 8-cycle j=0 lookback necessity PASS")


def audit_r6_o_t4_and_exit_bound():
    S0 = (2, 3, 13, 43)
    S = (2, 3, 13, 43, 7, 1423, 19, 31, 3877)
    assert all(is_prime(p) for p in S)
    assert 43 ** 2 + 12 * (26 ** 2) == 9961 == 7 * 1423
    assert 78 ** 2 + 12 * (43 ** 2) == 28272 == (2 ** 4) * 3 * 19 * 31
    assert 43 ** 2 + 3 * (26 ** 2) == 3877
    assert 78 ** 2 + 3 * (43 ** 2) == 3 * 3877

    # Test T4 on 26-start runs AND on a 43-start sub-run (phase 1 start).
    seeds = [(26, 6327, 2), (26, 1279823121495, 6), (26, 798826915100096307, 8)]
    for a_init, b_init, length in seeds:
        rows, (a_out, b_out) = odd_trace(a_init, b_init, length)
        assert len(rows) == length
        for start_offset in (0, 1):
            sub = rows[start_offset:]
            if len(sub) < 2:
                continue
            m0_star = strip_set(sub[0][2] ** 2 + 3, S)
            factors = [m0_star]
            all_den_choices = b_out
            for _, b_i, n_i, _, _ in sub:
                all_den_choices *= b_i * n_i
            prod_acc = m0_star
            for idx, (a_i, b_i, n_i, d_i, g_i) in enumerate(sub):
                mi = n_i * n_i + 3
                ui = b_i * b_i + 3 * a_i * a_i
                assert strip_set(mi, S) == prod_acc
                ui_star = strip_set(ui, S)
                # Pairwise coprimality with M_0^* and all earlier U_q^*, AND all denominators/choices
                assert all(gcd(ui_star, prev) == 1 for prev in factors)
                assert gcd(ui_star, all_den_choices) == 1
                if ui_star.bit_length() <= 64:
                    for p in factor_dict(ui_star):
                        assert p % 3 == 1
                factors.append(ui_star)
                prod_acc *= ui_star
                if idx + 1 < len(sub):
                    n_nxt = sub[idx + 1][2]
                    assert d_i * (n_nxt + n_i) == a_i * mi
                    assert (n_nxt * n_nxt + 3) * d_i * d_i == mi * ui
            if m0_star.bit_length() <= 64:
                for p in factor_dict(m0_star):
                    assert p % 3 == 1

    # Root-sign run-length check including terminal nonroot guard
    b_sample = 51835687852798603429136023923  # 13-turn minimizer
    rows13, _ = odd_trace(26, b_sample, 8)
    u_list = [rows13[2 * k][2] for k in range(4)]
    for k, u_k in enumerate(u_list):
        for p in (13, 43):
            rem = u_list[k:]
            run = 0
            for z in rem:
                if (z - u_k) % p == 0:
                    run += 1
                else:
                    break
            assert run == min(vp(u_k * u_k + 3, p), len(rem))

    # Exhaustively compute sharp maximum exit bounds across ALL possible wrong-phase exits
    # from index-5 rows (a_i, d_i, g_i) in {(26, 43, 1), (43, 78, 3)}, including non-standard fee g_i | d_i
    max_printed_bound = 0
    max_sharp_bound = 0
    for a_i, d_i in ((26, 43), (43, 78)):
        t = F(a_i, d_i)
        for g_i in range(1, d_i + 1, 2):
            if d_i % g_i != 0:
                continue
            a_nxt = d_i // g_i
            if a_nxt <= 1:
                continue
            for d_nxt in range(1, 2 * a_nxt):
                if gcd(a_nxt, d_nxt) != 1:
                    continue
                s_prime = F(d_nxt, a_nxt)
                e = s_prime - 3 * t
                if e == 0:
                    continue
                D = lcm(t.denominator, e.denominator)
                b_printed = (D ** 4) * (e ** 2) * (e ** 2 + 12)
                b_sharp = (D ** 3) * abs(e) * (e ** 2 + 12)
                assert b_printed.denominator == 1 and b_sharp.denominator == 1
                assert b_printed.numerator % b_sharp.numerator == 0
                max_printed_bound = max(max_printed_bound, b_printed.numerator)
                max_sharp_bound = max(max_sharp_bound, b_sharp.numerator)
    assert max_printed_bound > 0 and max_sharp_bound > 0

    # Test exit divisibility on 2531, 6327, AND a constructed wrong-fee-then-wrong-phase exit (13 | u0).
    # Construct u0 >= 5 odd: u0 == 0 (mod 13), u0 == 13 (mod 43), u0 == 3 (mod 6)
    u_fee_exit = next(u for u in range(5, 5 + 6 * 559, 2)
                      if u % 6 == 3 and u % 13 == 0 and u % 43 == 13)
    b_fee_exit = 26 * u_fee_exit - 43
    rows_fee, _ = odd_trace(26, b_fee_exit, 4)
    # Row 0 is (26, 43, 1); Row 1 has d_1 = 78 (same phase 78/43 = 3/s_0) but fee g_1 = 39 -> Row 2 has a_2 = 2.
    assert (rows_fee[0][0], rows_fee[0][3], rows_fee[0][4]) == (26, 43, 1)
    assert (rows_fee[1][0], rows_fee[1][3], rows_fee[1][4]) == (43, 78, 39)
    assert rows_fee[2][0] == 2
    # Across Row 0 -> Row 1 (same phase 78/43), M_0^* still divides M_1^*; break occurs at Row 1 -> Row 2.
    m0_fe = rows_fee[0][2] ** 2 + 3
    m1_fe = rows_fee[1][2] ** 2 + 3
    m2_fe = rows_fee[2][2] ** 2 + 3
    assert strip_set(m1_fe, S) % strip_set(m0_fe, S) == 0

    for rows_ex, cut_idx in (
        (odd_trace(26, 2531, 3)[0], 1),
        (odd_trace(26, 6327, 3)[0], 1),
        (rows_fee, 1),
    ):
        a_i, _, n_i, d_i, _ = rows_ex[cut_idx]
        a_n, _, n_n, d_n, _ = rows_ex[cut_idx + 1]
        t = F(a_i, d_i)
        e = F(d_n, a_n) - 3 * t
        assert e != 0 and n_n == t * (n_i * n_i + 3) - n_i + e
        D = lcm(t.denominator, e.denominator)
        sharp_num = int((D ** 3) * abs(e) * (e ** 2 + 12))
        printed_num = int((D ** 4) * (e ** 2) * (e ** 2 + 12))
        g_mm = gcd(n_i * n_i + 3, n_n * n_n + 3)
        assert sharp_num % g_mm == 0 and printed_num % g_mm == 0
    print("R6-O T4: prime set S, disjoint stack, wrong-fee vs wrong-phase exit bounds PASS")


def audit_r6_o_t5_and_adversaries():
    # Exact backward-pair arithmetic check
    assert (F(7, 8) + F(1, 4)) / (1 - F(1, 4)) == F(3, 2)
    assert (F(1, 2) + F(7, 16)) / (1 - F(1, 4)) == F(5, 4)

    # Stress-test T5 across known controls + systematic small starts
    test_starts = [
        (2, 7, 4), (7, 361, 7), (11, 893, 7), (395, 3719, 12),
        (19636, 373095, 9), (26, 6327, 5), (8, 24292165005, 9),
    ]
    for a0 in range(2, 16):
        for b0 in range(3 * a0 + 1, 3 * a0 + 80):
            if b0 % 2 == 1 and gcd(a0, b0) == 1:
                test_starts.append((a0, b0, 7))

    lag1_odd = lag2_odd = lag3_even = 0
    for a0, b0, steps in test_starts:
        rows, _ = odd_trace(a0, b0, steps)
        if len(rows) < 2:
            continue
        D = [b - (2 * a - d) for a, b, n, d, g in rows]
        preds = [[] for _ in rows]
        L_map = {}
        # Past fee product telescoping check: prod_{t<j} g_t < 2^j * a_0
        g_prod = 1
        for j, (a_j, b_j, n_j, d_j, g_j) in enumerate(rows):
            assert D[j] == a_j * (n_j - 2)
            if j > 0:
                assert g_prod * a_j < (2 ** j) * a0
                assert g_prod < (2 ** j) * a0
            g_prod *= g_j

        for i, (a_i, b_i, n_i, d_i, g_i) in enumerate(rows):
            r_i = 2 * a_i - d_i
            h, w, L = r_i, b_i, 1
            z = F(r_i, a_i)
            for j in range(i + 1, len(rows)):
                a_prev, _, _, d_prev, g_prev = rows[j - 1]
                s_prev = F(d_prev, a_prev)
                z = z + z * z / s_prev
                h, w, L = h * (h + d_prev * L), w * (w + d_prev * L), a_prev * g_prev * L * L
                a_j, b_j, n_j, d_j, _ = rows[j]
                r_j = 2 * a_j - d_j
                assert w == L * b_j and z == F(h, L * a_j)
                assert (L * b_j - h) % D[i] == 0
                E_ij = h - L * r_j
                assert E_ij % gcd(D[i], D[j]) == 0
                # Separation from future actual choices: gcd(D_i, n_j) | (P_{ij}(r_i) + L_{ij} d_j)
                fut = h + L * d_j
                assert fut > 0 and fut % gcd(D[i], n_j) == 0
                L_map[i, j] = L
                if E_ij == 0:
                    preds[j].append(i)
                    assert (L * D[j]) % D[i] == 0
                    assert F(d_j, a_j) < F(d_i, a_i)
                    assert (j - i + 2) * r_i < 4 * a_i
                    # Crucial parity exclusions.
                    if a_j % 2 == 0:
                        assert j - i >= 3, f"Even head a_j={a_j} had forbidden lag {j-i}."
                        if j - i == 3:
                            lag3_even += 1
                    else:
                        if j - i == 1:
                            assert a_i % 2 == 0 and g_i == 1 and d_j == 4 * (d_i - a_i)
                            lag1_odd += 1
                        elif j - i == 2:
                            lag2_odd += 1

        # Verify chain property and exact joint gcd bounds
        V_cur = 1
        W_cur = 1
        a_prod = 1
        for j, pred in enumerate(preds):
            assert V_cur % W_cur == 0 and (W_cur * a_prod) % V_cur == 0
            if pred:
                k = pred[-1]
                assert preds[k] == pred[:-1]  # all incoming hits form a single chain
                lower_div = exact_div(D[k], gcd(D[k], L_map[k, j]))
                assert gcd(V_cur, D[j]) % lower_div == 0
            V_cur = lcm(V_cur, D[j])
            W_cur = lcm(W_cur, rows[j][2] - 2)
            a_prod *= rows[j][0]

    assert lag1_odd > 0 and lag2_odd > 0 and lag3_even > 0

    # §6 Adversarial Gate: R4-P Theorem 5 & R5-O Theorem 5 exact boundary residues
    b_r4p = 24292165005
    rows_r4p, _ = odd_trace(8, b_r4p, 9)
    h, L = 5, 1
    for a_t, _, _, d_t, g_t in rows_r4p[:8]:
        h, L = h * (h + d_t * L), a_t * g_t * L * L
    b_next_true = rows_r4p[8][1]
    assert (L * b_next_true - h) % (b_r4p - 5) == 0
    for h_j in (1, 2, 17):
        b_pert = b_next_true + h_j * (b_r4p ** 2)
        # Verify exact residue formula 25 * L * h_j (mod B_j - 5)
        assert (L * b_pert - h - 25 * L * h_j) % (b_r4p - 5) == 0

    b_r5o = 9 * (5 ** 100)
    H3 = 3 ** 10
    n_p = ((b_r5o + 43) * pow(26, -1, H3)) % H3
    if n_p % 2 == 0:
        n_p += H3
    n_p += 2 * H3 * (((1 - n_p) * pow(2 * H3, -1, 5)) % 5)
    step = 10 * H3
    low = b_r5o // isqrt(isqrt(isqrt(isqrt(b_r5o))))
    n_p += step * ((b_r5o + low - 26 * n_p + 26 * step - 1) // (26 * step))
    while gcd(n_p, b_r5o * 559 * 3877) != 1:
        n_p += step
    delta = 26 * n_p - b_r5o - 43
    assert 0 < 9 * delta < b_r5o - 9
    assert (26 * (b_r5o * n_p) - 9 * (9 + 43)) % (b_r5o - 9) == 9 * delta
    assert 676 * (n_p * n_p + 3) - ((b_r5o + 43) ** 2 + 2028) == 2 * (b_r5o + 43) * delta + delta * delta > 0
    print(f"R6-O T5 & §6: {len(test_starts)} trajectories, 0 even lag-1/2 violations "
          f"(witnesses lag1={lag1_odd}, lag2={lag2_odd}, lag3_even={lag3_even}) PASS")


# ============================================================================
# PART II: ADVERSARIAL PROBES FOR TRACK R6-X
# ============================================================================

def sq_digit(r, last=0):
    assert r > 0
    ceil_inv_sqrt = 1 + isqrt((r.denominator - 1) // r.numerator)
    return max(last + 1, ceil_inv_sqrt)


def sq_delta(n):
    return F(1, (n - 1) ** 2) - F(1, n * n)


def int_mat_det(mat):
    """Exact Bareiss/Laplace integer determinant for small matrices."""
    n = len(mat)
    if n == 1:
        return mat[0][0]
    if n == 2:
        return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
    total = 0
    for c in range(n):
        if mat[0][c]:
            minor = [row[:c] + row[c + 1:] for row in mat[1:]]
            total += (-1 if c % 2 else 1) * mat[0][c] * int_mat_det(minor)
    return total


def quad_ge_inv_sq(a, b, n):
    """Exact check for a + b*sqrt(2) >= 1/n^2 when b > 0 and a + b*sqrt(2) > 0."""
    rhs = 1 - a * (n * n)
    if rhs <= 0:
        return True
    return 2 * ((b * n * n) ** 2) >= rhs * rhs


def quad_sq_digit(a, b, last=0):
    lo = last
    hi = max(last + 1, 2)
    while not quad_ge_inv_sq(a, b, hi):
        lo = hi
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if quad_ge_inv_sq(a, b, mid):
            hi = mid
        else:
            lo = mid
    assert quad_ge_inv_sq(a, b, hi)
    if hi > last + 1:
        assert not quad_ge_inv_sq(a, b, hi - 1)
    return hi


def audit_r6_x_t1_t2_and_d2_heights():
    # 1. Evertse-Ferretti hypothesis check: R = d+1 forms have every full d x d minor equal to +-1.
    for d in range(2, 8):
        forms = []
        for i in range(d):
            row = [0] * d
            row[i] = 1
            forms.append(row)
        forms.append([1] + [-1] * (d - 1))  # Z_0 - Z_1 - ... - Z_{d-1}
        assert len(forms) == d + 1
        for sub in combinations(forms, d):
            assert abs(int_mat_det(list(sub))) == 1

    # 2. Price constant 49/648, relaxation sharpness, and finite rational shadow slack
    q = F(2, 3)
    bounds = {m: (1 - 2 * (q ** m)) / (2 * m) for m in range(1, 51)}
    assert max(bounds, key=bounds.get) == 4 and bounds[4] == F(49, 648)
    assert all(2 * (q ** m) + 2 * m * F(49, 648) >= 1 for m in range(1, 51))
    # Finite rational shadow slack at m=4, eta=1/4: 2*q^4 - 1 + 1/4 = -115/324 < -(3/4)*eta = -3/16
    assert 2 * (q ** 4) - 1 + F(1, 4) == F(-115, 324) < F(-3, 16)
    # Asymmetric identity w - L + (m+1)*M == m * e_m
    for m in range(1, 8):
        for x, w in product(range(-3, 7), repeat=2):
            assert w - x + (m + 1) * max(x - w, 0) == m * max(x - w, 0) + max(w - x, 0)

    # 3. Exact D=1 twisted height eq. (4) on ordinary cuts of 1/2, 1/3, and terminal cut r_T = 1/n_T^2.
    d1_checks = 0
    for seed, start_ord, steps in ((F(1, 2), 5, 16), (F(1, 3), 1, 11)):
        r = seed
        states, roots = [r], []
        for idx in range(steps):
            n = sq_digit(r, roots[-1] if roots else 0)
            roots.append(n)
            r -= F(1, n * n)
            states.append(r)
            if idx >= start_ord:
                assert r < sq_delta(n)
        for t in range(start_ord + 4, len(roots)):
            for m in range(1, 5):
                s, dim = t - m, m + 1
                for u in (list(map(F, roots[:t])), [F(1)] * t,
                          [F(5 ** (j % 3), 2 ** (j % 4)) for j in range(t)]):
                    vec = [states[s] * (prod(u[:s]) ** 2)] + [(u[j] / roots[j]) ** 2 for j in range(s, t)]
                    den_lcm, num_gcd = 1, 0
                    for val in vec:
                        den_lcm = lcm(den_lcm, val.denominator)
                        num_gcd = gcd(num_gcd, abs(val.numerator))
                    finite = F(den_lcm, num_gcd)
                    real = states[t] * (roots[t] ** 2)
                    assert 1 <= real < F(roots[t], roots[t] - 1) ** 2
                    h_pow = ((finite * real) ** dim) * ((prod(u) / prod(roots[s:t + 1])) ** 2)
                    miss = [F(n_j) / u_j for n_j, u_j in zip(roots[:t], u)]
                    price = prod((x.numerator ** m) * x.denominator for x in miss)
                    rhs = ((seed.denominator * real) ** dim) * ((F(prod(roots[:s]), roots[t]) * price) ** 2)
                    assert h_pow <= rhs
                    d1_checks += 1

    # Also test a terminating rational shadow at its exact terminal cut t = T (r_T = n_T^{-2}, real = 1).
    term_roots = [5, 13, 49, 345, 6410, 513201]
    term_seed = sum(F(1, n * n) for n in term_roots)
    t_states = [term_seed]
    cur_r = term_seed
    for idx, n in enumerate(term_roots):
        assert sq_digit(cur_r, term_roots[idx - 1] if idx else 0) == n
        cur_r -= F(1, n * n)
        t_states.append(cur_r)
    assert cur_r == 0
    # At terminal index T = 5 (m = 4, s = 1, dim = 5), r_T = t_states[5] == 1 / term_roots[5]^2:
    T_idx, m_t, s_t, dim_t = 5, 4, 1, 5
    assert t_states[T_idx] * (term_roots[T_idx] ** 2) == 1
    u_zero_err = list(map(F, term_roots[:T_idx]))
    vec_t = [t_states[s_t] * (prod(u_zero_err[:s_t]) ** 2)] + [F(1)] * m_t
    den_t = 1
    num_t = 0
    for val in vec_t:
        den_t = lcm(den_t, val.denominator)
        num_t = gcd(num_t, abs(val.numerator))
    h_pow_term = (F(den_t, num_t) ** dim_t) * ((prod(u_zero_err) / prod(term_roots[s_t:T_idx + 1])) ** 2)
    rhs_term = (F(term_seed.denominator) ** dim_t) * (F(prod(term_roots[:s_t]), term_roots[T_idx]) ** 2)
    assert h_pow_term <= rhs_term

    # 4. Exact D=2 quadratic-field twisted height eq. (4) on K = Q(sqrt(2)), alpha = sqrt(2)/4.
    # Tests second infinite place v_2 (sqrt(2) -> -sqrt(2)), ramified p=2, split/inert odd primes, and -L_t/2.
    qa, qb = F(0), F(1, 4)
    q_states, q_roots = [(qa, qb)], []
    for _ in range(9):
        qn = quad_sq_digit(qa, qb, q_roots[-1] if q_roots else 0)
        q_roots.append(qn)
        qa -= F(1, qn * qn)
        assert 2 * qb * qb > qa * qa
        q_states.append((qa, qb))
    assert q_roots[:6] == [2, 4, 5, 31, 280, 4354]

    d2_checks = 0
    for t in range(3, 8):
        for m in range(1, 5):
            if t - m < 1:
                continue
            s, dim = t - m, m + 1
            a_s, b_s = q_states[s]
            # Verify second infinite place v_2 has |a_s - b_s*sqrt(2)| < 1, so max_i at v_2 is 1
            assert 1 + a_s > 0 and 2 * b_s * b_s < (1 + a_s) ** 2
            norm_num = abs(8 * (a_s.numerator ** 2) - (a_s.denominator ** 2))
            for u in (list(map(F, q_roots[:t])), [F(1)] * t,
                      [F(3 ** (j % 3), 2 ** (j % 4)) for j in range(t)]):
                u_star = prod(u[:s])
                ustar_sq = u_star * u_star
                other_sq = [(u[j] / q_roots[j]) ** 2 for j in range(s, t)]
                primes_bag = {2}
                for num_val in ([a_s.numerator, a_s.denominator, u_star.numerator,
                                 u_star.denominator, norm_num]
                                + [q_v.numerator for q_v in other_sq]
                                + [q_v.denominator for q_v in other_sq]):
                    if num_val != 0:
                        primes_bag.update(factor_dict(abs(num_val)).keys())

                def vp_q(frac, p):
                    return (vp(frac.numerator, p) if frac.numerator else 10 ** 9) - vp(frac.denominator, p)

                fin_2d = F(1)
                for p in primes_bag:
                    va = vp_q(a_s, p)
                    vu2 = vp_q(ustar_sq, p)
                    if p == 2:
                        e0 = max(3, -2 * va) - 2 * vu2
                        emax = max([e0] + [-2 * vp_q(qv, 2) for qv in other_sq])
                        fin_2d *= F(2) ** (emax * dim)
                    else:
                        ov = [-vp_q(qv, p) for qv in other_sq]
                        if va < 0:
                            emax = max([-va - vu2] + ov)
                            fin_2d *= F(p) ** (2 * emax * dim)
                        elif va > 0 or norm_num % p != 0:
                            emax = max([-vu2] + ov)
                            fin_2d *= F(p) ** (2 * emax * dim)
                        else:
                            vn = vp(norm_num, p)
                            emax1 = max([-vn - vu2] + ov)
                            emax2 = max([-vu2] + ov)
                            fin_2d *= F(p) ** ((emax1 + emax2) * dim)

                center_2d = (F(prod(u), prod(q_roots[s:t])) ** 4) / F(q_roots[t] ** 2)
                miss = [F(nj) / uj for nj, uj in zip(q_roots[:t], u)]
                price = prod((x.numerator ** m) * x.denominator for x in miss)
                rhs_2d = (F(8) ** dim) * F(prod(q_roots[:s]) ** 4, q_roots[t] ** 2) * (price ** 4)
                assert fin_2d * center_2d <= rhs_2d
                d2_checks += 1

    # 5. Determinant domination at spacing g >= 3 and mod-3 pigeonhole sharpness 3*(d-1)
    for d in range(2, 7):
        # 3*(d-1) starts can have <= d-1 per residue class mod 3, avoiding a spacing->=3 d-tuple:
        avoid = list(range(3 * (d - 1)))
        assert all(len([x for x in avoid if x % 3 == r]) == d - 1 for r in range(3))
        # Any 3*(d-1) + 1 distinct integers contain d elements in one mod-3 class (spacing >= 3):
        forced = list(range(3 * (d - 1) + 1))
        assert any(len([x for x in forced if x % 3 == r]) >= d for r in range(3))

    # Check 5-row spacing-3 determinant reverse-permutation dominance on 1/3:
    # Note at s=2 (7 -> 49 quadratic jump, small height), adjacent ratio growth is ~70.75 < 120,
    # confirming why §2 requires "late rows"; from s=3 onward, every ratio jump exceeds 8688 > 120.
    r = F(1, 3)
    st13, rt13 = [r], []
    for _ in range(20):
        n = sq_digit(r, rt13[-1] if rt13 else 0)
        rt13.append(n)
        r -= F(1, n * n)
        st13.append(r)
    assert F(1, rt13[5] ** 2) * F(1, rt13[3] ** 2) < 120 * F(1, rt13[2] ** 2) * F(1, rt13[6] ** 2)
    rows13 = []
    for s in (3, 6, 9, 12, 15):
        rows13.append([F(1, n * n) for n in rt13[s:s + 4]] + [st13[s + 4]])
    for r_prev, r_nxt in zip(rows13, rows13[1:]):
        for col in range(4):
            assert r_nxt[col] * r_prev[col + 1] > 120 * r_prev[col] * r_nxt[col + 1]
    perm_vals = {}
    for p_tup in permutations(range(5)):
        val = F(1)
        for ri, ci in enumerate(p_tup):
            val *= rows13[ri][ci]
        perm_vals[p_tup] = val
    rev_val = perm_vals.pop((4, 3, 2, 1, 0))
    assert rev_val > sum(perm_vals.values())

    # Adversarial forced-digit check on 3/5: roots[:14] == [2..15], violating r_i < Delta(n_{i-1}) before skip.
    r35 = F(3, 5)
    rt35 = []
    violated_ordinary = False
    for _ in range(14):
        n = sq_digit(r35, rt35[-1] if rt35 else 0)
        rt35.append(n)
        r35 -= F(1, n * n)
        if n >= 4 and r35 >= sq_delta(n):
            violated_ordinary = True
    assert rt35 == list(range(2, 16)) and violated_ordinary
    print(f"R6-X T1/T2: EF minors, D=1 ({d1_checks}+terminal) & D=2 Q(sqrt 2) ({d2_checks}) heights, det PASS")


def audit_r6_x_countermodels_and_block_boundaries():
    # 1. §4.2 Block-replacing packages: specifically test cross-block windows of length h.
    odd_primes = (p for p in range(3, 20000, 2) if is_prime(p))
    h = 7
    p0 = next(odd_primes)
    supports = [{p0}]
    roots_pkg = []
    used = {p0}
    # Build blocks [1,2), [2,4), [4,8), [8,16) (indices 1..15)
    for N in (1, 2, 4, 8):
        pkgs = [tuple(next(odd_primes) for _ in range(N)) for _ in range(h)]
        for pkg in pkgs:
            assert not used.intersection(pkg)
            used.update(pkg)
        for idx in range(N, 2 * N):
            pkg = pkgs[(idx - N) % h]
            supports.append(set(pkg))
    assert len(supports) == 16
    # Crucial cross-block test: for every i >= h, the last h supports supports[i-h : i] are pairwise disjoint.
    for i in range(h, len(supports)):
        window = supports[i - h:i]
        union_all = set().union(*window)
        assert len(union_all) == sum(len(s_k) for s_k in window)

    # 2. §4.3 Common-prefix partial-numerator construction tested on a block-package schedule too.
    p_iter = (p for p in range(3, 5000, 2) if is_prime(p))
    h_small = 5
    bases = [next(p_iter)]
    for N in (1, 2, 4, 8):
        pkgs = [prod(next(p_iter) for _ in range(N)) for _ in range(h_small)]
        for idx in range(N, 2 * N):
            bases.append(pkgs[(idx - N) % h_small])
    # Generate 12 strictly greedy package-power roots
    bases = bases[:12]
    for i in range(h_small, len(bases)):
        w_b = bases[i - h_small:i]
        assert all(gcd(w_b[u], w_b[v]) == 1 for u in range(h_small) for v in range(u + 1, h_small))

    roots_b, exps_b = [], []
    for i, base_val in enumerate(bases):
        tgt = (1 << 160) if i == 0 else (isqrt(roots_b[-1] ** 3) + 1) * (4 if i % 2 else 8)
        k = 1
        while (base_val ** k) < tgt:
            k += 1
        n_val = base_val ** k
        roots_b.append(n_val)
        exps_b.append((base_val, k))

    # Build B_0 = 2^(2*e0) large enough to cover the first h_small cuts
    e2 = 4 * roots_b[h_small].bit_length() + 256
    if e2 % 2 == 1:
        e2 += 1
    B = 1 << e2
    n0, n1 = roots_b[0], roots_b[1]
    A0 = B // (n0 * n0) + 3 * (B // (n1 * n1))
    if A0 % 2 == 0:
        A0 += 1
    assert 2 * B < (A0 * n0 * n0 - B) * (n1 * n1) // (n0 * n0) < 4 * B
    assert sq_digit(F(A0, B)) == n0
    F_cur = A0
    base_orders = {2: e2}
    mismatches = 0
    for i in range(len(roots_b) - 1):
        ni, ny = roots_b[i], roots_b[i + 1]
        if i > 0:
            D_mod = 1
            for b_key, ord_v in base_orders.items():
                assert ord_v >= 5
                D_mod *= b_key ** (ord_v // 5)
            lo_A = (B + ni * ni - 1) // (ni * ni) + (B + ny * ny - 1) // (ny * ny)
            hi_A = (B + ni * ni - 1) // (ni * ni) + (2 * B) // (ny * ny)
            assert hi_A - lo_A >= D_mod
            Ai = lo_A + ((F_cur - lo_A) % D_mod)
            assert (Ai - F_cur) % D_mod == 0
            assert gcd(Ai, B) == 1 and sq_digit(F(Ai, B)) == ni
            assert F(Ai, B) < sq_delta(roots_b[i - 1])
            mismatches += int(Ai != F_cur)
        assert gcd(F_cur, B) == 1
        b_key, k_pow = exps_b[i]
        old_ord = base_orders.get(b_key, 0)
        assert 2 * k_pow > old_ord
        mult = b_key ** (2 * k_pow - old_ord)
        B *= mult
        F_cur = mult * F_cur - exact_div(B, ni * ni)
        assert F_cur > 0
        base_orders[b_key] = 2 * k_pow
    assert mismatches == len(roots_b) - 2
    print("R6-X §4: cross-block package disjointness & package partial-numerator model PASS")


def audit_r6_x_parity_and_unit_cascade():
    # 1. Parity ledger eq. (8) including explicit p=2 odd-order birth & removal count identity
    # Explicit p=2 birth witness: p=2, m=5 -> n=10, B=4*(25-2)=92, E=G=8=2^3, B'=2*25*23=1150
    r_p2 = F(1, 92)
    assert sq_digit(r_p2) == 10
    r_p2_nxt = r_p2 - F(1, 100)
    assert r_p2_nxt == F(1, 1150)
    u_92 = {p for p, e in factor_dict(92).items() if e % 2 == 1}
    u_1150 = {p for p, e in factor_dict(1150).items() if e % 2 == 1}
    assert u_92 == {23} and u_1150 == {2, 23} and (u_1150 - u_92) == {2}

    # Check eq. (9) specifically on tie cases v_p(d) == 2*v_p(n) where v_p(B) > 2*v_p(n).
    # Take n = 15 (v_3(n)=1, v_3(n^2)=2), d = 9 (v_3(d)=2): B = 225 - 9 = 216 = 2^3 * 3^3 (v_3(B)=3 > 2).
    n_tie, d_tie = 15, 9
    B_tie = n_tie * n_tie - d_tie
    assert vp(B_tie, 3) == 3 > 2 * vp(n_tie, 3) == vp(d_tie, 3) == 2
    assert sq_digit(F(1, B_tie)) == n_tie
    B_tie_nxt = exact_div(B_tie * n_tie * n_tie, d_tie)
    assert vp(B_tie_nxt, 3) == 3
    assert exact_div(B_tie, gcd(B_tie, B_tie_nxt)) == exact_div(d_tie, gcd(d_tie, n_tie * n_tie)) == 1

    # 2. Unconditional Odd-(t > 1) Lemma check: Q = c'*h^2 / D' is ALWAYS a positive integer
    # with 4Q == c' (mod t) and 4Q < c'*t for all odd t >= 3 and m > t/2, even when D' does not divide y^4.
    odd_lemma_cases = 0
    for t in range(3, 81, 2):
        h = exact_div(t * t - 1, 4)
        for m in range((t + 1) // 2, (t + 1) // 2 + 40):
            n = t * m
            d = t * t
            assert n >= 4 and d < 2 * n - 1
            B = n * n - d
            B_p = exact_div(B * n * n, d)
            y = sq_digit(F(1, B_p))
            D_p = y * y - B_p
            assert y == t * m * m - (t - 1) // 2
            assert D_p == t * m * m + ((t - 1) ** 2) // 4
            assert 0 < D_p < 2 * y - 1 and 4 * D_p > t ** 3
            c_p = exact_div(D_p, gcd(D_p, y * y))
            Q = exact_div(c_p * h * h, D_p)
            assert Q > 0 and (4 * Q - c_p) % t == 0 and 4 * Q < c_p * t
            assert c_p > 1  # D' never divides y^2 (next transition is never nested).
            odd_lemma_cases += 1

    # 3. Exhaustively prove zero gap-1 -> cubefree-n^2 unit continuations for all ordinary n >= 4.
    # Odd squarefree n >= 5: 4n^2 - 3n + 1 <= 16^4 = 65536 => n <= 128.
    for n in range(5, 130, 2):
        if any(e > 1 for e in factor_dict(n).values()):
            continue
        y2 = n ** 3 - (n - 1) // 2
        D_p = n ** 3 + ((n - 1) ** 2) // 4
        assert 4 * D_p == (n + 1) * (4 * n * n - 3 * n + 1)
        assert gcd(4 * n * n - 3 * n + 1, n * n - 1) <= 16
        assert (y2 ** 4) % D_p != 0
    assert 4 * (129 ** 2) - 3 * 129 + 1 > 16 ** 4

    # Even squarefree n = 2*u >= 6 (u >= 3 odd squarefree):
    # 4u(8u^2 - 1)^2 + (u - 1)^2 <= (196*192)^4 => u <= 1509 (at u=1511 it strictly exceeds (196*192)^4).
    cap_even = (196 * 192) ** 4
    for u in range(3, 1515, 2):
        if any(e > 1 for e in factor_dict(u).values()):
            continue
        four_D = 4 * u * ((8 * u * u - 1) ** 2) + (u - 1) ** 2
        assert gcd(four_D, u * u - 1) <= 196 * 192
        D_p = exact_div(four_D, 4)
        h = exact_div(u * u - 1, 4)
        y3 = D_p - h
        assert (y3 ** 4) % D_p != 0
    assert 4 * 1511 * ((8 * 1511 * 1511 - 1) ** 2) + 1510 ** 2 > cap_even

    # 4. Adversarial finite no-lookahead boundary witness:
    # B0 = 35 (n=6, d=1) -> B1 = 1260 (n=36, d=36) -> B2 = 45360 (n=213, d=9) -> B3 = 228659760.
    # Three consecutive cubefree square unit steps (N=3, C=0, J_i=empty, |U(B0)|=|U(B3)|=2),
    # giving N = 3 > 2 = |U(B0)| - |U(B3)| + sum|J_i| + 3C + 2 before step 4 leaves the unit family.
    r_fin = F(1, 35)
    gaps_fin = []
    for _ in range(3):
        assert r_fin.numerator == 1
        nf = sq_digit(r_fin)
        df = nf * nf - r_fin.denominator
        assert all(e <= 2 for e in factor_dict(df).values()) and isqrt(df) ** 2 == df
        gaps_fin.append(df)
        r_fin -= F(1, nf * nf)
    assert r_fin == F(1, 228659760) and gaps_fin == [1, 36, 9]
    u_start = {p for p, e in factor_dict(35).items() if e % 2 == 1}
    u_end = {p for p, e in factor_dict(228659760).items() if e % 2 == 1}
    assert u_start == u_end == {5, 7}
    # Step 4 leaves the unit family, confirming eq. (11) requires the 3-step unit lookahead.
    n4 = sq_digit(r_fin)
    assert (r_fin - F(1, n4 * n4)).numerator > 1

    # 5. Ordinary-nesting halving return to gap 1 from power-of-2 root n = 2^a >= 4:
    for a_pow in (2, 3, 4):
        n_init = 1 << a_pow
        r_nest = F(1, n_init * n_init - 1)  # gap 1 with root 2^a
        # Step 0: gap 1 -> next gap (2^a)^2; then a-1 halvings reach gap 4 (root t=2), next step returns to gap 1.
        for step_idx in range(a_pow + 1):
            assert r_nest.numerator == 1
            nn = sq_digit(r_nest)
            dd = nn * nn - r_nest.denominator
            assert nn % isqrt(dd) == 0 and isqrt(dd) ** 2 == dd
            r_nest -= F(1, nn * nn)
        # Now at the returned gap-1 state: verify gap is 1 and its root is odd > 1.
        n_ret = sq_digit(r_nest)
        d_ret = n_ret * n_ret - r_nest.denominator
        assert d_ret == 1 and n_ret % 2 == 1 and n_ret > 1
        # Next step has odd square gap n_ret^2 (still unit since n_ret^2 | n_after^2 = n_ret^4),
        # after which the Lemma guarantees the following transition cannot be nested.
        r_nest -= F(1, n_ret * n_ret)
        n_after = sq_digit(r_nest)
        d_after = n_after * n_after - r_nest.denominator
        assert d_after == n_ret * n_ret
        r_nest2 = r_nest - F(1, n_after * n_after)
        assert r_nest2.numerator == 1
        y_next = sq_digit(r_nest2)
        D_next = y_next * y_next - r_nest2.denominator
        assert (y_next * y_next) % D_next != 0

    print(f"R6-X §5: parity p=2/ties, {odd_lemma_cases} odd-t cases, ALL ordinary gap-1 excluded, "
          f"3-step finite boundary witness PASS")


if __name__ == "__main__":
    audit_r6_o_t1_and_certificate()
    audit_r6_o_t2_t3_and_8cycle_lookback()
    audit_r6_o_t4_and_exit_bound()
    audit_r6_o_t5_and_adversaries()
    audit_r6_x_t1_t2_and_d2_heights()
    audit_r6_x_countermodels_and_block_boundaries()
    audit_r6_x_parity_and_unit_cascade()
    print("[EXACT COMPUTATION] R6-RT-OX ALL ADVERSARIAL CHECKS PASS")
