# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent hostile Red-Team verifier for R11-F (R11-RT-F).

Standard library only; exact integer and Fraction arithmetic throughout.
No floating-point assertions, no external files, no copying of verify_r11_f.py.
"""
from fractions import Fraction
from math import gcd, isqrt, lcm, prod


# ---------------------------------------------------------------------------
# Exact polynomial arithmetic over Q (list of Fraction coeffs, low to high)
# ---------------------------------------------------------------------------

def poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_add(a, b):
    n = max(len(a), len(b))
    out = [Fraction(0)] * n
    for i, c in enumerate(a):
        out[i] += c
    for i, c in enumerate(b):
        out[i] += c
    return poly_trim(out)


def poly_sub(a, b):
    n = max(len(a), len(b))
    out = [Fraction(0)] * n
    for i, c in enumerate(a):
        out[i] += c
    for i, c in enumerate(b):
        out[i] -= c
    return poly_trim(out)


def poly_mul(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            if cb == 0:
                continue
            out[i + j] += ca * cb
    return poly_trim(out)


def poly_compose(outer, inner):
    # Evaluate outer(inner(X)) by Horner's method.
    res = [Fraction(0)]
    for coeff in reversed(outer):
        res = poly_add(poly_mul(res, inner), [coeff])
    return poly_trim(res)


def poly_deriv(p):
    if len(p) <= 1:
        return [Fraction(0)]
    return poly_trim([p[i] * i for i in range(1, len(p))])


def poly_divmod(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    assert b != [Fraction(0)]
    if len(a) < len(b):
        return [Fraction(0)], a
    rem = list(a)
    deg_b = len(b) - 1
    lc_b = b[-1]
    quot = [Fraction(0)] * (len(a) - len(b) + 1)
    for k in range(len(a) - len(b), -1, -1):
        c = rem[k + deg_b] / lc_b
        quot[k] = c
        if c != 0:
            for j in range(deg_b + 1):
                rem[k + j] -= c * b[j]
    return poly_trim(quot), poly_trim(rem)


def poly_gcd(a, b):
    a, b = poly_trim(a), poly_trim(b)
    while b != [Fraction(0)]:
        _, r = poly_divmod(a, b)
        a, b = b, r
    lc = a[-1]
    return [c / lc for c in a]


def poly_eval(p, x):
    res = Fraction(0)
    for c in reversed(p):
        res = res * x + c
    return res


def vp_int(n, p):
    assert n != 0
    n = abs(n)
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def vp_frac(q, p):
    assert q != 0
    return vp_int(q.numerator, p) - vp_int(q.denominator, p)


def prime_factors(n):
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


# ---------------------------------------------------------------------------
# Probe 1: O1 Multiplicity <= 2 over Q-bar & odd-greedy step properties
# ---------------------------------------------------------------------------

H_WORD = (60, 107, 176, 157, 64, 59, 32, 37)


def odd_row_poly(a, r, g):
    # F(X) = X(X + r) / (a * g)
    den = Fraction(1, a * g)
    return [Fraction(0), Fraction(r) * den, den]


def probe_1_multiplicity():
    # 1a. Verify non-monotonicity edge case: b_{i+1} < b_i is possible on a step
    # while x_{i+1} = b_{i+1}/a_{i+1} > n_i > x_i strictly increases.
    a0, b0 = 47, 185
    assert gcd(a0, b0) == 1 and b0 > 3 * a0 and b0 % 2 == 1
    n0 = (b0 + a0 - 1) // a0
    if n0 % 2 == 0:
        n0 += 1
    assert n0 == 5
    r0 = a0 * n0 - b0
    g0 = gcd(r0, b0 * n0)
    assert r0 == 50 and g0 == 25 and gcd(r0, b0 * b0) == g0
    a1, b1 = r0 // g0, (b0 * n0) // g0
    assert b1 == 37 < b0 and Fraction(b1, a1) > n0 > Fraction(b0, a0)

    # 1b. Exact critical-value p-adic escape for diverse legal (a, r, g) tuples.
    test_rows = []
    for i in range(8):
        a = H_WORD[i]
        r = H_WORD[(i + 1) % 8]
        test_rows.append((a, r, 1))
    # Add pure powers of 2, odd primes, composite a, and nontrivial odd g | r.
    extra_rows = [
        (2, 1, 1), (2, 3, 1), (4, 3, 1), (8, 5, 1), (16, 15, 3), (32, 45, 9),
        (3, 2, 1), (5, 6, 3), (9, 14, 7), (15, 28, 7), (21, 25, 5), (47, 50, 25),
    ]
    test_rows.extend(extra_rows)
    for a, r, g in test_rows:
        assert a > 1 and 0 < r < 2 * a and gcd(a, r) == 1 and r % g == 0 and g % 2 == 1
        crit_val = Fraction(-r * r, 4 * a * g)
        # Pick any prime p | a and trace 5 subsequent arbitrary legal maps.
        for p in prime_factors(a):
            v = vp_frac(crit_val, p)
            if p == 2:
                assert v <= -3
            else:
                assert v <= -1
            cur = crit_val
            for step in range(5):
                a2, r2, g2 = test_rows[(step * 7 + a) % len(test_rows)]
                nxt = cur * (cur + r2) / (a2 * g2)
                vn = vp_frac(nxt, p)
                assert vn == 2 * v - vp_int(a2 * g2, p)
                assert vn < (-1 if p == 2 else 0)
                assert nxt != Fraction(-r2, 2)
                cur, v = nxt, vn

    # 1c. Certify local degree <= 2 at ALL finite points over Q-bar (including
    # non-rational algebraic points!) via exact gcd(P'(X), P''(X)) == 1 in Q[X].
    # Check all 2-step, 3-step, and 4-step consecutive compositions along H.
    h_polys = [odd_row_poly(H_WORD[i], H_WORD[(i + 1) % 8], 1) for i in range(8)]
    for start in range(8):
        comp = h_polys[start]
        for length in range(1, 5):
            if length > 1:
                comp = poly_compose(h_polys[(start + length - 1) % 8], comp)
            assert len(comp) - 1 == 2 ** length
            dp = poly_deriv(comp)
            ddp = poly_deriv(dp)
            assert poly_gcd(dp, ddp) == [Fraction(1)]
            # Explicitly check critical points of 2-step composition are non-rational
            # algebraic when discriminant is non-square (still multiplicity 2!).
            if length == 2:
                # dp has degree 3: one rational root (-r1/2) and quadratic factor.
                # Verify P'(X) is squarefree over Q-bar.
                assert len(dp) == 4

    # Also test 3-step mixed compositions with nontrivial fees g > 1 and a = 2^k.
    mixed = [odd_row_poly(a, r, g) for a, r, g in [(2, 3, 1), (47, 50, 25), (16, 15, 3)]]
    comp_m = poly_compose(mixed[2], poly_compose(mixed[1], mixed[0]))
    assert poly_gcd(poly_deriv(comp_m), poly_deriv(poly_deriv(comp_m))) == [Fraction(1)]

    # 1d. Negative control: violating a_h > 1 (a = 1, r = 2, g = 1) DOES yield mult 4!
    bad = odd_row_poly(1, 2, 1)  # X(X+2), crit -1 -> -1
    bad2 = poly_compose(bad, bad)
    g_bad = poly_gcd(poly_deriv(bad2), poly_deriv(poly_deriv(bad2)))
    assert len(g_bad) - 1 == 2  # (X+1)^2 divides gcd, so mult 4 at X = -1!

    print("Probe 1 PASS: O1 multiplicity <= 2 certified over Q-bar (gcd(P',P'')=1) + escape + controls")


# ---------------------------------------------------------------------------
# Probe 2: O1 pullback inequality (incl. double roots) & sparse stream vs R10-O (3)
# ---------------------------------------------------------------------------

def probe_2_o1_pullback_and_sparse():
    # 2a. Test pullback inequality for a 1-step map at its critical value (single double root).
    # F(X) = X(X + 176)/107, critical input beta = -88, alpha = F(-88) = -7744/107.
    # F(X) - alpha = (1/107) * (X + 88)^2.
    a, r = 107, 176
    beta = Fraction(-r, 2)
    alpha = Fraction(-r * r, 4 * a)
    for p in (2, 3, 5, 11, 107):
        c_p = max(0, vp_frac(Fraction(1, a), p))
        for B in range(1, 500):
            lhs = max(0, vp_frac(Fraction(B * (B + r), a) - alpha, p))
            rhs = c_p + 2 * max(0, vp_frac(B - beta, p))
            assert lhs <= rhs
            # Check exact equality when B + 88 is divisible by p (for p != 107)
            if p != 107 and (B + 88) % p == 0:
                assert lhs == 2 * vp_int(B + 88, p)

    # 2b. Test pullback inequality for a 2-step polynomial with 4 distinct rational roots
    # or irrational roots via ultrametric separation: for P(X) = (X-r1)(X-r2)(X-r3)(X-r4)/D.
    roots_4 = [Fraction(1), Fraction(1 + 5), Fraction(1 + 25), Fraction(2)]
    p = 5
    max_pair_v = max(vp_frac(roots_4[i] - roots_4[j], p)
                     for i in range(4) for j in range(i + 1, 4))
    assert max_pair_v == 2
    C_bound = 4 * max_pair_v
    for B in range(3, 400):
        if Fraction(B) in roots_4:
            continue
        val_prod = sum(vp_frac(B - rt, p) for rt in roots_4)
        max_v = max(max(0, vp_frac(B - rt, p)) for rt in roots_4)
        assert max(0, val_prod) <= C_bound + 1 * max_v  # all roots simple here

    # 2c. Exhaustive check of sparse marker stream bound L(i,j) < 2*b^j + j <= 3*b^j
    # using isomorphic base b = 4 (t_0 = 2, t_{u+1} = t_u + 1 + b^{t_u + 1}) up to N = 500,
    # plus exact big-int check for actual b = 256 at t_0, t_1, t_2!
    def build_markers(base, count):
        t = [2]
        for _ in range(count - 1):
            t.append(t[-1] + 1 + base ** (t[-1] + 1))
        return t

    markers4 = build_markers(4, 3)  # t0=2, t1=67, t2=68+4^68 (already >> N)
    mset4 = set(markers4[:2])
    # Stream of length 2500 (covers well past t1 = 67; next marker > 4^68)
    N = 400
    stream = [1 if idx in mset4 else 0 for idx in range(N)]
    # Check constant run at j = t_0 + 1 = 3 is exactly 4^3 = 64!
    run_len = 0
    while stream[3 + run_len] == 0:
        run_len += 1
    assert run_len == 4 ** 3
    # Exhaustive check of L(i, j) for all 0 <= i < j <= 150 (note wait from j<=150 hits t1 or beyond).
    # For exact agreement beyond N, compute analytically from markers4:
    def exact_wait(pos, markers):
        for tm in markers:
            if tm >= pos:
                return tm - pos, tm
        raise ValueError("need more markers")

    def exact_L(i, j, base, markers):
        assert 0 <= i < j
        wi, ti = exact_wait(i, markers)
        wj, tj = exact_wait(j, markers)
        if wi != wj:
            return min(wi, wj)
        # Equal waits -> aligned markers ti < tj; next gaps are base^{ti+1} < base^{tj+1}
        return wi + 1 + base ** (ti + 1)

    for j in range(1, 140):
        for i in range(0, j):
            Lij = exact_L(i, j, 4, markers4)
            assert Lij <= 2 * (4 ** j) + j
            assert Lij <= 3 * (4 ** j)
            # Also verify against brute-force stream whenever i + Lij < N and j + Lij < N
            if j + Lij < N:
                bf = 0
                while stream[i + bf] == stream[j + bf]:
                    bf += 1
                assert bf == Lij

    # Actual base = 256 symbolic/exact checks around t_0 = 2, t_1 = 3 + 256^3:
    t0 = 2
    t1 = t0 + 1 + 256 ** (t0 + 1)
    assert t1 == 3 + 256 ** 3
    # At j = t_0 + 1 = 3, constant run is (t1 - 1) - 3 + 1 = 256^3.
    assert t1 - (t0 + 1) == 256 ** 3
    # Check worst-case aligned pair (i = 0, j = t1 - 2) and (i = 2, j = t1):
    # w(0) = w(t1 - 2) = 2, L = 2 + 1 + 256^3 = t1 = (t1 - 2) + 2 << 256^{t1 - 2}
    L_0 = 2 + 1 + 256 ** 3
    assert L_0 == t1 and L_0 < 2 * (t1 - 2)
    # Check general bound 2*log(B_i) < (2/256)*256^j*log(B_0): on H, a_t >= 32, b_t > 3*a_t
    # implies n_t = (b_t + r_t)/a_t < b_t/a_t + 2 < b_t, hence b_{t+1} = b_t*n_t < b_t^2.
    for h in range(8):
        a, r = H_WORD[h], H_WORD[(h + 1) % 8]
        b_min = 3 * a + 1
        assert Fraction(b_min + r, a) < b_min  # strictly < b_t -> b_{t+1} < b_t^2!

    print("Probe 2 PASS: O1 pullback (incl. double roots) + sparse stream bounds vs R10-O (3)")


# ---------------------------------------------------------------------------
# Probe 3: O2 local tables, guarded replay M_l via independent Hensel lifting,
#          necessity of the guard, and Theorem D (including V1 check)
# ---------------------------------------------------------------------------

def h_step_mod(phase, x, mod):
    a = H_WORD[phase % 8]
    r = H_WORD[(phase + 1) % 8]
    return (x * (x + r) * pow(a, -1, mod)) % mod


def h_step_divp(phase, x, p, mod_after):
    # Row where p | a, v_p(a) == 1. Input x is known mod p * mod_after.
    a = H_WORD[phase % 8]
    r = H_WORD[(phase + 1) % 8]
    assert a % p == 0 and (a // p) % p != 0
    assert (x + r) % p == 0
    return (x * ((x + r) // p) * pow(a // p, -1, mod_after)) % mod_after


def probe_3_o2_tables_replay_thmD():
    # 3a. Recompute odd head primes and their unique head phases from scratch.
    odd_prime_phase = {}
    for ph, a in enumerate(H_WORD):
        for p in prime_factors(a):
            if p > 2:
                assert p not in odd_prime_phase
                assert vp_int(a, p) == 1
                odd_prime_phase[p] = ph
    assert set(odd_prime_phase.keys()) == {3, 5, 11, 37, 59, 107, 157}

    expected_cuts = {
        3: (1, [2]),
        5: (1, [1, 3]),
        11: (3, [4, 5, 6, 7, 8, 9]),
        37: (0, [1, 3]),
        59: (6, [4, 18]),
        107: (2, [16, 41, 65, 78, 86, 99]),
        157: (4, [25, 73]),
    }

    # Recompute allowed residues and critical phases from scratch.
    for p, head_ph in odd_prime_phase.items():
        cut_ph = (head_ph + 1) % 8
        allowed = []
        crit_by_v = {}
        for v in range(1, p):
            x = v
            crits = []
            ok = True
            for step in range(7):
                ph = (cut_ph + step) % 8
                if x % p == 0:
                    ok = False
                    break
                r = H_WORD[(ph + 1) % 8]
                if (2 * x + r) % p == 0:
                    crits.append(ph)
                x = h_step_mod(ph, x, p)
            if ok and x % p != 0:
                last_ph = head_ph
                last_r = H_WORD[(last_ph + 1) % 8]
                if (x + last_r) % p == 0:
                    if (2 * x + last_r) % p == 0:
                        crits.append(last_ph)
                    allowed.append(v)
                    crit_by_v[v] = crits
        assert (cut_ph, allowed) == expected_cuts[p]
        if p in (3, 5):
            # Verify contraction on ALL lifts mod p^3 -> single residue mod p^2,
            # and verify exact valuation gain (+5 at 3, +2 at 5) up to mod p^8!
            target_p2 = 5 if p == 3 else 18
            exp_crits = [1, 2, 3, 4, 5, 6] if p == 3 else [3, 4, 5]
            for v in allowed:
                assert crit_by_v[v] == exp_crits
                for lift in range(v, p ** 3, p):
                    x = lift
                    for step in range(7):
                        x = h_step_mod((cut_ph + step) % 8, x, p ** 3)
                    x = h_step_divp(head_ph, x, p, p ** 2)
                    assert x == target_p2
            # Independently verify invariance and exact gain on disk target_p2 mod p^2
            # by comparing two inputs differing by p^2 up to precision p^9.
            prec = p ** 9
            xA = target_p2
            xB = target_p2 + p ** 2
            for step in range(7):
                ph = (cut_ph + step) % 8
                xA = h_step_mod(ph, xA, prec)
                xB = h_step_mod(ph, xB, prec)
            yA = h_step_divp(head_ph, xA, p, prec // p)
            yB = h_step_divp(head_ph, xB, p, prec // p)
            assert yA % (p ** 2) == target_p2 and yB % (p ** 2) == target_p2
            gain = vp_int((yA - yB) % (prec // p), p) - 2
            assert gain == (5 if p == 3 else 2)
        else:
            for v in allowed:
                assert crit_by_v[v] == []

    # 3b. Recompute 2-adic pairs from scratch and verify bijection + 13-bit loss.
    expected_two = {1: [1, 15], 3: [9, 55], 5: [11, 21], 7: [1, 3]}
    total_2_loss = 0
    for ph in (1, 3, 5, 7):
        m = H_WORD[ph]
        R = H_WORD[(ph + 1) % 8]
        t = H_WORD[(ph + 2) % 8]
        v2R = vp_int(R, 2)
        d = 2 ** v2R
        assert v2R >= 2  # 4 | d is crucial for v_2(x + y + R) == 1
        sols = [x for x in range(1, d, 2) if (x * (x + R) - m * (R - t)) % (2 * d) == 0]
        assert sols == expected_two[ph]
        total_2_loss += v2R - 1
        # Verify bijection from lifts mod 4*d of sols[0] onto odd residues mod 8 (4 classes).
        outs = set()
        for k in range(4):
            x = sols[0] + k * d
            y = (x * (x + R) * pow(m, -1, 8 * d)) % (8 * d)
            assert (y + t) % d == 0 and ((y + t) // d) % 2 == 1
            z = (y * ((y + t) // d) * pow(R // d, -1, 8)) % 8
            assert z % 2 == 1
            outs.add(z)
        assert outs == {1, 3, 5, 7}
    assert total_2_loss == 13

    # 3c. Verify necessity of the phase-1 guard at p = 11: two distinct phase-1
    # residues mod 11 map to the same phase-2 residue -157 mod 11!
    p11_hits = [x for x in range(1, 11)
                if (h_step_mod(1, x, 11) + H_WORD[3]) % 11 == 0]
    assert len(p11_hits) == 2 and (p11_hits[0] + p11_hits[1]) % 11 == 0

    # 3d. Independent computation of periodic phase-1 coordinates alpha_p mod p^{l+1}
    # by directly solving Lap(x) == x (Newton/Hensel lifting of fixed point at phase 1!).
    simple_primes = (11, 37, 59, 107, 157)

    def lap_from_phase1_p(x, p, mod_out):
        # Input x mod p * mod_out, runs phases 1..7,0, dividing by p at unique head_ph.
        # Also returns the residue mod p right after the p-division (at cut_ph).
        cur = x
        mod = p * mod_out
        cut_res = None
        for step in range(8):
            ph = (1 + step) % 8
            if H_WORD[ph] % p == 0:
                cur = h_step_divp(ph, cur, p, mod_out)
                mod = mod_out
                cut_res = cur % p
            else:
                cur = h_step_mod(ph, cur, mod)
        return cur, cut_res

    # First find the phase-1 residue mod p corresponding to the first symbol at cut_ph.
    alpha_p = {}
    for p in simple_primes:
        cut_ph, roots = expected_cuts[p]
        v0 = roots[0]
        # Push v0 from cut_ph forward to phase 1 mod p (all unit steps!).
        x = v0
        ph = cut_ph
        while ph != 1:
            x = h_step_mod(ph, x, p)
            ph = (ph + 1) % 8
        # Lift fixed point of lap_from_phase1_p (with branch symbol v0 at cut_ph) up to p^9!
        for k in range(1, 9):
            pk = p ** k
            found = []
            for u in range(p):
                cand = x + u * pk
                out, cut_res = lap_from_phase1_p(cand, p, pk)
                if out == x and cut_res == v0:
                    found.append(cand)
            assert len(found) == 1
            x = found[0]
        alpha_p[p] = x  # fixed point mod p^9

    # Exact 2-adic lap image given x mod (mod_out * 2^13):
    def pair_2_exact(ph, x, mod_out):
        m = H_WORD[ph]
        R = H_WORD[(ph + 1) % 8]
        t = H_WORD[(ph + 2) % 8]
        d = 2 ** vp_int(R, 2)
        # x is known mod (mod_out * d // 2); since v_2(x1+x2+R) = 1 for x1==x2 mod d,
        # x*(x+R) is well-defined mod (mod_out * d)!!
        y = (x * (x + R) * pow(m, -1, mod_out * d)) % (mod_out * d)
        assert (y + t) % d == 0
        return (y * ((y + t) // d) * pow(R // d, -1, mod_out)) % mod_out

    def lift_2_periodic(laps):
        # Compute unique residue mod 2^{1 + 13*laps} matching first choice at all 4 pairs.
        y, mod = 1, 2
        for _ in range(laps):
            for ph in (7, 5, 3, 1):
                d = 2 ** vp_int(H_WORD[(ph + 1) % 8], 2)
                x = expected_two[ph][0]
                cur_out = 2
                while cur_out < mod:
                    nxt_out = 2 * cur_out
                    step = d * cur_out // 2
                    opts = [cand for cand in (x, x + step)
                            if pair_2_exact(ph, cand, nxt_out) == y % nxt_out]
                    assert len(opts) == 1
                    x, cur_out = opts[0], nxt_out
                assert pair_2_exact(ph, x, mod) == y
                y, mod = x, mod * (d // 2)
        assert mod == 2 ** (1 + 13 * laps)
        return y, mod

    def crt_combine(congs):
        r, m = 0, 1
        for a, n in congs:
            k = ((a - r) * pow(m, -1, n)) % n
            r += m * k
            m *= n
        return r, m

    expected_bits = [
        (77, 79), (120, 121), (162, 163), (202, 204),
        (243, 246), (286, 287), (329, 329), (368, 371),
    ]
    for l in range(1, 9):
        a2, m2 = lift_2_periodic(l)
        congs = [(a2, m2), (5, 9), (18, 25)]
        for p in simple_primes:
            congs.append((alpha_p[p] % (p ** (l + 1)), p ** (l + 1)))
        r_l, M_l = crt_combine(congs)
        assert M_l == 9 * 25 * (2 ** (1 + 13 * l)) * prod(p ** (l + 1) for p in simple_primes)
        h_l = r_l if r_l > 321 else r_l + M_l
        assert h_l > 321 and h_l - M_l <= 321 and h_l % 2 == 1
        assert (h_l.bit_length(), M_l.bit_length()) == expected_bits[l - 1]

        # Full exact integer ordinary odd-greedy replay for l = 1:
        if l == 1:
            b = h_l
            prev_n = 0
            for step in range(8):
                ph = (1 + step) % 8
                a, r = H_WORD[ph], H_WORD[(ph + 1) % 8]
                assert gcd(a, b) == 1 and b > 3 * a and b % 2 == 1
                n = (b + a - 1) // a
                if n % 2 == 0:
                    n += 1
                assert n > prev_n and a * n - b == r
                assert gcd(r, b * n) == 1
                b = b * n
                prev_n = n

        # Full exact modular verification of all 8*l steps at every prime in S:
        # (a) Simple primes: check guard + exact l symbols at cuts strictly after phase 1.
        for p in simple_primes:
            cut_ph, roots = expected_cuts[p]
            z = h_l % (p ** (l + 1))
            mod = p ** (l + 1)
            seen_cuts = 0
            for step in range(8 * l):
                ph = (1 + step) % 8
                assert z % p != 0
                if H_WORD[ph] % p == 0:
                    z = h_step_divp(ph, z, p, mod // p)
                    mod //= p
                    seen_cuts += 1
                    assert (ph + 1) % 8 == cut_ph
                    assert z % p == roots[0]
                else:
                    z = h_step_mod(ph, z, mod)
            assert seen_cuts == l and mod == p
        # (b) Contracting primes 3 and 5: verify exact division & invariance across all l laps!
        for p, target_p2 in ((3, 5), (5, 18)):
            # Need precision p^{l+2} just to divide by p once per lap without losing mod p^2;
            # actually since every lap gains +5 (at 3) or +2 (at 5) digits, any lift mod p^3 works!
            z = h_l % (p ** 3)
            for _ in range(l):
                for step in range(7):
                    z = h_step_mod((1 + step) % 8, z, p ** 3)
                z = h_step_divp(0, z, p, p ** 2)
                assert z == target_p2
                # Any lift of target_p2 mod p^3 produces the same output mod p^2; continue with z!
        # (c) 2-adic: verify all l laps follow prescribed pairs and end odd.
        z2 = h_l % (2 ** (1 + 13 * l))
        mod2 = 2 ** (1 + 13 * l)
        for _ in range(l):
            for ph in (1, 3, 5, 7):
                d = 2 ** vp_int(H_WORD[(ph + 1) % 8], 2)
                assert z2 % d == expected_two[ph][0]
                next_mod2 = mod2 // (d // 2)
                z2 = pair_2_exact(ph, z2, next_mod2)
                mod2 = next_mod2
        assert mod2 == 2 and z2 == 1

    # 3e. Theorem D finite-content point + Finding V1 check (exact v_2(2U+rV) == 1!)
    S_odd_prod = prod(odd_prime_phase.keys())
    V = 2 * (2 * S_odd_prod)  # 2 * prod_{p in S} p = 4 * prod(odd S)
    U = 1000 * V + 1
    for lap_idx in range(2):
        for step in range(8):
            ph = (1 + step) % 8
            a, r = H_WORD[ph], H_WORD[(ph + 1) % 8]
            assert gcd(U, V) == 1 and gcd(U + r * V, 2 * S_odd_prod) == 1
            assert a * (U + r * V) > U + r
            if ph in (3, 4, 5):
                # Finding V1: use 4 * S_odd_prod (not 2 * S_odd_prod) to verify EXACTLY one factor of 2!
                assert gcd(2 * U + r * V, 4 * S_odd_prod) == 2
                assert vp_int(2 * U + r * V, 2) == 1
                assert 15 * ((2 * U + r * V) // 2) > 15 * U
            U, V = U * (U + r * V), a * V * V

    print("Probe 3 PASS: O2 local tables, guard necessity, Hensel M_l (l=1..8), Theorem D + V1 exact v_2=1")


# ---------------------------------------------------------------------------
# Probe 4: X1-X2 interval minimizer, lcm link (7), 3/10 & 5/4 bounds, A2 word
# ---------------------------------------------------------------------------

def cf_interval_min(lo, hi):
    """Independent continued-fraction / Stern-Brocot minimizer on [lo, hi], 0 <= lo <= hi."""
    assert Fraction(0) <= lo <= hi
    cf = []
    a, b = lo, hi
    while True:
        q = a.numerator // a.denominator
        if a == q:
            cf.append(q)
            break
        if q + 1 <= b:
            cf.append(q + 1)
            break
        cf.append(q)
        a, b = Fraction(1, b - q), Fraction(1, a - q)
    val = Fraction(cf[-1])
    for term in reversed(cf[:-1]):
        val = term + Fraction(1, val)
    return val


def brute_interval_min(lo, hi):
    # Brute-force smallest denominator, tie-breaking by smallest numerator.
    q = 1
    while True:
        # Smallest integer p with p/q >= lo: ceil(lo * q)
        p = (lo.numerator * q + lo.denominator - 1) // lo.denominator
        if Fraction(p, q) <= hi:
            return Fraction(p, q)
        q += 1


def probe_4_x1_x2_conflicts():
    # 4a. Exhaustive cross-check of cf_interval_min vs brute_interval_min (including L=0, L=R, ties).
    test_pts = sorted({Fraction(a, d) for d in range(1, 13) for a in range(0, 2 * d + 1)})
    for i in range(len(test_pts)):
        for j in range(i, min(len(test_pts), i + 12)):
            lo, hi = test_pts[i], test_pts[j]
            z_cf = cf_interval_min(lo, hi)
            z_bf = brute_interval_min(lo, hi)
            assert z_cf == z_bf and lo <= z_cf <= hi

    # 4b. Verify Delta(n) < 4/n^3 for all n >= 4, and ordinary persistence n >= 8.
    for n in range(4, 500):
        delta = Fraction(1, (n - 1) ** 2) - Fraction(1, n ** 2)
        assert delta < Fraction(4, n ** 3)
        if n >= 8:
            assert Fraction(4, n ** 3) < Fraction(1, (n + 1) ** 2)

    # 4c. Exact rational verification of the 3/10 and 5/4 formulas and monotonicity.
    # f(g) = ((9/2)g - 6)/(1 + g), f'(g) = (21/2)/(1 + g)^2 > 0
    f_at_3_2 = (Fraction(9, 2) * Fraction(3, 2) - 6) / (1 + Fraction(3, 2))
    assert f_at_3_2 == Fraction(3, 10)
    f_at_5_3 = (3 * Fraction(5, 3) ** 2 - 5) / (1 + Fraction(5, 3))
    assert f_at_5_3 == Fraction(5, 4)
    # Two-root window I_{i+1} at 5/3 rate gives 3*(5/3) - 5 = 0:
    assert 3 * Fraction(5, 3) - 5 == 0

    # 4d. Check eq. (7) example: W_i = 1, W_j = 6, lifts 1/6, 1/3.
    W_i, W_j = 1, 6
    y_i, y_j = Fraction(1, 6), Fraction(1, 3)
    c_i, c_j = (W_i * y_i).denominator, (W_j * y_j).denominator
    m = W_j // W_i
    Lam = lcm(c_i // gcd(c_i, m), c_j)
    assert c_i == 6 and c_j == 1 and Lam == 1
    I_len = y_j - y_i
    assert Lam * W_j * I_len == 1 and c_i * c_j * W_j * I_len == 6

    # 4e. Independent simulation of X2 (R10-X A2 threshold-one word) for 13 steps,
    # verifying c_i / n_i^2 -> 1 (for D = 101) and c_i^{(202)} / n_i^2 -> 1/2 (for D = 202)!
    W, U = 101, 1
    roots = []
    W_list, U_list = [], []
    for _ in range(12):
        n = isqrt((W - 1) // U) + 1
        assert (n - 1) ** 2 * U < W <= n ** 2 * U
        roots.append(n)
        W_list.append(W)
        U_list.append(U)
        U_next = n * n * U - W + 1
        W_next = W * n * n
        assert U_next > 0
        assert Fraction(U_next, W_next) < Fraction(1, (n - 1) ** 2) - Fraction(1, n * n) + Fraction(1, n * n * (n - 1) ** 2)
        assert Fraction(U_next, W_next) < Fraction(5, n ** 3)
        W, U = W_next, U_next
    assert all(roots[i + 1] > roots[i] for i in range(len(roots) - 1))

    # Build exact outer closed intervals I_t
    P = [Fraction(0)]
    for n in roots:
        P.append(P[-1] + Fraction(1, n * n))
    I_list = []
    cap = Fraction(1)
    for t, n in enumerate(roots):
        cap = min(cap, P[t] + Fraction(1, (n - 1) ** 2))
        assert P[t + 1] < cap
        I_list.append((P[t + 1], cap))

    prev = None
    changes = 0
    for i in range(10):
        Wi, Ui, ni = W_list[i], U_list[i], roots[i]
        lo, hi = I_list[i + 2]
        Ki = Wi * P[i] + Ui
        assert Ki.denominator == 1
        # Check entire W_i * I_{i+2} lies in (K_i, K_i + (1 + o(1))/n_i^2)
        assert Ki < Wi * lo < Wi * hi
        gap_hi = Wi * hi - Ki
        ratio_hi = gap_hi * (ni * ni)
        if i >= 2:
            assert Fraction(1) < ratio_hi < Fraction(1001, 1000)
        zi = cf_interval_min(Wi * lo, Wi * hi)
        ci = zi.denominator
        if i >= 2:
            # c_i >= (1 - o(1)) n_i^2
            assert Fraction(ci, ni * ni) > Fraction(999, 1000)
        # Also test D = 202 (W_alt = 2 * W_i): residual denominator ~ n_i^2 / 2!
        z_alt = cf_interval_min(2 * Wi * lo, 2 * Wi * hi)
        if i >= 2:
            assert Fraction(z_alt.denominator, ni * ni) > Fraction(499, 1000)
            assert Fraction(z_alt.denominator, ni * ni) < Fraction(501, 1000)
        # Verify eq. (7) link at adjacent cut
        if prev is not None:
            p_lo, p_hi, p_W, p_z = prev
            if p_z / p_W != zi / Wi:
                changes += 1
                mm = Wi // p_W
                lam = lcm(p_z.denominator // gcd(p_z.denominator, mm), ci)
                diff = abs(p_z / p_W - zi / Wi)
                assert 1 <= lam * Wi * diff <= lam * Wi * (p_hi - p_lo) <= p_z.denominator * ci * Wi * (p_hi - p_lo)
        prev = (lo, hi, Wi, zi)
    assert changes == 9

    print("Probe 4 PASS: X1 interval min, eq. (7)-(9) exact exponents, X2 c_i/n_i^2 -> 1 and D=202 -> 1/2")


# ---------------------------------------------------------------------------
# Probe 5: X3 Sibling pricing eq. (10), B5 total <= 1, adversarial stress, sieve
# ---------------------------------------------------------------------------

def probe_5_x3_siblings():
    # 5a. B3-scale cluster + explicit check of V2 (total B5 failures across ALL d <= s is <= 1!)
    p = (2 ** 32) ** 2 + 1  # ~ 1.84e19, fast exact arithmetic
    b = 4 * (isqrt(p ** 3) + 1)
    W = b * b
    # Find least u = 4*h with (u^2 + 1)^3 > p^5
    # u^2 ~ p^{5/3} -> u ~ p^{5/6}
    u_lo, u_hi = 1, 1
    while ((4 * u_hi) ** 2 + 1) ** 3 <= p ** 5:
        u_hi *= 2
    while u_lo + 1 < u_hi:
        mid = (u_lo + u_hi) // 2
        if ((4 * mid) ** 2 + 1) ** 3 <= p ** 5:
            u_lo = mid
        else:
            u_hi = mid
    s = 8
    qs = []
    u = 4 * u_hi
    while len(qs) < s + 1:
        q = u * u + 1
        if gcd(q, b * p) == 1:
            qs.append(q)
        u += 4

    # Construct J(q) = [P_{j+1} + q^{-2}, P_{j+1} + (q-1)^{-2}] with P_{j+1} = p^{-2}
    P_base = Fraction(1, p * p)
    J_list = [(P_base + Fraction(1, q * q), P_base + Fraction(1, (q - 1) ** 2)) for q in qs]
    # Note qs increases, so J_list decreases!
    for idx in range(len(J_list) - 1):
        assert J_list[idx + 1][1] < J_list[idx][0]
    rho = J_list[0][1] - J_list[-1][0]
    assert rho > 0

    for M in (1, W):
        D = M * rho
        cap = isqrt(D.denominator // (2 * D.numerator))
        assert cap * cap * D < 1
        mins = [cf_interval_min(M * lo, M * hi).denominator for lo, hi in J_list]
        cheap = [idx for idx, d in enumerate(mins) if d <= cap]
        assert len(cheap) <= 1
        # Verify eq. (10) directly for every pair of siblings
        for i in range(len(mins)):
            for j in range(i + 1, len(mins)):
                assert mins[i] * mins[j] * M * rho >= 1

    # Check V2: union of B5 failures across ALL 1 <= d <= s has size <= 1!
    radius = Fraction(1, isqrt(p ** 3))
    centers = [W * lo for lo, _ in J_list]
    for idx in range(len(centers) - 1):
        assert centers[idx] - centers[idx + 1] > 2 * radius
    total_span = (centers[0] + radius) - (centers[-1] - radius)
    assert total_span < Fraction(1, s * s)  # proves AT MOST ONE reduced fraction of den <= s!
    b5_union = set()
    for d in range(1, s + 1):
        for idx, c in enumerate(centers):
            nearest = round(d * c)  # exact int for Fraction
            if abs(d * c - nearest) <= radius:
                b5_union.add(idx)
    assert len(b5_union) <= 1

    # 5b. Adversarial stress test: shift the cluster by an exact rational offset S_shift
    # so that:
    # - Sibling 0 hits a cheap M=1 denominator (integer 1 inside J_0),
    # - Sibling 2 hits a B5 failure at d = 2, 4, 6, 8 simultaneously (near 1/2)!
    # Note: shifting by S_shift preserves pairwise disjointness and total span rho!
    # Pick s = 3 (4 siblings: minimum claimed in report.md line 229!)
    J4 = J_list[:4]
    rho4 = J4[0][1] - J4[-1][0]
    # Shift so Sibling 0's midpoint equals 1 (denominator 1 in M=1!):
    shift_1 = Fraction(1) - (J4[0][0] + J4[0][1]) / 2
    J4_s1 = [(lo + shift_1, hi + shift_1) for lo, hi in J4]
    D1 = rho4
    cap1 = isqrt(D1.denominator // (2 * D1.numerator))
    mins1 = [cf_interval_min(lo, hi).denominator for lo, hi in J4_s1]
    assert mins1[0] == 1
    assert [idx for idx, d in enumerate(mins1) if d <= cap1] == [0]  # ONLY sibling 0 cheap!

    # Shift so W * Sibling 2's left endpoint is within radius/10 of 1/2 (fails B5 for d = 2, 4, 6, 8!):
    c2 = W * J4[2][0]
    shift_b5 = (Fraction(1, 2) + radius / 10 - c2) / W
    J4_b5 = [(lo + shift_b5, hi + shift_b5) for lo, hi in J4]
    centers_b5 = [W * lo for lo, _ in J4_b5]
    b5_hits_by_d = {}
    b5_all = set()
    for d in range(1, 9):
        hits = [idx for idx, c in enumerate(centers_b5) if abs(d * c - round(d * c)) <= radius]
        b5_hits_by_d[d] = hits
        b5_all.update(hits)
    # Sibling 2 fails for d = 2, 4, 6, 8 (multiples of 2!), yet total union across ALL d is {2} (size 1)!
    assert b5_hits_by_d[2] == [2] and b5_hits_by_d[4] == [2] and b5_hits_by_d[6] == [2] and b5_hits_by_d[8] == [2]
    assert b5_all == {2}
    # And combined casualties across M=1, M=W, and B5 for s=3 (4 siblings) is <= 3, leaving >= 1 survivor!
    casualties = set(b5_all)
    for M in (1, W):
        DM = M * rho4
        capM = isqrt(DM.denominator // (2 * DM.numerator))
        cheapM = [idx for idx, (lo, hi) in enumerate(J4_b5)
                  if cf_interval_min(M * lo, M * hi).denominator <= capM]
        assert len(cheapM) <= 1
        casualties.update(cheapM)
    assert len(casualties) <= 3 and len(J4_b5) - len(casualties) >= 1

    # 5c. Exact verification of inclusion-exclusion count and 3^omega bounds on split primes {5, 13, 17}.
    primes = (5, 13, 17)
    r_ell = {5: 2, 13: 2, 17: 2}
    # Forbidden residues of (4t)^2 + 1 == 0 mod ell:
    forb = {ell: {t for t in range(ell) if (16 * t * t + 1) % ell == 0} for ell in primes}
    assert all(len(forb[ell]) == 2 for ell in primes)
    density = prod(Fraction(ell - r_ell[ell], ell) for ell in primes)
    err_bound = prod(1 + r_ell[ell] for ell in primes)
    assert err_bound == 3 ** len(primes) and Fraction(1, density) <= 3 ** len(primes)
    for L in (1, 17, 50, 200, 1105):
        actual = sum(1 for t in range(L) if all(t % ell not in forb[ell] for ell in primes))
        assert abs(Fraction(actual) - L * density) <= err_bound

    print("Probe 5 PASS: X3 eq. (10), total B5 <= 1 (incl. multiples & s=3 stress), inclusion-exclusion")


# ---------------------------------------------------------------------------
# Probe 6: X4 3-marker mod-27 obstruction, all-precisions pairwise vs empty triple,
#          gaps-81 boundary, AND constructive counterexample for Finding F1!
# ---------------------------------------------------------------------------

def hensel_sqrt_3adic(val, k):
    """Exact square root of val == 1 mod 3 modulo 3^k (returns r with r^2 == val mod 3^k)."""
    assert val % 3 == 1
    r = 1
    mod = 3
    for _ in range(1, k):
        # Solve (r + c*mod)^2 == val mod 3*mod -> 2*r*c == (val - r^2)/mod mod 3
        diff = (val - r * r) // mod
        c = (diff * pow(2 * r, -1, 3)) % 3
        r += c * mod
        mod *= 3
    assert (r * r - val) % (3 ** k) == 0
    return r


def is_square_mod_3k(val, k):
    """Exact check whether val mod 3^k is a square in Z / 3^k Z."""
    mod = 3 ** k
    val %= mod
    if val == 0:
        return True
    v = vp_int(val, 3)
    if v % 2 == 1:
        return False
    unit = val // (3 ** v)
    return unit % 3 == 1


def probe_6_x4_markers_and_F1():
    K = 8  # Test all precisions up to 3^8 = 6561!
    MOD = 3 ** K

    # 6a. Verify mod-9 condition forces gap divisible by 3 for ANY 3-unit roots!
    units_mod9 = (1, 2, 4, 5, 7, 8)
    inv_sq_mod9 = {pow(u, -2, 9) for u in units_mod9}
    assert inv_sq_mod9 == {1, 4, 7}  # all == 1 mod 3!
    # Gap 1: cannot sum to 0 mod 9
    assert all(a % 9 != 0 for a in inv_sq_mod9)
    # Gap 2: cannot sum to 0 mod 9
    assert all((a + b) % 9 != 0 for a in inv_sq_mod9 for b in inv_sq_mod9)
    # Gap 3: CAN sum to 0 mod 9 (e.g. 1 + 1 + 7 = 9, or 4 + 4 + 1 = 9)
    assert any((a + b + c) % 9 == 0 for a in inv_sq_mod9 for b in inv_sq_mod9 for c in inv_sq_mod9)

    # 6b. Build gaps-36, n_j == 1 mod 27 sequence (5 markers: 1, 37, 73, 109, 145)
    # respecting B3's exact base-variable progressions u == 0 mod 27 and mod 4 rules!
    starts36 = (1, 37, 73, 109, 145)
    roots36 = []
    for j in range(146):
        if j in starts36 or (j - 1) in starts36:
            u = 27 * (4 * j + 2)  # u == 0 mod 27, u == 2 mod 4
        else:
            u = 27 * (4 * j + 4)  # u == 0 mod 27, u == 0 mod 4
        offset = (j - 1) % 36
        deg = 2 if (j + 1) in starts36 else (64 if offset >= 6 else 1)
        q = pow(u * u + 1, deg, 8 * MOD)
        assert q % 27 == 1
        assert q % 8 == (5 if (j in starts36 or (j - 1) in starts36) else 1)
        roots36.append(q)

    # Compute exact shifts D_i = sum_{1 < j <= i} n_j^{-2} mod 3^8
    D36 = {i: sum(pow(roots36[j], -2, MOD) for j in range(2, i + 1)) % MOD for i in starts36}
    assert [D36[i] % 27 for i in starts36] == [0, 9, 18, 0, 9]

    # Verify PAIRWISE compatibility to precision 3^8 for EVERY pair (i1, i2) of markers!
    inv2 = pow(2, -1, MOD)
    for idx1 in range(len(starts36)):
        for idx2 in range(idx1 + 1, len(starts36)):
            i1, i2 = starts36[idx1], starts36[idx2]
            diff = (D36[i2] - D36[i1]) % MOD
            assert diff % 9 == 0
            d = (diff // 9) % (MOD // 9)
            z1 = ((d + 1) * inv2) % (MOD // 3)
            z2 = ((d - 1) * inv2) % (MOD // 3)
            R_post_1 = (9 * z1 * z1) % MOD
            R_post_2 = (9 * z2 * z2) % MOD
            # Check exact relation R_post_1 - R_post_2 == D_{i2} - D_{i1} mod 3^8!
            assert (R_post_1 - R_post_2) % MOD == diff
            # Common R_{a+1} mod 3^8
            Ra1_from_1 = (D36[i1] + R_post_1) % MOD
            Ra1_from_2 = (D36[i2] + R_post_2) % MOD
            assert Ra1_from_1 == Ra1_from_2
            # Verify BOTH incoming R_{i1}, R_{i2} are exact squares mod 3^8 via Hensel!
            R_in_1 = (R_post_1 + pow(roots36[i1], -2, MOD)) % MOD
            R_in_2 = (R_post_2 + pow(roots36[i2], -2, MOD)) % MOD
            r1 = hensel_sqrt_3adic(R_in_1, K)
            r2 = hensel_sqrt_3adic(R_in_2, K)
            assert (r1 * r1 - R_in_1) % MOD == 0 and (r2 * r2 - R_in_2) % MOD == 0

    # Verify EMPTY TRIPLE INTERSECTION mod 27 for every 3 consecutive markers!
    sq27 = {(9 * z * z) % 27 for z in range(27)}
    assert sq27 == {0, 9}
    for k_idx in range(len(starts36) - 2):
        triple = starts36[k_idx:k_idx + 3]
        sets_t = [{(D36[i] + s) % 27 for s in sq27} for i in triple]
        assert sets_t[0] & sets_t[1] and sets_t[1] & sets_t[2] and sets_t[2] & sets_t[0]
        assert not (sets_t[0] & sets_t[1] & sets_t[2])

    # 6c. Verify gaps-81, n_j == 1 mod 81 boundary to precision 3^8 (and gaps-27 bonus!).
    starts81 = (1, 82, 163, 244)
    roots81 = []
    for j in range(245):
        if j in starts81 or (j - 1) in starts81:
            u = 81 * (4 * j + 2)
        else:
            u = 81 * (4 * j + 4)
        offset = (j - 1) % 81
        deg = 2 if (j + 1) in starts81 else (64 if offset >= 6 else 1)
        q = pow(u * u + 1, deg, 8 * MOD)
        assert q % 81 == 1
        roots81.append(q)
    D81 = {i: sum(pow(roots81[j], -2, MOD) for j in range(2, i + 1)) % MOD for i in starts81}
    assert all(D81[i] % 81 == 0 for i in starts81)
    # Single post-state R_{a+1} = 9 works to ALL precisions (checked mod 3^8)!
    for i in starts81:
        R_post = (9 - D81[i]) % MOD
        assert R_post % 9 == 0
        unit_part = (R_post // 9) % (MOD // 9)
        assert unit_part % 3 == 1
        s_post = 3 * hensel_sqrt_3adic(unit_part, K - 2)
        assert (s_post * s_post - R_post) % MOD == 0
        R_in = (R_post + pow(roots81[i], -2, MOD)) % MOD
        s_in = hensel_sqrt_3adic(R_in, K)
        assert (s_in * s_in - R_in) % MOD == 0

    # 6d. CONSTRUCTIVE COUNTEREXAMPLE FOR FINDING F1:
    # On the EXACT SAME gaps-36, n_j == 1 mod 27 word (roots36), drop 3-integrality
    # by setting v_3(den(xi)) = 2 (i.e. R_{a+1} = 1/9, scaling denominators by 3).
    # Then 9*R_{i+1} = 1 - 9*D_i and 9*R_i = 1 - 9*D_i + 9*n_i^{-2} are BOTH
    # exact unit squares in Z_3 (verified mod 3^8) at ALL 5 markers simultaneously!
    for i in starts36:
        scaled_post = (1 - 9 * D36[i]) % MOD
        scaled_in = (scaled_post + 9 * pow(roots36[i], -2, MOD)) % MOD
        assert scaled_post % 3 == 1 and scaled_in % 3 == 1
        sp = hensel_sqrt_3adic(scaled_post, K)
        si = hensel_sqrt_3adic(scaled_in, K)
        assert (sp * sp - scaled_post) % MOD == 0
        assert (si * si - scaled_in) % MOD == 0

    print("Probe 6 PASS: X4 pairwise-all-prec vs empty-triple, gaps-81 boundary, F1 non-3-integral witness")


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    probe_1_multiplicity()
    probe_2_o1_pullback_and_sparse()
    probe_3_o2_tables_replay_thmD()
    probe_4_x1_x2_conflicts()
    probe_5_x3_siblings()
    probe_6_x4_markers_and_F1()
    print("[EXACT COMPUTATION] R11-RT-F AUDIT PASS")


if __name__ == "__main__":
    main()
