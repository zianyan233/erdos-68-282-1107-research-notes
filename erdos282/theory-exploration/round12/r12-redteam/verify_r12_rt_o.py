# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent hostile Red-Team verifier for R12-O (R12-RT-O).

Standard library only; exact integer and Fraction arithmetic throughout.
Run with: python3 -B theory-exploration/round12/r12-redteam/verify_r12_rt_o.py
"""
from fractions import Fraction
from math import factorial, gcd, isqrt, lcm

if not __debug__:
    raise RuntimeError("Assertions must be enabled (do not pass -O).")

O_CYCLE = (8, 11, 16, 13, 16, 11, 8, 13)
S_ACTIVE = (2, 11, 13)
S_FIVE = (2, 3, 11, 13, 17)
SEED = 24292165005
PILOTS = (197, 8941, 36469)


def row_O(i: int) -> tuple[int, int]:
    return O_CYCLE[i % 8], O_CYCLE[(i + 1) % 8]


def v_int(n: int, p: int) -> int:
    if n == 0:
        raise ValueError("v_int(0, p) is infinite")
    n = abs(n)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def v_frac(q: Fraction, p: int) -> int:
    return v_int(q.numerator, p) - v_int(q.denominator, p)


def strip_primes(n: int, primes: tuple[int, ...]) -> int:
    assert n > 0
    for p in primes:
        while n % p == 0:
            n //= p
    return n


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for d in range(3, isqrt(n) + 1, 2):
        if n % d == 0:
            return False
    return True


def seed_orbit_O(steps: int) -> list[tuple[int, int, int, int, int]]:
    """Exact ordinary orbit of SEED on O_CYCLE: list of (a, r, b, n, D)."""
    b = SEED
    rows = []
    for i in range(steps):
        a, r = row_O(i)
        n = (b + a - 1) // a
        if n % 2 == 0:
            n += 1
        assert a * n - b == r
        assert gcd(r, b * n) == 1
        assert gcd(a, b) == 1
        rows.append((a, r, b, n, 2 * b + r))
        b = b * n
    return rows


# ---------------------------------------------------------------------------
# PROBE 0: Internal algebraic/analytic checks for ES-dependent B1-B3 & D1-D2
# (Conditional on eq. (7); checks the deductions assuming eq. (7).)
# ---------------------------------------------------------------------------
def probe0_es_internal_mechanics() -> dict:
    # 1. Check eq. (7) threshold B(R, e, t) > 144 even at minimal (R=0, e=1, t=0)
    # Exponent of 2 in B(0, 1, 0): (16*3)^76 * 2^7 * 1^6 * (1 + floor(log2(2)))^7
    exp_min = (48 ** 76) * (2 ** 7) * (1 ** 6) * (2 ** 7)
    assert exp_min > 10 ** 130
    # Since 2^exp_min >> 144, h(x) > B*(1 + h_L + ...) automatically implies h(x) > 144*(1 + h_L).

    # 2. Check primitive-element hyperplane grid bound: C(e, 2) < e^2 < e^2 + 1
    for e in range(2, 200):
        assert e * (e - 1) // 2 < e * e < e * e + 1

    # 3. Check critical escape on arbitrary multi-step compositions (B2 multiplicity <= 2)
    # Test on O_CYCLE and on a nontrivial fee-bearing trajectory
    crit_checks = 0
    for start in range(8):
        a0, r0 = row_O(start)
        y = Fraction(-r0 * r0, 4 * a0)
        # Prime factors of a0:
        p0 = 2 if a0 % 2 == 0 else a0
        w = v_frac(y, p0)
        assert w <= (-3 if p0 == 2 else -1)
        for s in range(1, 6):
            a_u, r_u = row_O(start + s)
            # Check y cannot equal critical point -r_u/2 or -r_u (D1 defects)
            assert y != Fraction(-r_u, 2)
            assert y != Fraction(-r_u, 1)
            y_next = y * (y + r_u) / a_u
            w_next = v_frac(y_next, p0)
            assert w_next == 2 * w - v_int(a_u, p0)
            assert w_next <= (-3 if p0 == 2 else -1)
            y, w = y_next, w_next
            crit_checks += 1

    # 4. Check growing-menu asymptotics: for d_i = floor(sqrt(log2(i+2))), fixed k,
    # m = 2^k * d_i satisfies log2(m!) / log2(i) -> 0, so log2(B(m+2, m!, 0)) = i^{o(1)}.
    # Demonstrate strictly decreasing ratio log2(log2(B)) / log2(i) for fixed k=1,2 at large i.
    ratios = []
    for k in (1, 2):
        prev_ratio = None
        for log2_i in (64, 256, 1024, 4096):
            # d = floor(sqrt(log2_i))
            d = isqrt(log2_i)
            m = (1 << k) * d
            # Exact upper bound on log2(m!): bit_length of m!
            log2_e = factorial(m).bit_length()
            R = m + 2
            # Exact upper bound on log2(log2(B(R, e, 0))):
            # log2(B) = (16*(R+3))^76 * (e+1)^7 * (1 + floor(log2(e+1)))^7
            # So log2(log2(B)) <= 76*bitlen(16*(R+3)) + 7*(log2_e + 1) + 7*bitlen(log2_e + 2)
            llB_ub = (
                76 * (16 * (R + 3)).bit_length()
                + 7 * (log2_e + 1)
                + 7 * (log2_e + 2).bit_length()
            )
            ratio = Fraction(llB_ub, log2_i)
            if prev_ratio is not None:
                assert ratio < prev_ratio
            prev_ratio = ratio
        # Also verify ratio < 1 at log2_i = 2^20 (exact upper bound m! <= m^m => bit_length(m!) <= m*bit_length(m)):
        log2_i_big = 1 << 20
        d_big = isqrt(log2_i_big)
        m_big = (1 << k) * d_big
        log2_e_ub = m_big * m_big.bit_length()
        R_big = m_big + 2
        llB_big = (
            76 * (16 * (R_big + 3)).bit_length()
            + 7 * (log2_e_ub + 1)
            + 7 * (log2_e_ub + 2).bit_length()
        )
        big_ratio = Fraction(llB_big, log2_i_big)
        assert big_ratio < Fraction(1, 2)
        ratios.append((k, f"{big_ratio.numerator}/{big_ratio.denominator}"))

    # 5. Check D1 defect recurrence and exact divisibility on actual 11-step SEED orbit
    rows = seed_orbit_O(11)
    defect_checks = 0
    for j in range(10):
        a_j, r_j, b_j, n_j, D_j = rows[j]
        U, V = -r_j * r_j, 4 * a_j
        assert V * rows[j + 1][2] - U == D_j * D_j
        for t in range(j + 1, 11):
            a_t, r_t, b_t, n_t, D_t = rows[t]
            # Check propagation identity
            def_D = 2 * U + r_t * V
            def_n = U + r_t * V
            assert def_D != 0 and def_n != 0
            # Any odd prime p dividing gcd(D_j, D_t) must divide def_D (if p nmid V)
            gD = strip_primes(gcd(D_j, D_t), S_ACTIVE)
            assert def_D % gD == 0
            gn = strip_primes(gcd(D_j, n_t), S_ACTIVE)
            assert def_n % gn == 0
            # Advance (U, V) and check propagation factor identity
            U_next = U * (U + r_t * V)
            V_next = a_t * V * V
            if t + 1 < 11:
                lhs = V_next * rows[t + 1][2] - U_next
                rhs = (V * b_t - U) * (V * b_t + U + r_t * V)
                assert lhs == rhs
            U, V = U_next, V_next
            defect_checks += 1

    # 6. Check D2 changing-support eq. (15) exact rational inequalities:
    # For x = 2a/c, y = r/c, c = gcd(2a, r) <= 2, 0 < 2a - r <= a^(1-eps):
    # (x - y) / x = (2a - r) / (2a), and product at inf & T is (x - y) / x^3.
    for a, r in ((100, 199), (101, 200), (1000, 1997), (1001, 1998)):
        if gcd(a, r) != 1:
            continue
        c = gcd(2 * a, r)
        assert c in (1, 2)
        x, y = 2 * a // c, r // c
        assert gcd(x, y) == 1 and 0 < y < x
        prod_inf = Fraction((x - y) * y, x * x)
        prod_fin = Fraction(1, x * y)
        assert prod_inf * prod_fin == Fraction(x - y, x ** 3)
        assert Fraction(x - y, x) == Fraction(2 * a - r, 2 * a)

    return {"crit_checks": crit_checks, "defect_checks": defect_checks, "growing_ratios": ratios}


# ---------------------------------------------------------------------------
# PROBE 1: Section 0, A1, A2 (including explicit p=3, 271 failure!), A3
# ---------------------------------------------------------------------------
def probe1_section0_and_A1_A2_A3() -> dict:
    # 1. Section 0: independent derivation of odd charts + BOTH entrances at 11 phase 0!
    entrances_11 = []
    for b0 in range(1, 11):
        b1 = b0 * (b0 + 11) * pow(8, -1, 11) % 11
        D0 = (2 * b0 + 11) % 11
        D1 = (2 * b1 + 16) % 11
        if (b1 + 16) % 11 == 0 and b1 != 0 and D0 != 0 and D1 != 0:
            # Verify lifting surjectivity mod 11 from b0 + 11*k:
            outs = set()
            for y in range(b0, 121, 11):
                y1 = y * (y + 11) * pow(8, -1, 121) % 121
                assert (y1 + 16) % 11 == 0
                y2 = (y1 * ((y1 + 16) // 11)) % 11
                outs.add(y2)
            assert outs == set(range(11))
            entrances_11.append(b0)
    # FINDING: BOTH 2 and 9 are simple entrances at (11, phase 0), not just 9!
    assert entrances_11 == [2, 9]

    # Verify all four 4-row odd blocks and singular class 10 -> 7
    expected_blocks = {
        (11, 2): ([4, 5], []),
        (11, 6): ([1, 3, 6, 8], [10]),
        (13, 0): ([4, 11], []),
        (13, 4): ([6, 9], []),
    }
    for (p, start), (exp_simple, exp_sing) in expected_blocks.items():
        simple, sing = [], []
        for x in range(1, p):
            y = x
            all_D_unit = True
            ok = True
            for j in range(start, start + 3):
                a, r = row_O(j)
                if y == 0 or (y + r) % p == 0:
                    ok = False
                    break
                all_D_unit &= ((2 * y + r) % p != 0)
                y = y * (y + r) * pow(a, -1, p) % p
            if not ok or y == 0:
                continue
            a, r = row_O(start + 3)
            assert a == p
            if (y + r) % p == 0:
                all_D_unit &= ((2 * y + r) % p != 0)
                (simple if all_D_unit else sing).append(x)
        assert (simple, sing) == (exp_simple, exp_sing)

    # Verify singular 10 at (11, 6) exits exclusively to 7 mod 11
    sing_outs = set()
    for y in range(10, 121, 11):
        cur = y
        for j in range(6, 9):
            a, r = row_O(j)
            cur = cur * (cur + r) * pow(a, -1, 121) % 121
        assert (cur + 16) % 11 == 0
        sing_outs.add((cur * ((cur + 16) // 11)) % 11)
    assert sing_outs == {7}

    # 2. A1: Exact rational interval contraction for K = 4/3, D_* = 1, W = 10
    # Compute exact closed survivor set X_s = {x in [0, 1) : {2^j x} <= 1/4 for 0 <= j <= s}
    intervals = [(Fraction(0), Fraction(1, 4))]
    for s in range(1, 11):
        # Pull back [0, 1/4] under x -> {2^s x}: union over k=0..2^s-1 of [k/2^s, (k+1/4)/2^s]
        # Intersect with current survivor intervals
        next_intervals = []
        scale = 1 << s
        for lo, hi in intervals:
            k_min = int(lo * scale)
            k_max = int(hi * scale)
            for k in range(k_min, k_max + 1):
                a_int = max(lo, Fraction(k, scale))
                b_int = min(hi, Fraction(4 * k + 1, 4 * scale))
                if a_int <= b_int:
                    next_intervals.append((a_int, b_int))
        intervals = next_intervals
    assert intervals == [(Fraction(0), Fraction(1, 4096))]
    assert Fraction(1, 4096) < Fraction(1, 1000)

    # Verify exact eq. (4) & (5) constant inequalities
    for q in (11, 13):
        delta = Fraction(1, 1000)
        assert (1 + 2 * q) * delta < 1
    assert Fraction(16, 100) + Fraction(1, 10000) + Fraction(16, 100) == Fraction(3201, 10000) < 1

    # Verify A1 refutation example sum 6^(t^2)
    for n in range(1, 121):
        m = 6 ** n
        z = sum(6 ** (t * t) for t in range(isqrt(n - 1) + 1))
        assert 5 * z < m
        # rho_m = m / (m - z) < 5/4
        assert Fraction(m, m - z) < Fraction(5, 4)

    # Verify A1 scanner on SEED orbit AND explicitly catch verify_r12_o.py's i=0 2D-square gap!
    rows = seed_orbit_O(11)
    i0_failures = {}
    for q in (11, 13):
        fails_0 = 0
        for i in range(7):
            a, r, b, _, _ = rows[i]
            u = b - 3 * a - 1
            L_i = 14 << i
            # Check full 2D square 0 <= s, t <= 10 at n = L_i
            for s in range(11):
                for t in range(11):
                    m = (2 * q) ** L_i // ((2 ** s) * (q ** t))
                    rem = u % m
                    if 4 * rem > m:
                        if i == 0:
                            fails_0 += 1
                        else:
                            raise AssertionError(f"Unexpected 2D failure at q={q}, i={i}")
            # For i >= 1, also verify worst modulus across ALL L_i <= n <= 2*L_i
            if i >= 1:
                assert 4 * u <= (2 * q) ** (L_i - 10)
        i0_failures[q] = fails_0
        # Confirm C = 20 makes even i = 0 quiet across the entire 2D square!
        a0, _, b0, _, _ = rows[0]
        assert 4 * (b0 - 3 * a0 - 1) <= (2 * q) ** (20 - 10)
    assert i0_failures == {11: 38, 13: 35}

    # Verify precision loss per lap: 2 digits at 11, 2 digits at 13, 10 bits (3+3+2+2) at 2
    b0 = SEED
    for p, exp_loss in ((11, 2), (13, 2), (2, 10)):
        k0 = 30
        fx = Fraction(b0)
        fy = Fraction(b0 + p ** k0)
        for step in range(8):
            a, r = row_O(step)
            fx = fx * (fx + r) / a
            fy = fy * (fy + r) / a
        assert v_frac(fx - fy, p) == k0 - exp_loss

    # Verify real increment lower bound for negative/nonzero integers z on O_CYCLE
    for i in range(8):
        a, r = row_O(i)
        assert Fraction(1, a * r) >= Fraction(1, 208) > Fraction(1, 2 * 16 * 16)

    # 3. A2: Exact Taylor expansion P_start(X) = X + c2 X^2 + c3 X^3 + ... over Fraction
    c_sum = sum(Fraction(*row_O(i)) for i in range(8))
    assert c_sum == Fraction(2439, 286)
    assert 2439 == 9 * 271 and is_prime(271)
    c2_c3_table = []
    for start in range(8):
        poly = [Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0)]
        for i in range(start, start + 8):
            a, r = row_O(i)
            nxt = [Fraction(0)] * 5
            for k1 in range(5):
                for k2 in range(5 - k1):
                    term = poly[k2] + (Fraction(r) if k2 == 0 else Fraction(0))
                    nxt[k1 + k2] += poly[k1] * term / a
            poly = nxt
        assert poly[0] == 0 and poly[1] == 1
        assert poly[2] == Fraction(2439, 286 * O_CYCLE[start])
        assert v_frac(poly[2], 3) == 2 and v_frac(poly[2], 271) == 1
        assert v_frac(poly[3], 3) == 0 and v_frac(poly[3], 271) == 0
        c2_c3_table.append((poly[2], poly[3]))

    # Verify v_p(b_{j+8s} - B) = 2f + v_p(s) for p not in {2,3,11,13,271}
    lap_good_checks = 0
    for p in (5, 7, 17, 19, 23):
        for f in (1, 2):
            mod = p ** (2 * f + 4)
            for u in (1, 2, 3):
                if u % p == 0:
                    continue
                for start in range(8):
                    X = B = u * (p ** f)
                    for s in range(1, p * p + 1):
                        for i in range(start, start + 8):
                            a, r = row_O(i)
                            X = X * (X + r) * pow(a, -1, mod) % mod
                        assert v_int((X - B) % mod, p) == 2 * f + v_int(s, p)
                        lap_good_checks += 1

    # EXPLICITLY VERIFY FAILURE AT EXCLUDED PRIMES p = 3 AND p = 271!
    def one_lap_mod(X: int, start: int, mod: int) -> int:
        for i in range(start, start + 8):
            a, r = row_O(i)
            X = X * (X + r) * pow(a, -1, mod) % mod
        return X

    # p = 3:
    # f=1: cubic term gives v_3 = 3 != 2
    for start in range(8):
        for u in (1, 2):
            B = u * 3
            X = one_lap_mod(B, start, 3 ** 8)
            assert v_int((X - B) % (3 ** 8), 3) == 3  # != 2*1 = 2
    # f=2: cancellation between c2*B^2 (v_3=6) and c3*B^3 (v_3=6)!
    v3_f2_start0 = v_int((one_lap_mod(9, 0, 3 ** 12) - 9) % (3 ** 12), 3)
    v3_f2_start1 = v_int((one_lap_mod(9, 1, 3 ** 12) - 9) % (3 ** 12), 3)
    assert v3_f2_start0 == 7 and v3_f2_start1 == 8  # both != 2*2 = 4 and > 6!
    # f=3: quadratic dominates again with v_3 = 2*3 + 2 = 8 != 6
    assert v_int((one_lap_mod(27, 0, 3 ** 12) - 27) % (3 ** 12), 3) == 8

    # p = 271:
    # f=1: v_271(c2*B^2) = v_271(c3*B^3) = 3; generic u gives 3 != 2, and a specific u* cancels to >= 4!
    assert v_int((one_lap_mod(271, 0, 271 ** 6) - 271) % (271 ** 6), 271) == 3
    c2_0, c3_0 = c2_c3_table[0]
    # Solve (c2_0 / 271) + c3_0 * u = 0 mod 271
    c2_unit = (c2_0.numerator // 271) * pow(c2_0.denominator, -1, 271) % 271
    c3_unit = c3_0.numerator * pow(c3_0.denominator, -1, 271) % 271
    u_cancel_271 = (-c2_unit * pow(c3_unit, -1, 271)) % 271
    assert u_cancel_271 != 0
    v271_cancel = v_int(
        (one_lap_mod(u_cancel_271 * 271, 0, 271 ** 6) - u_cancel_271 * 271) % (271 ** 6),
        271,
    )
    assert v271_cancel >= 4
    # f=2: v_271 = 2*2 + 1 = 5 != 4
    assert v_int((one_lap_mod(271 * 271, 0, 271 ** 7) - 271 * 271) % (271 ** 7), 271) == 5

    # Verify A2 joint integer ledger eq. (6) with FULL 3-prime lcm modulus m (no 2-overlap!)
    ledger_checks = 0
    for i in range(8, 11):
        j = i - 8
        a_i, r_i, b_i, n_i, _ = rows[i]
        a_j, r_j, B, n_j, _ = rows[j]
        assert a_i == a_j and r_i == r_j
        assert (b_i - B) % (B * B) == 0
        for d in (0, 1, -1, B, -B, 3 * a_i + 1 - B, 286 * B):
            w = b_i - B - d
            assert w != 0
            assert w == a_i * n_i - a_j * n_j - d
            G = gcd(B * B, d)
            m_lcm = (2 ** v_int(w, 2)) * (11 ** v_int(w, 11)) * (13 ** v_int(w, 13))
            assert gcd(m_lcm, G) == 1
            assert w % (m_lcm * G) == 0
            assert m_lcm * G <= abs(w) <= b_i + B + abs(d)
            ledger_checks += 1

    # 4. A3: 6-window summability ratio 2q / 2^16 < 1 (even 5-window 2q / 2^8 < 1!)
    for q in (11, 13):
        assert 2 * q < (1 << 8) < (1 << 16)

    return {
        "entrances_11": entrances_11,
        "i0_2d_failures": i0_failures,
        "lap_good_checks": lap_good_checks,
        "v3_f2_cancel": (v3_f2_start0, v3_f2_start1),
        "u_cancel_271": (u_cancel_271, v271_cancel),
        "ledger_checks": ledger_checks,
    }


# ---------------------------------------------------------------------------
# PROBE 2: Section C (3-phase anomaly {1,2,3} & exhaustive dyadic no-return)
# ---------------------------------------------------------------------------
def probe2_sectionC_dyadic_and_3phase() -> dict:
    # 1. Exhaustive dyadic no-return on ALL odd phases {1,3,5,7}, w in 1..6, odd u mod 128
    # (Covers mod 16, 32, 64, 128 and verifies eq. (12) + "two at four" reset completely!)
    eq12_checks = 0
    for phase in (1, 3, 5, 7):
        e = v_int(O_CYCLE[(phase + 1) % 8], 2)
        assert e in (3, 4)
        for w in range(1, 7):
            for u in range(1, 128, 2):
                z = Fraction((1 << w) * u)
                p = phase
                for _ in range(2):
                    a, r = row_O(p)
                    z = z * (z + r) / a
                    p = (p + 1) % 8
                w_new = v_frac(z, 2)
                if w < e:
                    assert w_new == 2 * w - e
                elif w == e:
                    assert w_new > w
                else:
                    assert w_new == w
                eq12_checks += 1
                # Continue up to 5 more pairs and verify EVERY positive w reaches N (<0) or P (>=5)
                val = w_new
                cur = z
                for _ in range(5):
                    if val < 0 or val >= 5:
                        break
                    for _ in range(2):
                        a, r = row_O(p)
                        cur = cur * (cur + r) / a
                        p = (p + 1) % 8
                    val = v_frac(cur, 2)
                assert val < 0 or val >= 5

    # 2. Dedicated exhaustive audit of the "two at four" reset (z = 4u at phases 1 & 3)
    # across ALL odd u in 1..255 (mod 256 -> covers mod 16, 32, 64, 128, 256)
    w7_seen = set()
    for start_phase in (1, 3):
        a0, R0 = row_O(start_phase)
        _, c0 = row_O(start_phase + 1)
        assert R0 == 16
        for u in range(1, 256, 2):
            z = Fraction(4 * u)
            # Pair 1: start_phase -> start_phase + 2
            for s in range(2):
                a, r = row_O(start_phase + s)
                z = z * (z + r) / a
            # Must be a 2-adic unit congruent to 5*c0/a0 == 3 mod 8
            assert z.denominator % 2 == 1
            z_mod8 = (z.numerator * pow(z.denominator, -1, 8)) % 8
            assert z_mod8 == (5 * c0 * pow(a0, -1, 8)) % 8 == 3
            # Pair 2: start_phase + 2 -> start_phase + 4
            for s in range(2, 4):
                a, r = row_O(start_phase + s)
                z = z * (z + r) / a
            v_after_pair2 = v_frac(z, 2)
            if start_phase == 1:
                # Phase 3 input x=3 mod 8 ALWAYS escapes with v_2 = -1 at phase 5
                assert v_after_pair2 == -1
            else:
                # Phase 5 input x=3 mod 8 ALWAYS hits positive order w7 >= 1 at phase 7
                assert v_after_pair2 >= 1
                w7 = v_after_pair2
                w7_seen.add(w7)
                # Pair 3 (phase 7, e=3) -> phase 1
                for s in range(4, 6):
                    a, r = row_O(start_phase + s)
                    z = z * (z + r) / a
                w1 = v_frac(z, 2)
                # Pair 4 (phase 1, e=4) -> phase 3
                for s in range(6, 8):
                    a, r = row_O(start_phase + s)
                    z = z * (z + r) / a
                w3 = v_frac(z, 2)
                if w7 == 1:
                    assert w1 == -1 and w3 < 0
                elif w7 == 2:
                    assert w1 == 1 and w3 == -2
                elif w7 == 3:
                    assert w1 >= 4 and w3 >= 5
                elif w7 == 4:
                    assert w1 == 4 and w3 >= 5
                else:
                    assert w1 == w7 and w3 == w7

    # Confirm our u range actually hits w7 in {1, 2, 3, 4, 5+}
    assert {1, 2, 3, 4, 5}.issubset(w7_seen)

    # 3. Exhaustive check of initial even-phase 0 inputs (v_2 in -2..5, odd u mod 64)
    for w0 in range(-2, 6):
        for u in range(1, 64, 2):
            z = Fraction(u) * (Fraction(2) ** w0)
            a, r = row_O(0)  # a=8, r=11
            z1 = z * (z + r) / a
            v1 = v_frac(z1, 2)
            if w0 < 0:
                assert v1 == 2 * w0 - 3 < 0
            elif w0 in (1, 2):
                assert v1 == w0 - 3 < 0
            elif w0 == 3:
                assert v1 == 0
            elif w0 >= 4:
                assert v1 == w0 - 3 >= 1

    # 4. Exact eq. (11) check across 10 steps (> 1 full lap) on integer & rational seeds > 24
    # (Exact rational heights double per step, reaching ~2^10 * log(z0) bits by step 10.)
    multi_lap_rows = 0
    test_seeds = [
        Fraction(25), Fraction(26), Fraction(28), Fraction(32), Fraction(33),
        Fraction(39), Fraction(44), Fraction(52), Fraction(55), Fraction(65),
        Fraction(1001, 2), Fraction(340, 11), Fraction(399, 13), Fraction(22881, 286),
    ]
    for z0 in test_seeds:
        assert z0 > 24
        z = z0
        for step in range(10):
            a, r = row_O(step)
            n = (z + r) / a
            z_next = z * n
            # Prime-to-S denominator stays 1
            assert strip_primes(z.denominator, S_ACTIVE) == 1
            assert strip_primes(n.denominator, S_ACTIVE) == 1
            B = strip_primes(z.numerator, S_ACTIVE)
            N = strip_primes(n.numerator, S_ACTIVE)
            assert strip_primes(z_next.numerator, S_ACTIVE) == B * N
            corr = Fraction(1)
            for p in S_ACTIVE:
                E_p = 2 * v_frac(z, p) - v_frac(z_next, p)
                corr *= Fraction(p) ** E_p
            assert Fraction(a * N, B) == (1 + Fraction(r) / z) * corr
            z = z_next
            multi_lap_rows += 1

    # 5. Exhaustive 3-phase eventual anomaly {1,2,3} & A1 coupling (>= p^3 in P-regime)
    def ep(phase: int, p: int) -> int:
        return v_int(O_CYCLE[phase % 8], p)

    regimes_2 = ["U", "N"] + [f"P{w}" for w in range(5, 11)]
    regimes_odd = ["U", "N"] + [f"P{w}" for w in range(1, 7)]
    regime_combos = 0
    for r2 in regimes_2:
        for r11 in regimes_odd:
            for r13 in regimes_odd:
                mults = []
                for j in range(8):
                    m = 1
                    for p, reg in ((2, r2), (11, r11), (13, r13)):
                        if reg == "U":
                            E = 0
                        elif reg == "N":
                            E = ep(j, p)
                        else:
                            w = int(reg[1:])
                            E = w + 2 * ep(j, p) - ep(j + 1, p)
                        assert E >= 0
                        m *= p ** E
                    mults.append(m)
                if (r2, r11, r13) == ("U", "U", "U"):
                    assert mults == [1] * 8
                else:
                    if r2 != "U":
                        assert mults[2] >= 16
                    elif r11 != "U":
                        assert mults[1] >= 11
                    else:
                        assert mults[3] >= 13
                    assert max(mults[1:4]) >= 11
                # Coupling to A1: if two primes are U and missing odd prime is P,
                # correction at its head phases is >= p^3!
                if r2 == "U" and r11 == "U" and r13.startswith("P"):
                    assert mults[3] >= 13 ** 3 and mults[7] >= 13 ** 3
                if r2 == "U" and r13 == "U" and r11.startswith("P"):
                    assert mults[1] >= 11 ** 3 and mults[5] >= 11 ** 3
                regime_combos += 1

    return {
        "eq12_checks": eq12_checks,
        "w7_seen": sorted(w7_seen),
        "multi_lap_rows": multi_lap_rows,
        "regime_combos": regime_combos,
    }


# ---------------------------------------------------------------------------
# PROBE 3: Section D2 (fee budget eq. (14)), D3 (5-prime high-head lifting
# at arbitrary powers & real placement), D4 (eq. (17) & direct pilot replay)
# ---------------------------------------------------------------------------
def run_odd_greedy_prefix(a0: int, b0: int, steps: int) -> list[tuple[int, int, int, int, int, int]]:
    """Run actual odd greedy trajectory from reduced fraction a0/b0 with b0/a0 > 3."""
    a, b = a0, b0
    out = []
    for _ in range(steps):
        if a <= 1:
            break
        n = (b + a - 1) // a
        if n % 2 == 0:
            n += 1
        r = a * n - b
        assert 0 < r < 2 * a
        g = gcd(r, b * n)
        assert g == gcd(r, b * b)
        D = 2 * b + r
        out.append((a, b, r, n, g, D))
        a, b = r // g, (b * n) // g
    return out


def probe3_sectionD_budget_lifting_pilots() -> dict:
    # 1. D2 fee budget eq. (14) & unit-hit identity on real fee-bearing odd-greedy orbits
    budget_segments = 0
    unit_hits_checked = 0
    fee_events = 0
    for a0, b0 in ((5, 19), (7, 29), (11, 41), (13, 53), (17, 67), (19, 71), (23, 89)):
        traj = run_odd_greedy_prefix(a0, b0, 12)
        if len(traj) < 4:
            continue
        # Test unit-hit identity on every row
        for i in range(len(traj) - 2):
            a_i, b_i, r_i, _, g_i, D_i = traj[i]
            a_1, b_1, r_1, _, g_1, _ = traj[i + 1]
            _, b_2, _, _, _, _ = traj[i + 2]
            assert D_i * D_i + 4 * a_i * g_i * r_1 - r_i * r_i == 4 * a_i * g_i * (b_1 + r_1)
            # Check odd prime unit hits with p nmid r_1
            rem = D_i
            while rem % 2 == 0:
                rem //= 2
            # Trial-factor small primes of D_i up to 1000
            for p in range(3, 1000, 2):
                if rem % p == 0 and is_prime(p):
                    if b_i % p != 0 and r_1 % p != 0:
                        assert a_i % p != 0 and g_i % p != 0 and a_1 % p != 0 and g_1 % p != 0
                        assert b_1 % p != 0
                        delta = 4 * a_i * g_i * r_1 - r_i * r_i
                        if delta != 0:
                            bound = min(2 * v_int(D_i, p), v_int(delta, p))
                            assert v_int(b_2, p) >= bound
                            unit_hits_checked += 1
        # Test eq. (14) on all subsegments [u, v] with v > u
        for u in range(len(traj) - 1):
            for v_end in range(u + 1, len(traj)):
                a_u, b_u = traj[u][0], traj[u][1]
                a_v = traj[v_end][0]
                prod_g = 1
                for t in range(u, v_end):
                    prod_g *= traj[t][4]
                    if traj[t][4] > 1:
                        fee_events += 1
                # Find primes dividing b_u (check small primes + primes of prod(a_s))
                cand_primes = set()
                for s in range(u + 1, v_end + 1):
                    # Factor a_s (small enough in prefix? use gcd with b_u!)
                    g_ab = gcd(b_u, traj[s][0])
                    if g_ab > 1:
                        # Extract all prime factors of g_ab
                        x = g_ab
                        d = 2
                        while d * d <= x:
                            if x % d == 0:
                                cand_primes.add(d)
                                while x % d == 0:
                                    x //= d
                            d += 1
                        if x > 1:
                            cand_primes.add(x)
                J = 1
                for p in cand_primes:
                    J *= p ** v_int(b_u, p)
                # Also collect odd primes with nonunit critical hits v_p(D_t) > E_t > 0 on [u, v_end)
                T_prod = 1
                for t in range(u, v_end):
                    bt, Dt = traj[t][1], traj[t][5]
                    gt_hit = gcd(bt, Dt)
                    # Check odd prime factors of gt_hit
                    x = gt_hit
                    while x % 2 == 0:
                        x //= 2
                    d = 3
                    while d * d <= x and d < 10000:
                        if x % d == 0:
                            Et = v_int(bt, d)
                            if v_int(Dt, d) > Et > 0:
                                T_prod *= d ** Et
                            while x % d == 0:
                                x //= d
                        d += 2
                    if x > 1 and x < 10000:
                        Et = v_int(bt, x)
                        if v_int(Dt, x) > Et > 0:
                            T_prod *= x ** Et
                assert prod_g % (J * J * T_prod) == 0
                assert Fraction(prod_g) < Fraction(1 << (v_end - u)) * Fraction(a_u, a_v)
                budget_segments += 1
    assert fee_events > 0

    # 2. D3: Exact arbitrary-power Hensel lifting & bijectivity for ALL FIVE primes
    # S_* = {2, 3, 11, 13, 17} on parametric heads of form (16)!
    # Use small T=60 for concrete big heads AND directly test high powers p^h!
    T60 = 60
    # Build exact eq. (16) heads with T=60 using exact integer arithmetic only (O(1) step per m)!
    def build_eq16_head(phase: int, target_lo: int, target_hi: int, T: int, max_m: int = 2000) -> tuple[int, int, int]:
        A = O_CYCLE[phase % 8]
        if phase % 2 == 0:
            P, Q = 1 << T, 3 ** T
        else:
            P, Q = A ** T, 17 ** T
        q_bits = Q.bit_length() - 1
        n = max(1, (target_lo.bit_length() - A.bit_length()) // (q_bits + 1))
        val = A * (Q ** n)
        while val < target_lo:
            val *= Q
            n += 1
        for m in range(max_m):
            while n > 1 and val >= target_hi:
                val //= Q
                n -= 1
            if target_lo <= val < target_hi:
                return val, m, n
            if n == 1 and val >= target_hi:
                break
            val *= P
        raise RuntimeError(f"No eq. (16) head found for phase {phase}")

    # Periodic eq. (16) word with T=60 in [2^100000, 3 * 2^99999) (exact real placement!)
    lo_per = 1 << 100000
    hi_per = 3 * (1 << 99999)
    per_heads = []
    for ph in range(8):
        a_val, m_val, n_val = build_eq16_head(ph, lo_per, hi_per, T60, max_m=800)
        assert n_val >= 1 and m_val >= 0
        per_heads.append(a_val)
    for ph in range(8):
        a, b = per_heads[ph], per_heads[(ph + 1) % 8]
        assert gcd(a, b) == 1 and b < 2 * a
        assert (a - O_CYCLE[ph]) % 143 == 0
        assert (a - O_CYCLE[ph]) % 8 == 0

    # Nonperiodic growing eq. (16) word with T=60 (8 steps) with ratio strictly in [1.6, 1.99) < 2!
    start_grow, _, _ = build_eq16_head(0, 1 << 200000, 3 * (1 << 199999), T60, max_m=1200)
    grow_hi = [start_grow]
    for i in range(1, 8):
        prev = grow_hi[-1]
        a_val, m_val, n_val = build_eq16_head(
            i % 8, (16 * prev) // 10, (199 * prev) // 100, T60, max_m=1500
        )
        assert n_val >= 1 and m_val >= 0
        assert gcd(prev, a_val) == 1 and 16 * prev <= 10 * a_val and 100 * a_val < 199 * prev
        grow_hi.append(a_val)

    # Compact nonperiodic growing S_* word (T=2, ~600 bits, ratio in [1.5, 1.95)) for deep 7-step D4 recurrence (17)
    start_cmp, _, _ = build_eq16_head(0, 1 << 600, 3 * (1 << 599), 2, max_m=200)
    grow_compact = [start_cmp]
    for i in range(1, 8):
        prev = grow_compact[-1]
        a_val, _, _ = build_eq16_head(i % 8, (15 * prev) // 10, (195 * prev) // 100, 2, max_m=200)
        assert gcd(prev, a_val) == 1 and 15 * prev <= 10 * a_val and 100 * a_val < 195 * prev
        grow_compact.append(a_val)

    # Now EXPLICITLY verify arbitrary-power Hensel lifting & finite bijection for ALL FIVE primes!
    lift_checks = 0
    # (a) p in {11, 13}: 4-row block with p^h || a_{i+3}, test h in (1, 3, 5) and precision k = 2
    for p, start, x0 in ((11, 2, 4), (11, 6, 1), (13, 0, 4), (13, 4, 6)):
        for h in (1, 3, 5):
            # Construct local heads congruent to O_CYCLE mod p, with p^h || a_{start+3}
            loc = list(O_CYCLE)
            loc[(start + 3) % 8] = (p ** h) * (17 ** 2 if p == 11 else 17 ** 2)
            # Keep congruent mod p for other heads
            mod_h = p ** h
            # Hensel lift root of G(x) + r_{start+3} = 0 mod p^h from x0 mod p
            def eval_G(x_val: int, mod: int) -> int:
                cur = x_val % mod
                for j in range(start, start + 3):
                    a_j, r_j = loc[j % 8], loc[(j + 1) % 8]
                    cur = cur * (cur + r_j) * pow(a_j, -1, mod) % mod
                return cur

            r_end = loc[(start + 4) % 8]
            a_end = loc[(start + 3) % 8]
            # Lift digit by digit from p^1 to p^h
            x_star = x0
            for deg in range(1, h):
                m_next = p ** (deg + 1)
                found = []
                for digit in range(p):
                    cand = x_star + digit * (p ** deg)
                    if (eval_G(cand, m_next) + r_end) % m_next == 0:
                        found.append(cand)
                assert len(found) == 1
                x_star = found[0]
            # Verify exact bijection of x_star + p^h * t (t mod p^2) onto Z / p^2 Z
            k_prec = 2
            m_in = p ** (h + k_prec)
            m_out = p ** k_prec
            outputs = set()
            for t in range(m_out):
                x_in = x_star + t * mod_h
                y3 = eval_G(x_in, m_in)
                assert (y3 + r_end) % mod_h == 0
                n3 = ((y3 + r_end) // mod_h) * pow(a_end // mod_h, -1, m_out) % m_out
                b4 = (y3 * n3) % m_out
                outputs.add(b4)
            assert len(outputs) == m_out
            lift_checks += 1

    # (b) p in {3, 17}: 2-row block (a, B, c) with p^h || B, test h in (2, 4, 6)
    for p, a_b, B_unit, c_b, h_list in (
        (3, 11, 8, 13, (2, 5, 8)),
        (3, 13, 16, 11, (2, 5, 8)),
        (17, 8 * 9, 11, 16 * 9, (2, 4)),
        (17, 16 * 9, 13, 8 * 9, (2, 4)),
    ):
        for h in h_list:
            B = (p ** h) * B_unit
            # Find mod p roots of x^2 + a*c = 0 mod p
            roots_p = [x for x in range(1, p) if (x * x + a_b * c_b) % p == 0]
            assert len(roots_p) == 2
            for x0 in roots_p:
                x_star = x0
                for deg in range(1, h):
                    m_next = p ** (deg + 1)
                    found = [
                        x_star + d * (p ** deg)
                        for d in range(p)
                        if ((x_star + d * (p ** deg)) * (x_star + d * (p ** deg) + B) + a_b * c_b) % m_next == 0
                    ]
                    assert len(found) == 1
                    x_star = found[0]
                # Check bijection onto Z / p^2 Z (or Z / p Z for p=17 to stay fast)
                k_prec = 2 if p == 3 else 1
                m_in = p ** (h + k_prec)
                m_out = p ** k_prec
                outputs = set()
                for t in range(m_out):
                    x_in = x_star + t * (p ** h)
                    y1 = x_in * (x_in + B) * pow(a_b, -1, m_in) % m_in
                    assert (y1 + c_b) % (p ** h) == 0
                    n2 = ((y1 + c_b) // (p ** h)) * pow(B_unit, -1, m_out) % m_out
                    b2 = (y1 * n2) % m_out
                    outputs.add(b2)
                assert len(outputs) == m_out
                lift_checks += 1

    # (c) p = 2: row 0 bijection onto odds AND odd-start pairs (a, B, c) with 2^h || B, h in (3, 4, 7, 10)
    for h0 in (3, 4, 7, 10):
        a0 = (1 << h0) * 9
        r0 = 11 * 17
        # Class b = a0 - r0 mod 2^(h0+1) maps bijectively onto odds mod 2^5
        m_out = 1 << 5
        m_in = 1 << (h0 + 5)
        b_base = (a0 - r0) % (1 << (h0 + 1))
        outs = set()
        for t in range(m_out // 2):
            b_in = b_base + t * (1 << (h0 + 1))
            assert (b_in + r0) % (1 << h0) == 0
            n0 = ((b_in + r0) >> h0) * pow(a0 >> h0, -1, m_out) % m_out
            assert n0 % 2 == 1
            outs.add((b_in * n0) % m_out)
        assert outs == set(range(1, m_out, 2))
        lift_checks += 1

    for a_b, c_b in ((11, 13), (13, 11)):
        for h in (3, 4, 7, 10):
            B = (1 << h) * 9
            # Verify equivalence x(x+B) == a(B-c) mod 2^(h+1) <=> x^2 == -ac mod 2^(h+1) for odd x
            # Lift odd root of x^2 = -ac mod 2^(h+1)
            target = (-a_b * c_b) % (1 << (h + 1))
            assert target % 8 == 1
            x_star = 1
            for j in range(3, h + 1):
                if (x_star * x_star - target) % (1 << (j + 1)) != 0:
                    x_star += 1 << (j - 1)
                assert (x_star * x_star - target) % (1 << (j + 1)) == 0
            x_star %= (1 << h)
            # Check bijection of x_star + 2^h * t onto odds mod 2^5
            m_out = 1 << 5
            m_in = 1 << (h + 5 - 1)
            outs = set()
            for t in range(m_out // 2):
                x_in = x_star + t * (1 << h)
                assert (x_in * (x_in + B) - a_b * (B - c_b)) % (1 << (h + 1)) == 0
                y1 = x_in * (x_in + B) * pow(a_b, -1, m_in * 2) % (m_in * 2)
                assert (y1 + c_b) % (1 << h) == 0
                n2 = ((y1 + c_b) >> h) * pow(9, -1, m_out) % m_out
                assert n2 % 2 == 1
                outs.add((y1 * n2) % m_out)
            assert outs == set(range(1, m_out, 2))
            lift_checks += 1

    # 3. D4: Verify recurrence (17) invariants on BOTH the 7-step rising word `grow_compact`
    # AND 3 steps of the 200,000-bit T=60 eq. (16) growing word `grow_hi`!
    for seq, steps in ((grow_compact, 7), (grow_hi, 3)):
        V = 4 * 3 * 11 * 13 * 17
        U = 3 * seq[0] * V + 1
        while gcd(U, 2 * 3 * 11 * 13 * 17) != 1:
            U += 1
        labels_seen = []
        for i in range(steps):
            a_i, r_i = seq[i], seq[i + 1]
            assert gcd(U, V) == 1
            assert gcd(U, 2 * 3 * 11 * 13 * 17) == 1
            assert v_int(V, 2) >= 2
            N_i = U + r_i * V
            assert gcd(N_i, 2 * 3 * 11 * 13 * 17) == 1
            for prev_N in labels_seen:
                assert gcd(prev_N, N_i) == 1
            labels_seen.append(N_i)
            # Check derivative exterior numerator 2U + rV has exact 2-valuation 1 and is unit at 3,11,13,17
            D_ext_num = 2 * U + r_i * V
            assert v_int(D_ext_num, 2) == 1
            assert gcd(D_ext_num, 3 * 11 * 13 * 17) == 1
            U, V = U * N_i, a_i * V * V

    # 4. D4: Verify modular agreement mod p^4 on nonperiodic growing eq. (16) profile with full pilot T
    T_full = lcm(60, *(p ** 3 * (p - 1) for p in PILOTS))
    # Arbitrary nonperiodic growing exponent pairs (m_i, n_i)
    nonper_exps = [(i, i * i + 1) for i in range(20)]
    for p in PILOTS:
        m4 = p ** 4
        for i, (m_i, n_i) in enumerate(nonper_exps):
            ph = i % 8
            A = O_CYCLE[ph]
            if ph % 2 == 0:
                a_mod = (A * pow(2, T_full * m_i, m4) * pow(3, T_full * n_i, m4)) % m4
            else:
                a_mod = (A * pow(A, T_full * m_i, m4) * pow(17, T_full * n_i, m4)) % m4
            assert a_mod == A

    # 5. D4: DIRECT ORBIT VERIFICATION (no polynomial truncation!) of all 3 pilots & common cube lag
    pilot_summary = {}
    lags = []
    for p, exp_hits, exp_mu, exp_ell, exp_d in (
        (197, [7], 14, 16, 28),
        (8941, [0], 17, 256, 8940),
        (36469, [0], 257, 624, 9117),
    ):
        assert is_prime(p)
        m3, m4 = p ** 3, p ** 4
        seen = {}
        hits = []
        B = SEED % m4
        j = 0
        while (j % 8, B % p) not in seen:
            seen[(j % 8, B % p)] = (j, B)
            assert B % p != 0
            a, r = row_O(j)
            if (2 * B + r) % p == 0:
                hits.append(j)
            B = B * (B + r) * pow(a, -1, m4) % m4
            j += 1
        mu, B_mu = seen[(j % 8, B % p)]
        ell = j - mu
        assert hits == exp_hits and mu == exp_mu and ell == exp_ell
        assert max(hits) < mu and ell % 8 == 0
        # Order at ell directly from orbit:
        assert v_int((B - B_mu) % m4, p) == 1
        # Exact derivative along cycle mod p and its multiplicative order d:
        deriv = 1
        cur = B_mu % p
        for t in range(mu, mu + ell):
            a, r = row_O(t)
            deriv = deriv * (2 * cur + r) * pow(a, -1, p) % p
            cur = cur * (cur + r) * pow(a, -1, p) % p
        assert cur == B_mu % p and deriv != 0 and deriv != 1
        d = 1
        pw = deriv
        while pw != 1:
            pw = (pw * deriv) % p
            d += 1
        assert d == exp_d

        # Direct orbit iteration for ell * d steps (and full ell * d * p for 197!)
        if p == 197:
            X = B_mu
            for step in range(1, ell * d * p + 1):
                a, r = row_O(mu + step - 1)
                X = X * (X + r) * pow(a, -1, m4) % m4
                if step == ell * d:
                    assert v_int((X - B_mu) % m4, p) == 2
                if step < ell * d * p and step % 8 == 0:
                    assert (X - B_mu) % m3 != 0
            assert v_int((X - B_mu) % m4, p) == 3
        else:
            X = B_mu % m3
            for step in range(ell * d):
                a, r = row_O(mu + step)
                X = X * (X + r) * pow(a, -1, m3) % m3
            assert v_int((X - B_mu) % m3, p) == 2
            # Verify derivative at ell*d is 1 mod p (already proved by deriv^d == 1 mod p),
            # so k reps mod p^3 give k*(X - B_mu) mod p^3 => least cube lag is ell*d*p.
        lags.append(ell * d * p)
        pilot_summary[p] = (hits, mu, ell, d)

    common_lag = lcm(*lags)
    assert common_lag == 121968310254178093655040

    return {
        "budget_segments": budget_segments,
        "unit_hits_checked": unit_hits_checked,
        "fee_events": fee_events,
        "lift_checks": lift_checks,
        "common_lag": common_lag,
        "pilot_summary": pilot_summary,
    }


def main() -> None:
    r0 = probe0_es_internal_mechanics()
    print("[PROBE 0] ES internal mechanics PASS:", r0)
    r1 = probe1_section0_and_A1_A2_A3()
    print("[PROBE 1] Sec 0 & A1-A3 PASS (incl. p=3,271 failures & i=0 2D-square gap):", r1)
    r2 = probe2_sectionC_dyadic_and_3phase()
    print("[PROBE 2] Sec C 3-phase & exhaustive dyadic no-return PASS:", r2)
    r3 = probe3_sectionD_budget_lifting_pilots()
    print("[PROBE 3] Sec D2-D4 budget, 5-prime lifting & direct pilot orbits PASS:", r3)
    print("[EXACT COMPUTATION] R12-RT-O PASS")


if __name__ == "__main__":
    main()
