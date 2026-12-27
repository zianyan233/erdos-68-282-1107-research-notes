# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent hostile Red-Team audit verifier (R11-RT-A) for R11-A.

Standard-library only; exact integer and Fraction arithmetic throughout.
Tests every probe from first principles on adversarial parameters,
including arbitrary series in C, non-1 d, asymmetric higher jets,
p=3 with e=1,2,3, q=7 steering, j=0 finite tables, and live Obstruction 5.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, prod

SIGNS = (-1, 1)


# ---------------------------------------------------------------------------
# Basic exact p-adic helpers
# ---------------------------------------------------------------------------

def vp(x, p):
    if x == 0:
        return None
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def inv_mod(a, mod):
    return pow(a, -1, mod)


def exact_plog(x, p, k):
    """Compute log(x) mod p**k for x in 1 + p*Z_p, odd p, exact integers.

    For n >= 1 and odd p, v_p(z^n / n) >= n - v_p(n).
    We verify a sufficient upper limit N so that n - v_p(n) >= k for all n >= N.
    Since v_p(n) <= floor(log_3(n)) < n/2 for n >= 3, N = max(k + 5, 2 * k)
    guarantees n - v_p(n) >= k for every n >= N.
    """
    assert p % 2 == 1 and p >= 3
    mod = p ** k
    z = (x - 1) % mod
    assert z % p == 0, f"x={x} not in 1 + {p}Z_{p}"
    if z == 0:
        return 0
    limit = max(2 * k, k + 6)
    acc = 0
    for n in range(1, limit):
        vn = vp(n, p)
        if n - vn >= k:
            # Verify no later term can have valuation < k:
            # Actually n - v_p(n) is not strictly monotone (e.g. n=9 vs n=8),
            # so only skip if strictly >= k; never break early before limit.
            continue
        pn = p ** vn
        num = pow(z, n, mod * pn)
        assert num % pn == 0
        term = (num // pn) * inv_mod(n // pn, mod) % mod
        if n % 2 == 1:
            acc = (acc + term) % mod
        else:
            acc = (acc - term) % mod
    return acc


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def odd_prime_powers(limit):
    res = []
    for p in range(3, limit + 1, 2):
        if is_prime(p):
            e = 1
            q = p
            while q <= limit:
                res.append((p, e, q))
                e += 1
                q *= p
    res.sort(key=lambda t: t[2])
    return res


# ---------------------------------------------------------------------------
# Truncated formal power series engine over Z / q^m Z (independent from R11-A)
# ---------------------------------------------------------------------------

class System:
    """Arbitrary system (1):
        b_s(x) = s + u*x + (s/2)*u^2*x^2 + sum_{i>=3} c_{s,i} u^i x^i
    with u = q*d, d in Z_p^x, c_{s,i} in Z_p.
    """
    def __init__(self, p, e, d_unit, c_plus, c_minus, name="custom"):
        assert p % 2 == 1 and e >= 1 and d_unit % p != 0
        self.p = p
        self.e = e
        self.q = p ** e
        self.d = d_unit
        self.c = {1: tuple(c_plus), -1: tuple(c_minus)}
        self.name = name

    def u_mod(self, mod):
        return (self.q * self.d) % mod

    def eval_branch_and_deriv(self, s, x, m):
        """Return (b_s(x) mod q^m, b_s'(x)/u mod q^m)."""
        mod = self.q ** m
        u = self.u_mod(mod)
        half = inv_mod(2, mod)
        ux = (u * x) % mod
        # b_s(x) = s + ux + (s/2)*(ux)^2 + sum_{i>=3} c_{s,i} (ux)^i
        # b_s'(x)/u = 1 + s*ux + sum_{i>=3} i * c_{s,i} * (ux)^(i-1)
        val = (s + ux + s * half * ux * ux) % mod
        der = (1 + s * ux) % mod
        ux_pow = (ux * ux) % mod  # (ux)^(i-1) for i=3
        coeffs = self.c[s]
        for idx, ci in enumerate(coeffs):
            i = idx + 3
            if i > m:
                break
            der = (der + i * ci * ux_pow) % mod
            ux_pow = (ux_pow * ux) % mod  # (ux)^i
            val = (val + ci * ux_pow) % mod
        return val, der

    def eval_word_and_norm_deriv(self, word, x, m):
        """Evaluate W(x) mod q^m and W'(x)/u^|W| mod q^m.
        Words compose outermost first: (s_1, ..., s_n) => b_{s_1}(...b_{s_n}(x)...).
        """
        mod = self.q ** m
        cur = x % mod
        slope = 1
        for s in reversed(word):
            cur, fac = self.eval_branch_and_deriv(s, cur, m)
            slope = (slope * fac) % mod
        return cur, slope

    def eval_series_and_deriv(self, coeffs, x, m):
        """Evaluate U(x) = sum_{i>=1} a_i x^i and U'(x) mod q^m for U in C.
        coeffs is a tuple (a_1, a_2, ..., a_D) with a_1 in 1+qZ_p, a_i in q^{i-1}Z_p.
        """
        mod = self.q ** m
        val = 0
        der = 0
        x_pow = 1
        for idx, a in enumerate(coeffs):
            i = idx + 1
            if i > m:
                break
            der = (der + i * a * x_pow) % mod
            x_pow = (x_pow * x) % mod
            val = (val + a * x_pow) % mod
        return val, der

    def apply_U_colon_W(self, U_coeffs, word, x, m):
        """Return ((U:W)(x) mod q^m, (U:W)'(x) mod q^m) for arbitrary U in C.
        Note (U:W)(x) = (U(W(x)) - U(W(0))) / u^|W|,
        (U:W)'(x) = U'(W(x)) * (W'(x) / u^|W|).
        """
        n = len(word)
        big_m = m + n
        big_mod = self.q ** big_m
        wx, _ = self.eval_word_and_norm_deriv(word, x, big_m)
        w0, _ = self.eval_word_and_norm_deriv(word, 0, big_m)
        uwx, _ = self.eval_series_and_deriv(U_coeffs, wx, big_m)
        uw0, _ = self.eval_series_and_deriv(U_coeffs, w0, big_m)
        diff = (uwx - uw0) % big_mod
        assert diff % (self.q ** n) == 0
        mod = self.q ** m
        val = ((diff // (self.q ** n)) * inv_mod(pow(self.d, n, mod), mod)) % mod

        wx_m, wder = self.eval_word_and_norm_deriv(word, x, m)
        _, uder = self.eval_series_and_deriv(U_coeffs, wx_m, m)
        der = (uder * wder) % mod
        return val, der

    def slope_U_colon_W(self, U_coeffs, word, x, m):
        """Return (U:W)'(x) mod q^m directly (no big_m = m+|W| overhead)."""
        mod = self.q ** m
        wx_m, wder = self.eval_word_and_norm_deriv(word, x, m)
        _, uder = self.eval_series_and_deriv(U_coeffs, wx_m, m)
        return (uder * wder) % mod

    def series_update_single(self, U_coeffs, s, m):
        """Return coefficient tuple (a_1, ..., a_m) of U : b_s mod q^m, verifying C-invariance."""
        # Expand U(s + u*h(x)) - U(s) divided by u mod q^m.
        # Compute polynomial in x up to degree m in Z / q^{m+1} Z, then divide by u.
        big_m = m + 1
        big_mod = self.q ** big_m
        u = self.u_mod(big_mod)
        half = inv_mod(2, big_mod)
        # Polynomial P(x) = b_s(x) - s = u*x + (s/2)*u^2*x^2 + ... up to deg m
        P = [0] * (m + 1)
        P[1] = u
        if m >= 2:
            P[2] = (s * half * u * u) % big_mod
        for idx, ci in enumerate(self.c[s]):
            i = idx + 3
            if i > m:
                break
            P[i] = (ci * pow(u, i, big_mod)) % big_mod

        def poly_mul(A, B):
            out = [0] * (m + 1)
            for i in range(m + 1):
                if A[i] == 0:
                    continue
                ai = A[i]
                for j in range(m + 1 - i):
                    if B[j] != 0:
                        out[i + j] = (out[i + j] + ai * B[j]) % big_mod
            return out

        # B_poly(x) = s + P(x)
        B_poly = list(P)
        B_poly[0] = s % big_mod

        total = [0] * (m + 1)
        B_pow = [0] * (m + 1)
        B_pow[0] = 1
        for idx, a in enumerate(U_coeffs):
            i = idx + 1
            if i > big_m:
                break
            B_pow = poly_mul(B_pow, B_poly)
            for deg in range(1, m + 1):
                total[deg] = (total[deg] + a * B_pow[deg]) % big_mod

        mod = self.q ** m
        inv_d = inv_mod(self.d % mod, mod)
        new_coeffs = []
        for deg in range(1, m + 1):
            assert total[deg] % self.q == 0
            c_deg = ((total[deg] // self.q) * inv_d) % mod
            if deg == 1:
                assert (c_deg - 1) % self.q == 0
            else:
                assert c_deg % (self.q ** (deg - 1)) == 0
            new_coeffs.append(c_deg)
        return tuple(new_coeffs)

    def make_arbitrary_C(self, m, seed=1):
        """Construct a nontrivial non-word map U in C up to degree m."""
        mod = self.q ** m
        coeffs = [(1 + self.q * ((3 * seed + 2) % self.q)) % mod]
        for i in range(2, m + 1):
            c_raw = (5 * seed + 7 * i + 1) % (self.q * self.p + 1)
            coeffs.append((c_raw * (self.q ** (i - 1))) % mod)
        return tuple(coeffs)

    def tune_word(self, a, r):
        """T^r S^{n-2r} with n = 3a + 2*q^{a-1}, T = (+1,-1), S = (+1,)."""
        n = 3 * a + 2 * (self.q ** (a - 1))
        return (1, -1) * r + (1,) * (n - 2 * r)


def make_asymmetric_system(p, e, variant=0):
    """Non-1 d, strongly asymmetric degree >= 3 coefficients."""
    if variant == 0:
        d = 2 if p != 2 else 3
        c_plus = (1, 2, 3, 5, 7, 11)
        c_minus = (p + 2, -1, 4, p - 1, 2, -3)
    else:
        d = p - 1 + p * (2 if e >= 2 else 1)
        c_plus = (p, 1 + p, -2, 3, 1, 2)
        c_minus = (-3, 0, p + 1, -5, 4, 1)
    return System(p, e, d, c_plus, c_minus, name=f"asym(p={p},e={e},v={variant})")


def make_rational_sqrt_system(p, e, A=-1):
    """Rational specialization b_s(t) = u*t + s*sqrt(1 + u^2*t^2), d = (2A)^(-1)."""
    assert e % 2 == 0
    q = p ** e
    # Compute Taylor coefficients of sqrt(1 + z^2) = sum_{k>=0} binom(1/2, k) z^{2k}
    # Exact binomial coefficients as Fraction, then reduce mod huge power of q.
    # For our tests we keep m <= 8, so degree <= 8 is enough.
    big_mod = q ** 10
    d_unit = inv_mod((2 * A) % big_mod, big_mod)
    c_plus = []
    c_minus = []
    for i in range(3, 11):
        if i % 2 == 1:
            c_plus.append(0)
            c_minus.append(0)
        else:
            k = i // 2
            num = 1
            den = 1
            for j in range(k):
                num *= (1 - 2 * j)
                den *= (2 * (j + 1))
            frac = Fraction(num, den)
            assert frac.denominator % p != 0
            val = (frac.numerator * inv_mod(frac.denominator % big_mod, big_mod)) % big_mod
            c_plus.append(val)
            c_minus.append((-val) % big_mod)
    return System(p, e, d_unit, c_plus, c_minus, name=f"sqrt(p={p},e={e},A={A})")


# ---------------------------------------------------------------------------
# PROBE 1: Eq. (6) derivative valuation & p-adic log + Rational specialization
# ---------------------------------------------------------------------------

def probe_1_eq6_and_log():
    print("[Probe 1] Testing p-adic log, C-invariance, rational spec, and Eq. (6)...")
    checked_eq6 = 0
    for p in (3, 5, 7):
        for e in (1, 2, 3):
            q = p ** e
            # 1a. Test log homomorphism and isometry on 1 + p*Z_p (including p=3!)
            k = max(3 * e, 5)
            mod_p = p ** k
            samples = [1 + p * a for a in (1, 2, p, p + 1, p * p - 1, 2 * q + p)]
            for x in samples:
                lx = exact_plog(x, p, k)
                assert vp(lx, p) == vp((x - 1) % mod_p, p)
                for y in samples[:3]:
                    ly = exact_plog(y, p, k)
                    assert exact_plog((x * y) % mod_p, p, k) == (lx + ly) % mod_p
                    if (x - y) % mod_p != 0:
                        assert vp((lx - ly) % mod_p, p) == vp((x - y) % mod_p, p)

            # 1b. Test Eq. (6) with DIFFERENT arbitrary U1 != U2 in C,
            #     non-1 d, asymmetric deg>=3, e=1,2,3, and ALL v_p(x-y) including non-multiples of e!
            for variant in (0, 1):
                sys = make_asymmetric_system(p, e, variant)
                # Also verify C-invariance and exact new slope U'(s)
                U_test = sys.make_arbitrary_C(4, seed=2)
                for s in SIGNS:
                    U_next = sys.series_update_single(U_test, s, 4)
                    _, exact_slope = sys.eval_series_and_deriv(U_test, s, 4)
                    assert U_next[0] == exact_slope

                # Check Eq. (2) on arbitrary U in C
                U_arb = sys.make_arbitrary_C(4, seed=3)
                for j in (1, 2, 3):
                    P_word = (1, -1, 1)[:j]
                    _, slope0 = sys.apply_U_colon_W(U_arb, P_word, 0, j)
                    _, p0_der = sys.eval_word_and_norm_deriv(P_word, 0, j)
                    inv_p0 = inv_mod(p0_der, q ** j)
                    for x in (-1, 0, 1, 2, p):
                        ux, udx = sys.apply_U_colon_W(U_arb, P_word, x, j)
                        px, pdx = sys.apply_U_colon_W((1,), P_word, x, j)
                        yp_x = (px * inv_p0) % (q ** j)
                        yp_dx = (pdx * inv_p0) % (q ** j)
                        assert ux == (slope0 * yp_x) % (q ** j)
                        assert udx == (slope0 * yp_dx) % (q ** j)

                # Test Eq. (6) across a in {0,1,2,3}, arbitrary U1 != U2 in C
                U1 = sys.make_arbitrary_C(8, seed=1)
                U2 = sys.make_arbitrary_C(8, seed=4)
                for a in range(4):
                    suffixes = [()] if a == 0 else [(1,) * a, (-1,) * a, ((1, -1) * 2)[:a]]
                    for suf in suffixes:
                        w1 = (1,) + suf
                        w2 = (-1,) + suf
                        m = a + 5
                        mod = q ** m
                        _, r_x0_1 = sys.apply_U_colon_W(U1, w1, 1, m)
                        _, r_x0_2 = sys.apply_U_colon_W(U2, w2, 1, m)
                        r0 = (r_x0_1 * inv_mod(r_x0_2, mod)) % mod
                        log_r0 = exact_plog(r0, p, e * m)
                        for v_xy in range(0, 2 * e + 2):
                            y = 1 + (p ** v_xy) * (1 if (p != 3 or v_xy % 2 == 0) else 2)
                            _, r_y_1 = sys.apply_U_colon_W(U1, w1, y, m)
                            _, r_y_2 = sys.apply_U_colon_W(U2, w2, y, m)
                            ry = (r_y_1 * inv_mod(r_y_2, mod)) % mod
                            log_ry = exact_plog(ry, p, e * m)
                            diff = (log_ry - log_r0) % mod
                            assert vp(diff, p) == e * (a + 1) + v_xy
                            checked_eq6 += 1

    # 1c. Rational specialization check for even e=2 (q = 9, 25, 49)
    for p, A in ((3, -1), (5, -1), (7, -2)):
        # Check -A is a square mod p (for p=3: 1; p=5: 1; p=7: 2=3^2)
        assert any((r * r + A) % p == 0 for r in range(p))
        e = 2
        q = p ** e
        rsys = make_rational_sqrt_system(p, e, A=A)
        m = 5
        mod = q ** m
        # Verify a*(w - 1/w) = t mod q^{m-1} where a = A/q, i.e., A*(w^2 - 1) = q*t*w mod q^m
        for s in SIGNS:
            for t in (-2, -1, 0, 1, 2, p, q + 1):
                w, _ = rsys.eval_branch_and_deriv(s, t, m)
                assert (w - s) % q == 0
                assert (A * (w * w - 1) - q * t * w) % mod == 0
        # Verify odd symmetry b_-(t) = -b_+(-t)
        for t in (1, 2, p + 1):
            bp, _ = rsys.eval_branch_and_deriv(1, t, m)
            bm, _ = rsys.eval_branch_and_deriv(-1, -t, m)
            assert (bp + bm) % mod == 0

    print(f"  PASS: {checked_eq6} adversarial Eq. (6) checks (p=3,5,7; e=1,2,3; U1!=U2 in C; non-1 d; asym deg>=3) + rational spec.")


# ---------------------------------------------------------------------------
# PROBE 2: Eq. (10) stabilizer, orbit size, and Eq. (12) multiplicity/collision
# ---------------------------------------------------------------------------

def probe_2_eq10_and_eq12():
    print("[Probe 2] Testing Eq. (10) stabilizers/orbits and Eq. (12) collisions...")
    test_pe = [(3, 1), (3, 2), (3, 3), (3, 4), (5, 1), (5, 2), (5, 3), (7, 1), (7, 2), (11, 1)]
    for p, e in test_pe:
        q = p ** e
        for l in range(1, 6):
            mod = q ** l
            group_size = q ** (l - 1)
            # Test zero frequency separately: h = 0 is fixed by ALL of G_l (why shell excludes q|h!)
            assert group_size == p ** (e * (l - 1))
            # Test every valuation t in 0..e-1 (the nonprimitive shell q \nmid h)
            for t in range(e):
                expected_stab = p ** min(t, e * (l - 1))
                assert expected_stab <= q // p
                expected_orbit = group_size // expected_stab
                assert expected_orbit * (q * q // p) >= mod
                # Edge case l=1 check
                if l == 1:
                    assert expected_stab == 1 and expected_orbit == 1
                # Direct algebraic verification of exact stabilizer size in G_l:
                # 1 + q*z fixes h mod q^l iff q^l | q*z*h iff q^{l-1} | z*h
                # Since v_p(h) = t, exact number of z in Z/q^{l-1}Z is gcd(h, q^{l-1}) = p^{min(t, e(l-1))}
                for unit in (1, 2, p + 1, q - 1):
                    if unit % p == 0:
                        continue
                    h = (p ** t * unit) % mod
                    assert h % q != 0
                    exact_stab = gcd(h, group_size)
                    assert exact_stab == expected_stab
                    # Brute-force enumerate G_l when group_size <= 1000
                    if group_size <= 1000:
                        orbit_mult = Counter(((1 + q * z) * h) % mod for z in range(group_size))
                        assert len(orbit_mult) == expected_orbit
                        assert set(orbit_mult.values()) == {expected_stab}
                        # Multiplicity cost in Eq. (12) is max(orbit_mult.values()) <= q/p
                        assert max(orbit_mult.values()) <= q // p

    # Direct verification of Eq. (12) collision bound E_V[sum rho^2] <= (m+1)*2^{-m}
    # for ARBITRARY incoming U in C (not just a word prefix!)
    for p, e in ((3, 1), (3, 2), (3, 3), (5, 1), (7, 1)):
        q = p ** e
        sys = make_asymmetric_system(p, e, variant=0)
        U_arb = sys.make_arbitrary_C(5, seed=7)
        m = 4
        all_words = list(product(SIGNS, repeat=m))
        total_sq = 0
        for V in all_words:
            # Slopes of (U : W : V)'(0) mod q^m over all W
            slopes = []
            for W in all_words:
                _, sl = sys.apply_U_colon_W(U_arb, W + V, 0, m)
                slopes.append(sl)
            cnt = Counter(slopes)
            total_sq += sum(c * c for c in cnt.values())
        # E_V[sum_lambda rho(lambda)^2] = total_sq / (2^m * (2^m)^2) = total_sq / 2^{3m}
        expected_collision = Fraction(total_sq, 2 ** (3 * m))
        assert expected_collision <= Fraction(m + 1, 2 ** m)

    print("  PASS: Eq. (10) exact stabilizers/orbits (incl. l=1, t=0..e-1, brute force) and Eq. (12) collisions on arbitrary U in C.")


# ---------------------------------------------------------------------------
# PROBE 3: Lemma 2 finite-table subgroup order & full entropy ledger
# ---------------------------------------------------------------------------

def probe_3_lemma2_table_and_ledger():
    print("[Probe 3] Testing Lemma 2 finite-table subgroup (incl. j=0, e>1) & Eq. (8)/(164) ledger...")
    # 3a. Finite-table subgroup order for e=1,2,3 and j=0,1,2
    R, w = 2, 5
    table_checks = 0
    for p, e in ((3, 1), (3, 2), (3, 3), (5, 2), (7, 1)):
        q = p ** e
        sys = make_asymmetric_system(p, e, variant=1)
        for j in (0, 1, 2):
            t_len = j + w
            mod_t = q ** t_len
            mod_w = q ** w
            Pj_1 = (1, -1)[:j]
            Pj_2 = (-1, 1)[:j]
            ref_B = ((1,) * w, (1,) * w)

            def lane_log_Yprime(past_word, fut_word):
                x, _ = sys.eval_word_and_norm_deriv(fut_word, 0, t_len)
                _, der_x = sys.eval_word_and_norm_deriv(past_word, x, t_len)
                _, der_0 = sys.eval_word_and_norm_deriv(past_word, 0, t_len)
                ratio = (der_x * inv_mod(der_0, mod_t)) % mod_t
                return exact_plog(ratio, p, e * t_len)

            def K_entry(B_pair, v_pair):
                # Check independence from future letters beyond w
                P1 = B_pair[0] + Pj_1
                P2 = B_pair[1] + Pj_2
                R1 = ref_B[0] + Pj_1
                R2 = ref_B[1] + Pj_2
                val_v = ((lane_log_Yprime(P1, v_pair[0]) - lane_log_Yprime(P2, v_pair[1]))
                         - (lane_log_Yprime(R1, v_pair[0]) - lane_log_Yprime(R2, v_pair[1]))) % mod_t
                assert val_v % (q ** j) == 0
                if j > 0:
                    # Also check with altered suffix beyond w
                    v1_alt = v_pair[0] + (-1,) * j
                    v2_alt = v_pair[1] + (1,) * j
                    val_alt = ((lane_log_Yprime(P1, v1_alt) - lane_log_Yprime(P2, v2_alt))
                               - (lane_log_Yprime(R1, v1_alt) - lane_log_Yprime(R2, v2_alt))) % mod_t
                    assert val_alt == val_v
                return (val_v // (q ** j)) % mod_w

            # Test all pairs (r, s) with 0 <= r < R, 0 <= s < R, and OTHER lane also varying at >= r and >= R
            b0 = ((1,) * w, (-1,) * w)
            for r in range(R):
                # b1 differs from b0 in lane 1 at index w-1-r (inner length j+r),
                # and in lane 2 at index w-1-(r+1) (strictly longer inner length j+r+1, still nonzero!)
                b1_lane1 = (1,) * (w - 1 - r) + (-1,) + (1,) * r
                b1_lane2 = (-1,) * (w - 2 - r) + (1,) + (-1,) * (r + 1)
                b1 = (b1_lane1, b1_lane2)
                for s in range(R):
                    v0 = ((1,) * w, (1,) * w)
                    # v1 differs in lane 1 at position s < R, and in lane 2 at position R (agrees through R!)
                    v1_lane1 = (1,) * s + (-1,) + (1,) * (w - 1 - s)
                    v1_lane2 = (1,) * R + (-1,) + (1,) * (w - 1 - R)
                    v1 = (v1_lane1, v1_lane2)
                    rect = (K_entry(b0, v0) - K_entry(b1, v0) - K_entry(b0, v1) + K_entry(b1, v1)) % mod_w
                    assert vp(rect, p) == e * (r + 1 + s)
                    assert rect % q == 0  # lies in qZ / q^w Z
                    exact_order = mod_w // gcd(rect, mod_w)
                    assert exact_order == q ** (w - r - 1 - s) >= q ** (w - 2 * R + 1)
                    table_checks += 1

    # 3b. Independent exact-arithmetic check of EVERY inequality in Eq. (8) & (164)
    # Build a stationary ergodic periodic orbit (different generator from verify_r11_a.py)
    # plus test the high-digit variable Z = (T_t - c_j - F_t(P_t^0, V_t))/q^j mod q^w directly!
    for p, e in ((3, 2), (7, 1)):
        q = p ** e
        sys = make_asymmetric_system(p, e, variant=0)
        period = 127
        depth = 4
        w_blk = 2
        # Deterministic pseudo-random sign sequence of period 127
        seq = [1 if ((i * i * 3 + 5 * i + 1) % 7) < 4 else -1 for i in range(period)]
        shift = 37  # lane 2 is a time translate so total angle increment sums to 0 mod q^depth!

        def pair_block(start, length):
            return (
                tuple(seq[(start + k) % period] for k in range(length)),
                tuple(seq[(start + shift + k) % period] for k in range(length)),
            )

        def F_corr(P_pair, V_pair, m):
            if m == 0:
                return 0
            mod = q ** m
            def one(pw, vw):
                x, _ = sys.eval_word_and_norm_deriv(vw, 0, m)
                _, dx = sys.eval_word_and_norm_deriv(pw, x, m)
                _, d0 = sys.eval_word_and_norm_deriv(pw, 0, m)
                return exact_plog((dx * inv_mod(d0, mod)) % mod, p, e * m)
            return (one(P_pair[0], V_pair[0]) - one(P_pair[1], V_pair[1])) % mod

        c_full = [0]
        for i in range(period):
            inc = F_corr(pair_block(i - depth, depth), pair_block(i, 1), depth)
            c_full.append((c_full[-1] + inc) % (q ** depth))
        assert c_full[-1] == 0
        c_full = c_full[:period]

        P = {j: [pair_block(i - j, j) for i in range(period)] for j in range(depth + 1)}
        V = {j: [pair_block(i, j) for i in range(period)] for j in range(depth + 1)}
        c = {j: [x % (q ** j) for x in c_full] for j in range(depth + 1)}
        X = {j: list(zip(P[j], c[j])) for j in range(depth + 1)}
        T = {j: [(c[j][i] + F_corr(P[j][i], V[j][i], j)) % (q ** j) for i in range(period)]
             for j in range(depth + 1)}

        # Verify T_j = T_depth mod q^j and transport identity
        for j in range(1, depth + 1):
            mod = q ** j
            for i in range(period):
                assert T[j][i] == T[depth][i] % mod
                _, d1 = sys.eval_word_and_norm_deriv(V[j][i][0], 0, j)
                _, d2 = sys.eval_word_and_norm_deriv(V[j][i][1], 0, j)
                log_v = exact_plog((d1 * inv_mod(d2, mod)) % mod, p, e * j)
                assert (T[j][i] + log_v - c_full[(i + j) % period]) % mod == 0

        # Exact 2^(period * H) arithmetic via Fractions
        def powH(*cols):
            if not cols:
                return Fraction(1)
            cnt = Counter(zip(*cols))
            return Fraction(period ** period, prod(v ** v for v in cnt.values()))

        def powH_cond(a, *cond):
            return powH(a, *cond) / powH(*cond)

        def powI(a, b, *cond):
            return powH_cond(a, *cond) / powH_cond(a, b, *cond)

        A = {j: powH_cond(c[j], P[j]) for j in range(depth + 1)}
        assert A[depth] == powH_cond(T[depth], V[depth])

        prod_D = prod_Itr = prod_J = prod_E = Fraction(1)
        prod_lhs = prod_mid = Fraction(1)
        for j in range(0, depth, w_blk):
            t = j + w_blk
            Dj = powI(c[j], P[t], P[j])
            Itr = powI(T[t], P[t], X[j], V[depth])
            Jj = powI(X[t], V[depth], X[j])
            Ej = powI(c[t], V[depth], X[j], P[t])
            assert Dj >= 1 and Itr >= 1 and Jj >= 1 and Ej >= 1 and Ej <= Jj

            # Check Eq. (8) term-by-term identity
            mid = powH_cond(T[t], X[j], V[depth])
            assert mid == Itr * A[t] * Dj / (A[j] * Ej)
            lhs = powH_cond(T[t], T[j], V[depth])
            assert lhs >= mid
            prod_lhs *= lhs
            prod_mid *= mid
            prod_D *= Dj
            prod_Itr *= Itr
            prod_J *= Jj
            prod_E *= Ej

            # Explicitly construct B, z, v, K(B,v), Z and verify Eq. (164) & H(z|B,X_j)
            B_col = [pair_block(i - t, w_blk) for i in range(period)]
            z_col = [(c[t][i] - c[j][i]) // (q ** j) % (q ** w_blk) for i in range(period)]
            v_col = V[w_blk]
            Z_col = []
            for i in range(period):
                P0_pair = (((1,) * w_blk) + P[j][i][0], ((1,) * w_blk) + P[j][i][1])
                raw = (T[t][i] - c[j][i] - F_corr(P0_pair, V[t][i], t)) % (q ** t)
                assert raw % (q ** j) == 0
                Z_i = (raw // (q ** j)) % (q ** w_blk)
                # Also verify Z_i == z_i + K(B_i, v_i) mod q^w
                K_raw = (F_corr(P[t][i], v_col[i], t) - F_corr(P0_pair, v_col[i], t)) % (q ** t)
                assert K_raw % (q ** j) == 0
                assert Z_i == (z_col[i] + K_raw // (q ** j)) % (q ** w_blk)
                Z_col.append(Z_i)

            # Verify Eq. (164): I(B; Z | X_j, v) <= I(B; V_m | X_j, v) + I(B; Z | X_j, V_m) <= J_j + I_j^tr
            lhs_164 = powI(B_col, Z_col, X[j], v_col)
            mid_164 = powI(B_col, V[depth], X[j], v_col) * powI(B_col, Z_col, X[j], V[depth])
            assert powI(B_col, Z_col, X[j], V[depth]) == Itr
            assert powI(B_col, V[depth], X[j], v_col) <= Jj
            assert lhs_164 <= mid_164 <= Jj * Itr

            # Verify H(z | B, X_j) = A'_t - A'_j + D_j
            assert powH_cond(z_col, B_col, X[j]) == A[t] * Dj / A[j]

        assert prod_lhs == A[depth]
        assert prod_J == powI(X[depth], V[depth])
        assert prod_D * prod_Itr <= prod_E <= prod_J
        assert prod_D * prod_Itr * prod_J <= prod_J * prod_J

    print(f"  PASS: {table_checks} finite-table subgroup checks (incl. j=0, e=1,2,3) and full Eq. (8)/(164) rational ledgers.")


# ---------------------------------------------------------------------------
# PROBE 4: Theorem 4 dyadic cut, all-even CS induction, q=7, odd prime powers
# ---------------------------------------------------------------------------

def probe_4_theorem4_thresholds():
    print("[Probe 4] Testing Theorem 4 dyadic cut, CS induction, q=7, odd prime powers <= 10000...")
    pps = odd_prime_powers(10000)
    assert len(pps) > 1200

    # Verify 4*log2(q) < q <=> q^4 < 2^q for all integers q > 16, equality at q=16
    assert 16 ** 4 == 2 ** 16
    for n in range(17, 200):
        assert n ** 4 < 2 ** n
    # And (1 + 1/n)^4 < 2 for n >= 16:
    assert Fraction(17, 16) ** 4 < 2

    explicit_list = {3, 5, 7, 9, 11, 13, 17, 19, 23, 25, 27, 49, 81, 125, 243, 257}
    seen_explicit = set()
    L_eq_D_samples = []

    for p, e, q in pps:
        if q in explicit_list:
            seen_explicit.add(q)
        # Q = log2(q), exact integer ceil(Q) = q.bit_length() (since odd q >= 3 is never a power of 2!)
        ceil_Q = q.bit_length()
        floor_Q = ceil_Q - 1
        assert (1 << floor_Q) < q < (1 << ceil_Q)
        D = 2 * ceil_Q
        # L = least power of 2 with L > 2*Q <=> 2^L > q^2
        L = 1
        while (1 << L) <= q * q:
            L *= 2
        assert (1 << (L // 2)) < q * q < (1 << L)
        assert L <= 4 * ceil_Q  # actually L <= 4*Q < 4*ceil_Q
        assert (1 << L) < q ** 4 or L == 4  # wait: L/2 < 2Q => L < 4Q => 2^L < q^4!
        assert (1 << L) < q ** 4

        # Check exact cutoffs
        assert (L <= q - 1) == (q >= 9)
        assert (D <= q - 1) == (q >= 7)
        if L == D and q <= 100:
            L_eq_D_samples.append((q, L, D))

        # Run full exact all-even induction on r = 1..max(L, D)+4
        # Represent 2^(2 * p_k) as an exact Fraction for even k,
        # and upper bound for 2^(4 * p_r) for odd r = 2t+1 via CS.
        # Recall: 2^(2 * p_{2r}) = max(1, q^2 / 4^r).
        val_2p = {2: Fraction(q * q, 4)}
        for r in range(2, max(L, D) + 5):
            k = 2 * r
            target = max(Fraction(1), Fraction(q * q, 4 ** r))
            if r % 2 == 0:
                # Doubling: 2^(2 * (2*p_{k/2} - Q)_+) = max(1, (2^(2*p_r))^2 / q^2)
                rhs = max(Fraction(1), val_2p[r] * val_2p[r] / (q * q))
                assert rhs == target
            else:
                # Odd r = 2t + 1 >= 3: t = (r-1)//2 >= 1, both 2t < 2r and 2t+2 < 2r already known!
                t = (r - 1) // 2
                assert 2 * t < k and 2 * t + 2 < k
                # CS: 2*p_r <= p_{2t} + p_{2t+2} => 2^(2*(2*p_r - Q)) <= (2^(2*p_{2t}) * 2^(2*p_{2t+2})) / q^2
                cs_bound = val_2p[2 * t] * val_2p[2 * t + 2] / (q * q)
                rhs = max(Fraction(1), cs_bound)
                assert rhs <= target
                # Verify both cases of §5: Q >= t+1 vs Q < t+1
                if q >= (1 << (t + 1)):
                    assert rhs == target
                else:
                    assert cs_bound < 1 and rhs == 1
            val_2p[k] = target

        assert val_2p[D] == 1 and val_2p[L] == 1
        assert val_2p[D - 2] > 1

        # Verify q=7 specifically: D = 6 = q-1, p_6 = 0
        if q == 7:
            assert L == 8 and D == 6 == q - 1 and val_2p[6] == 1 and val_2p[4] == Fraction(49, 16)

        # Verify p_1 lower bound 3*p_2 <= 2*p_1 + p_4 => p_1 = Q - 1/2 iff q >= 5
        # 2^(4*p_1) >= (2^(2*p_2))^3 / 2^(2*p_4), compare against 2^(4*(Q-1/2)) = q^4 / 4
        p1_lb_pow4 = (val_2p[2] ** 3) / val_2p[4]
        if q >= 5:
            assert p1_lb_pow4 == Fraction(q ** 4, 4)
        else:
            assert q == 3 and p1_lb_pow4 < Fraction(q ** 4, 4)

        # Verify odd interpolation gap at 2*floor(Q)+1:
        t_kink = floor_Q
        # Lower bound: 2^(4*(Q - t_kink - 1/2)_+) vs upper bound: 2^(2*(p_{2t} + p_{2t+2}))
        lb_kink_pow4 = max(Fraction(1), Fraction(q ** 4, 2 ** (4 * t_kink + 2)))
        ub_kink_pow4 = val_2p[2 * t_kink] * val_2p[2 * t_kink + 2]
        assert ub_kink_pow4 > lb_kink_pow4

    assert seen_explicit == explicit_list
    print(f"  PASS: {len(pps)} odd prime powers <= 10000 verified (exact integer/Fraction). L=D samples <=100: {L_eq_D_samples}")


# ---------------------------------------------------------------------------
# PROBE 5: §6 Local constancy of H_B(m) on enlarged C & Fourier inversion
# ---------------------------------------------------------------------------

def probe_5_local_constancy_and_fourier():
    print("[Probe 5] Testing §6 local constancy of W(0) mod q^m and exact Parseval/inversion...")
    for p, e in ((3, 1), (3, 2), (5, 1), (7, 1)):
        q = p ** e
        for m in (2, 3):
            mod = q ** m
            sys1 = make_asymmetric_system(p, e, variant=0)
            # Perturb d by q^{m-1}, c_{s,i} by q^{m-i} for 3<=i<m, and c_{s,m} arbitrarily
            d2 = sys1.d + q ** (m - 1)
            c_plus_2 = list(sys1.c[1])
            c_minus_2 = list(sys1.c[-1])
            for idx in range(len(c_plus_2)):
                i = idx + 3
                shift = q ** max(0, m - i)
                c_plus_2[idx] += 3 * shift
                c_minus_2[idx] -= 5 * shift
            sys2 = System(p, e, d2, c_plus_2, c_minus_2, name="perturbed")
            for W in product(SIGNS, repeat=m):
                w1, _ = sys1.eval_word_and_norm_deriv(W, 0, m)
                w2, _ = sys2.eval_word_and_norm_deriv(W, 0, m)
                assert w1 == w2
            # Verify distinct residues mod q^m (hence H_2(m) = q^m * 2^{-m}) for arbitrary U in C
            U_arb = sys1.make_arbitrary_C(m, seed=5)
            vals = set()
            for W in product(SIGNS, repeat=m):
                wx, _ = sys1.eval_word_and_norm_deriv(W, 0, m)
                uwx, _ = sys1.eval_series_and_deriv(U_arb, wx, m)
                vals.add(uwx)
            assert len(vals) == 2 ** m  # injective => exact Parseval H_2(m) = q^m / 2^m

    print("  PASS: Local constancy of finite word residues mod q^m and exact injectivity/H_2(m) verified.")


# ---------------------------------------------------------------------------
# PROBE 6: §7 Exhaustive controller (incl. q=7, q=9), §7.2 slope generator, §7.3 switches
# ---------------------------------------------------------------------------

def probe_6_steering_slopes_switches():
    print("[Probe 6] Testing §7.1 controller (exhaustive + live root->core), §7.2 slopes, §7.3 switches...")
    # 6a. Verify Eq. (14) and next-index difference formula directly on p-adic updates
    for p, e in ((3, 2), (5, 2), (7, 1)):
        q = p ** e
        sys = make_asymmetric_system(p, e, variant=0)
        mod2 = q * q
        u = sys.u_mod(mod2)
        half = inv_mod(2, mod2)
        for word in product(SIGNS, repeat=4):
            # Track (h, sigma) by Eq. (14) starting from (0, 0)
            h, sig = 0, 0
            for s in word:
                h = (h + sig * s) % q
                sig = s
            # Compare U_word(x) mod q^2 with (1 + u*h)*x + u*sig*x^2/2
            for x in (-1, 1, 2):
                ux, _ = sys.apply_U_colon_W((1,), word, x, 2)
                pred = ((1 + u * h) * x + u * sig * half * x * x) % mod2
                assert ux == pred

        # Verify next-index difference formula for same actual count
        k = q
        prefixes = [((1, -1, 1) if i == 0 else (-1, 1, -1) if i == 1 else (1, 1, -1)) for i in range(k)]
        hs = []
        for w_p in prefixes:
            h, sig = 0, 0
            for s in w_p:
                h = (h + sig * s) % q
                sig = s
            hs.append(h)
        z_pair = ((hs[0] - hs[1]) * inv_mod(2, q)) % q
        # Pick compatible target t with mixed index j=3
        col_plus = (1, -1) + (1,) * 2 + (-1,) * (k - 4)
        col_minus = (-1, 1) + (1,) * 2 + (-1,) * (k - 4)
        assert sum(col_plus) == sum(col_minus)
        t0 = sum(sys.apply_U_colon_W((1,), prefixes[i], col_plus[i], 2)[0] for i in range(k)) % mod2
        # Compute exact next targets via (3)
        next_j = {}
        for o, col in ((1, col_plus), (-1, col_minus)):
            s_val = sum(sys.apply_U_colon_W((1,), prefixes[i], col[i], 2)[0] for i in range(k)) % mod2
            diff = (t0 - s_val) % mod2
            assert diff % q == 0
            t_next = ((diff // q) * inv_mod(sys.d % q, q)) % q
            next_j[o] = ((k + t_next) * inv_mod(2, q)) % q
        assert (next_j[1] - next_j[-1]) % q == (-2 * z_pair) % q

    # 6b. Exhaustive verification of §7.1 state machine for q = 7, 9, 11, 13, 25, 27
    for q in (7, 9, 11, 13, 25, 27):
        # 1. Making both bank and spare equal at every j
        for j in range(q):
            if j == 0:
                continue  # pure column keeps both equal
            # Majority sign count >= (q+1)//2 >= 4
            assert max(j, q - j) >= 4
            # Also filler count of parked other pair + singletons covers {0, ..., q-2}
            fillers = {c + s for c in (0, 2) for s in range(q - 3)}
            assert fillers == set(range(q - 1))

        # 2. Step-two move z -> z + 2*tau for ALL z, tau (with dest != 0), sigma, and adversarial b
        for z in range(q):
            for tau in SIGNS:
                dest = (z + 2 * tau) % q
                if dest == 0:
                    continue
                for sig in SIGNS:
                    # Step 1: split with first sign o = tau*sig
                    o = tau * sig
                    z0 = (z + tau) % q
                    # Step 2: close with (tau*o, tau*o); check allowed j_1 values
                    req_pair = 2 if (tau * o == 1) else 0
                    allowed_j1 = {(req_pair + f) % q for f in range(q - 1)}
                    blocked = set(range(q)) - allowed_j1
                    assert blocked == {(tau * o) % q}
                    # Step 3: when blocked, j_1 = tau*o != 0 is mixed; split again with tilde_o in {-1, +1}
                    for b in range(q):
                        ok = False
                        for to in SIGNS:
                            j2 = (b - to * z0) % q
                            if j2 != (tau * to) % q:
                                ok = True
                        assert ok, f"Step 3 failed at q={q}, z={z}, tau={tau}, b={b}"

        # 3. Graph connectivity of step-two moves on (Z/qZ)\{0}, plus exit from 0
        adj = {z: set() for z in range(q)}
        for z in range(q):
            for tau in SIGNS:
                dest = (z + 2 * tau) % q
                if dest != 0:
                    adj[z].add(dest)
        for start in range(q):
            seen = {start}
            stack = [start]
            while stack:
                u_v = stack.pop()
                for nb in adj[u_v]:
                    if nb not in seen:
                        seen.add(nb)
                        stack.append(nb)
            assert {1, 2}.issubset(seen)

        # 4. Transition Step A (split spare at z=2) & Step B (split both, spare at z in {1,3})
        for b in range(q):
            # Step A: next indices b - 2, b + 2 cannot both be in {-1, 0, 1} mod q
            assert any(2 <= (b - 2 * o) % q <= q - 2 for o in SIGNS)
            # Step B: at every j_1 in [2, q-2], both pairs split (1+1) + (q-4) singletons cover [2, q-2]
            for z_sp in (1, 3):
                assert (2 * z_sp) % q != 0
                assert any((b - o * z_sp) % q != 0 for o in SIGNS)

        # 5. Core Ball: for every j_2 in [1, q-1] pick outside count c_out in {0,1,2} -> j_core in [1, q-3]
        for j2 in range(1, q):
            assert any(1 <= j2 - c_out <= q - 3 for c_out in (0, 1, 2))
        # Core step: for every j_core in [1, q-3] and every b_core, bank (z=2) avoids {q-2, q-1, 0}
        for b_core in range(q):
            assert any(1 <= (b_core - 2 * o) % q <= q - 3 for o in SIGNS)

    # 6c. Live end-to-end steering simulation from identity root into Core Ball at q=7 and q=9!
    for p, e in ((7, 1), (3, 2)):
        q = p ** e
        sys = make_asymmetric_system(p, e, variant=0)
        # Test multiple targets including pure-column trap t = 0 and t = q*(1+q)
        test_targets = [0, 1, q, q * q, 2 + 3 * q + q * q]
        for t_root in test_targets:
            # Simulate exact p-adic state (words of each lane) up to precision M_sim
            # Track exact words; compute current (h, sigma) and index j from exact p-adic sum!
            M_sim = 25
            words_lanes = [() for _ in range(q)]

            def current_state():
                depth_now = len(words_lanes[0])
                m_req = depth_now + 2
                mod_req = q ** m_req
                s_tot = sum(sys.eval_word_and_norm_deriv(w, 0, m_req)[0] for w in words_lanes) % mod_req
                diff = (t_root - s_tot) % mod_req
                assert diff % (q ** depth_now) == 0
                t_cur = ((diff // (q ** depth_now)) * inv_mod(pow(sys.d, depth_now, q * q), q * q)) % (q * q)
                j_cur = ((q + t_cur) * inv_mod(2, q)) % q
                hs, sigs = [], []
                for w in words_lanes:
                    h, sg = 0, 0
                    for s in w:
                        h = (h + sg * s) % q
                        sg = s
                    hs.append(h)
                    sigs.append(sg)
                return j_cur, hs, sigs

            def peek_next_j(col):
                depth_now = len(words_lanes[0])
                m_req = depth_now + 2
                mod_req = q ** m_req
                s_tot = sum(sys.eval_word_and_norm_deriv(words_lanes[i] + (col[i],), 0, m_req)[0]
                            for i in range(q)) % mod_req
                diff = (t_root - s_tot) % mod_req
                assert diff % (q ** (depth_now + 1)) == 0
                t_next = ((diff // (q ** (depth_now + 1))) * inv_mod(pow(sys.d, depth_now + 1, q), q)) % q
                return ((q + t_next) * inv_mod(2, q)) % q

            def apply_col(col):
                # Verify compatibility
                _ = peek_next_j(col)
                for i in range(q):
                    words_lanes[i] = words_lanes[i] + (col[i],)

            def fill_rest(working_idx, w_signs, parked_idx, p_signs_opt, req_j):
                """Assign signs to working pair, parked pair (equal), and singletons to hit req_j."""
                # req_j in 0..q (actual plus count)
                w_plus = sum(1 for s in w_signs if s == 1)
                rem = req_j - w_plus
                # parked pair gets 0 or 2 pluses, singletons (q-4 lanes) get 0..q-4
                other_lanes = [i for i in range(q) if i not in working_idx and i not in parked_idx]
                for p_val in (0, 2):
                    s_need = rem - p_val
                    if 0 <= s_need <= len(other_lanes):
                        col = [0] * q
                        col[working_idx[0]], col[working_idx[1]] = w_signs
                        ps = 1 if p_val == 2 else -1
                        col[parked_idx[0]], col[parked_idx[1]] = ps, ps
                        for idx_o, lane in enumerate(other_lanes):
                            col[lane] = 1 if idx_o < s_need else -1
                        return tuple(col)
                raise AssertionError("No filler found")

            def wait_for_mixed():
                # Try pure +1 or pure -1 BFS up to short depth to reach j != 0
                j_cur, _, _ = current_state()
                if j_cur != 0:
                    return
                # Try pure +1 up to 3 steps, or pure -1
                for seq_len in range(1, 5):
                    for pure_seq in product(SIGNS, repeat=seq_len):
                        saved = list(words_lanes)
                        ok_seq = True
                        for s in pure_seq:
                            jj, _, _ = current_state()
                            if jj != 0:
                                break
                            apply_col((s,) * q)
                        jj, _, _ = current_state()
                        if jj != 0:
                            return
                        words_lanes[:] = saved
                raise AssertionError("Failed to find mixed opportunity quickly")

            def make_both_equal():
                j_cur, _, sigs = current_state()
                if j_cur == 0:
                    apply_col((1,) * q)
                    return
                maj = 1 if j_cur >= (q + 1) // 2 else -1
                rem_plus = j_cur - (4 if maj == 1 else 0)
                col = [maj, maj, maj, maj] + [1 if i < rem_plus else -1 for i in range(q - 4)]
                apply_col(tuple(col))

            def step_two(work_idx, park_idx, tau):
                wait_for_mixed()
                j_cur, hs, sigs = current_state()
                assert sigs[work_idx[0]] == sigs[work_idx[1]]
                o = tau * sigs[work_idx[0]]
                apply_col(fill_rest(work_idx, (o, -o), park_idx, None, j_cur))
                j1, hs1, sigs1 = current_state()
                close_s = tau * o
                if j1 != (tau * o) % q:
                    req = q if (j1 == 0 and close_s == 1) else (0 if (j1 == 0 and close_s == -1) else j1)
                    apply_col(fill_rest(work_idx, (close_s, close_s), park_idx, None, req))
                else:
                    # Step 3: try both orientations to = +1, -1
                    chosen = None
                    for to in SIGNS:
                        cand = fill_rest(work_idx, (to, -to), park_idx, None, j1)
                        j2 = peek_next_j(cand)
                        if j2 != (tau * to) % q:
                            chosen = (cand, to)
                            break
                    assert chosen is not None
                    apply_col(chosen[0])
                    j2, _, _ = current_state()
                    cs2 = tau * chosen[1]
                    req2 = q if (j2 == 0 and cs2 == 1) else (0 if (j2 == 0 and cs2 == -1) else j2)
                    apply_col(fill_rest(work_idx, (cs2, cs2), park_idx, None, req2))

            def program_pair(work_idx, park_idx, target_z):
                make_both_equal()
                # BFS shortest path in step-two graph avoiding 0
                _, hs, _ = current_state()
                cur_z = ((hs[work_idx[0]] - hs[work_idx[1]]) * inv_mod(2, q)) % q
                # Simple deterministic path: if cur_z == 0, do +2; then step by +2 until target_z
                if cur_z == 0:
                    step_two(work_idx, park_idx, 1)
                    _, hs, _ = current_state()
                    cur_z = ((hs[work_idx[0]] - hs[work_idx[1]]) * inv_mod(2, q)) % q
                while cur_z != target_z:
                    # Try +2 unless it hits 0; if +2 hits 0, we can't cross 0 so we should go -2 from start
                    # Compute distance going +2 without hitting 0
                    steps_plus = []
                    tmp = cur_z
                    hit_zero = False
                    while tmp != target_z:
                        nxt = (tmp + 2) % q
                        if nxt == 0:
                            hit_zero = True
                            break
                        steps_plus.append(1)
                        tmp = nxt
                    tau = -1 if hit_zero else 1
                    step_two(work_idx, park_idx, tau)
                    _, hs, _ = current_state()
                    cur_z = ((hs[work_idx[0]] - hs[work_idx[1]]) * inv_mod(2, q)) % q

            bank = (0, 1)
            spare = (2, 3)
            program_pair(bank, spare, 1)
            program_pair(spare, bank, 2)
            # Verify bank stayed at z=1 and spare is at z=2, both equal
            _, hs, sigs = current_state()
            assert ((hs[0] - hs[1]) * inv_mod(2, q)) % q == 1 and sigs[0] == sigs[1]
            assert ((hs[2] - hs[3]) * inv_mod(2, q)) % q == 2 and sigs[2] == sigs[3]
            # Transition Step A: wait for mixed, split spare -> j1 in [2, q-2]
            wait_for_mixed()
            j_cur, _, _ = current_state()
            chosen_a = None
            for o in SIGNS:
                cand = fill_rest(spare, (o, -o), bank, None, j_cur)
                j1 = peek_next_j(cand)
                if 2 <= j1 <= q - 2:
                    chosen_a = cand
                    break
            assert chosen_a is not None
            apply_col(chosen_a)
            # Transition Step B: split BOTH pairs, orient bank to z=2, pick spare orientation -> j2 in [1, q-1]
            j1, hs, sigs = current_state()
            assert 2 <= j1 <= q - 2 and sigs[0] == sigs[1]
            ob = sigs[0]
            chosen_b = None
            for osp in SIGNS:
                col = [ob, -ob, osp, -osp] + [1 if i < j1 - 2 else -1 for i in range(q - 4)]
                j2 = peek_next_j(tuple(col))
                if 1 <= j2 <= q - 1:
                    chosen_b = tuple(col)
                    break
            assert chosen_b is not None
            apply_col(chosen_b)
            j2, hs, sigs = current_state()
            assert 1 <= j2 <= q - 1
            assert ((hs[0] - hs[1]) * inv_mod(2, q)) % q == 2 and sigs[0] == -sigs[1]
            # Core ball check: fix 1 outside column (lanes 2,3) and run 4 steps of core ball against arbitrary outside tails!
            c_out = next(c for c in (0, 1, 2) if 1 <= j2 - c <= q - 3)
            out_first = (-1, -1) if c_out == 0 else (1, -1) if c_out == 1 else (1, 1)
            # Arbitrary 4-step outside tails after out_first
            out_tails = [out_first, (1, -1), (-1, -1), (1, 1), (-1, 1)]
            for step_idx in range(4):
                j_now, hs_now, sigs_now = current_state()
                assert ((hs_now[0] - hs_now[1]) * inv_mod(2, q)) % q == 2 and sigs_now[0] == -sigs_now[1]
                o2, o3 = out_tails[step_idx]
                c_o = (1 if o2 == 1 else 0) + (1 if o3 == 1 else 0)
                j_core = (j_now - c_o) % q
                assert 1 <= j_core <= q - 3
                nxt_o2, nxt_o3 = out_tails[step_idx + 1]
                nxt_co = (1 if nxt_o2 == 1 else 0) + (1 if nxt_o3 == 1 else 0)
                # Try both orientations of bank to land next j_core in [1, q-3]
                chosen_c = None
                for ob_c in SIGNS:
                    col = [ob_c, -ob_c, o2, o3] + [1 if i < j_core - 1 else -1 for i in range(q - 4)]
                    jn = peek_next_j(tuple(col))
                    if 1 <= (jn - nxt_co) % q <= q - 3:
                        chosen_c = tuple(col)
                        break
                assert chosen_c is not None
                apply_col(chosen_c)

    # 6d. Verify §7.2 slope programming exact product formula AND cyclic order q^{a-1}
    # Explicitly test p=3 with e=1,2,3 (q=3,9,27) and p=5,7 with e=1,2 on ARBITRARY U in C!
    slope_checks = 0
    for p, e, max_a in ((3, 1, 4), (3, 2, 3), (3, 3, 2), (5, 1, 3), (5, 2, 2), (7, 1, 3), (7, 2, 2)):
        q = p ** e
        sys = make_asymmetric_system(p, e, variant=1)
        U_arb = sys.make_arbitrary_C(max_a + 1, seed=11)
        for a in range(1, max_a + 1):
            mod = q ** a
            # Find fixed points xi of S=(+1,) and zeta of T=(+1,-1) mod q^{a+1}
            mod_hi = q ** (a + 1)
            xi, zeta = 1, 1
            for _ in range(a + 2):
                xi, _ = sys.eval_word_and_norm_deriv((1,), xi, a + 1)
                zeta, _ = sys.eval_word_and_norm_deriv((1, -1), zeta, a + 1)
            assert sys.eval_word_and_norm_deriv((1,), xi, a + 1)[0] == xi
            assert sys.eval_word_and_norm_deriv((1, -1), zeta, a + 1)[0] == zeta
            _, ell = sys.eval_word_and_norm_deriv((1,), xi, a + 1)
            _, delta = sys.eval_word_and_norm_deriv((1, -1), zeta, a + 1)
            u2 = sys.u_mod(q * q)
            assert (ell - 1 - u2) % (q * q) == 0
            assert (delta - 1 + 2 * u2) % (q * q) == 0
            step = (delta * inv_mod((ell * ell) % mod, mod)) % mod
            if a >= 2:
                assert (step - 1 + 4 * u2) % (q * q) == 0
                assert vp(exact_plog(step, p, e * a), p) == e
                assert pow(step, q ** (a - 1), mod) == 1
                assert pow(step, (q ** (a - 1)) // p, mod) != 1

            # Check ALL r in [a, a + q^{a-1}) against exact formula on line 295!
            n_a = 3 * a + 2 * (q ** (a - 1))
            # Precompute S-tail product prod_{i=0}^{a-1} S'(S^i 0)/u
            s_tail_prod = 1
            cur_s = 0
            for _ in range(a):
                cur_s, ds = sys.eval_branch_and_deriv(1, cur_s, a)
                s_tail_prod = (s_tail_prod * ds) % mod

            seen_slopes = set()
            for r in range(a, a + q ** (a - 1)):
                tw = sys.tune_word(a, r)
                assert len(tw) == n_a and tw[-a:] == (1,) * a
                _, actual_slope = (None, sys.slope_U_colon_W(U_arb, tw, 0, a))
                # Compute product formula on line 295 directly
                t_prod = 1
                cur_t = xi % mod
                for _ in range(r):
                    cur_t, dt = sys.eval_word_and_norm_deriv((1, -1), cur_t, a)
                    t_prod = (t_prod * dt) % mod
                _, u_der = sys.eval_series_and_deriv(U_arb, cur_t, a)
                formula_slope = (u_der * t_prod * pow(ell % mod, n_a - 2 * r - a, mod) * s_tail_prod) % mod
                assert actual_slope == formula_slope
                seen_slopes.add(actual_slope)
                slope_checks += 1
            assert seen_slopes == set(range(1, mod, q))

    # 6e. Verify §7.3 backward recursion algebraically for full m*(q-1) schedules
    #     (note: exact l_i = 3(r_i+1) + 2*q^{r_i} is an M-level exponential tower, so we check
    #     exact exponential l_i on 2-event transitions and verify the recursion invariants
    #     for arbitrary l_i >= 2 on full M = m*(q-1) schedules) + live padded 2-switch sim!
    for q in (3, 5, 7, 9):
        # Exact exponential l_i on every 2-event transition (j_1, j_2) with j_2 - j_1 in {0, 1}
        for m in (1, 2, 3):
            for dj in (0, 1):
                j2 = m - 1
                j1 = j2 - dj
                if j1 < 0:
                    continue
                r2 = m + 1
                l2 = 3 * (r2 + 1) + 2 * (q ** r2)
                r1 = r2 + 1 + l2 + j1 - j2
                assert r1 > r2 + 1
                # Relative to n1 = 0 (since n1 = l1 only shifts N by l1):
                n1_rel = 0
                n2_rel = n1_rel + 1 + l2
                N_rel_check = n1_rel + r1 - j1
                assert n2_rel + r2 == N_rel_check + j2
                assert N_rel_check - n2_rel == 2
        # Full M = m*(q-1) schedule invariants with surrogate monotone l(r) = 3(r+1) + 2*r >= 2
        for m in (1, 2, 3):
            js = [j for j in range(m) for _ in range(q - 1)]
            M = len(js)
            r_list = [0] * M
            r_list[-1] = m + 1
            for i in range(M - 2, -1, -1):
                l_next = 3 * (r_list[i + 1] + 1) + 2 * r_list[i + 1]
                r_list[i] = r_list[i + 1] + 1 + l_next + js[i] - js[i + 1]
            for i in range(M - 1):
                assert r_list[i] > r_list[i + 1] + 1
            n_list = []
            for i in range(M):
                l_i = 3 * (r_list[i] + 1) + 2 * r_list[i]
                n_list.append(l_i if i == 0 else n_list[-1] + 1 + l_i)
            N_val = n_list[0] + r_list[0] - js[0]
            for i in range(M):
                assert n_list[i] + r_list[i] == N_val + js[i]
            assert N_val - n_list[-1] == 2

    # Live 3-switch simulation (digits j = 0, 0, 1; r_last = m+1 = 3 => N - n_last = 2 => 1 pad letter!)
    # Check ALL 8 combinations of 3 switches, starting from tuned precision for event 1 (mod q^{N+2}),
    # verifying exact compatibility through N, exact +2*u^{j_i} shift at every switch,
    # and terminal maps congruent modulo q^{m+1} up to permutation!
    for p, e in ((7, 1), (3, 2)):
        q = p ** e
        sys = make_asymmetric_system(p, e, variant=0)
        # 3 events with j = (0, 0, 1), r_3 = 3 (m = 2, so r_last = m+1 = 3, pad = 1 letter!)
        # Actually r_3 = 2 (m = 1+1 = 2, j = (0, 1) with 1 pad letter -> n_last = N-2 -> r_2 = 3, l_2 = 9 + 2*q^2)
        # Let's do 2 events at j = (0, 1) with r_2 = 3 (so 1 padding letter after last split!)
        # AND check 3 events with artificial tiny r_3=2, r_2=2+1+l_3, etc.?
        # Better: exact 2-event test WITH the 1-letter padding (r_last = 3, m = 2, j = (0, 1), N - n_2 = 2)!
        # Wait: l_2 = n(4) = 12 + 2*q^3 is 698 for q=7, 1470 for q=9 — totally fast!
        r2 = 3
        l2 = 3 * (r2 + 1) + 2 * (q ** r2)  # tune precision r2+1 = 4
        n2_rel = 1 + l2  # elapsed after event 1 split (step 1) + event 2 tuning (l2)
        # Event 1 has j_1 = 0, event 2 has j_2 = 1; N = n2_rel + r2 - 1 = n2_rel + 2
        N_rel = n2_rel + 2
        r1 = N_rel  # so n1_rel=0 + r1 = N_rel + 0
        # Total length from clock origin = N_rel (step 1: split1; steps 2..1+l2: tune2; step 2+l2: split2; step 3+l2=N_rel: pad!)
        mod_M = q ** (N_rel + 2)
        u_M = sys.u_mod(mod_M)
        # Baseline incoming maps at event 1: U1 = (1 + u^{r1})*Y, U2 = 1*Y (realized via a common map Y in C)
        Y_base = (1, q % mod_M, (q * q) % mod_M)
        # Tuning words for event 2 (precision r2+1 = 4) starting from U_i : b_{s_i}
        mod4 = q ** 4
        u4 = sys.u_mod(mod4)
        tunes = []
        for idx_l, s1 in enumerate((1, -1)):
            target_sl = (1 + pow(u4, r2, mod4)) % mod4 if idx_l == 0 else 1
            found = None
            for r_val in range(4, 4 + q ** 3):
                tw = (s1,) + sys.tune_word(4, r_val)
                sl = sys.slope_U_colon_W(Y_base, tw, 0, 4)
                if sl == target_sl:
                    found = tw
                    break
            assert found is not None and len(found) == 1 + l2
            tunes.append(found)
        pad_pair = (1, -1)  # 1 padding letter at step N_rel!

        # Evaluate all 4 switch schedules (sw1, sw2) in {0,1}^2 (cache per unique word)
        sums = {}
        term_maps = set()
        word_x0_cache = {}
        word_sig_cache = {}
        for sw1, sw2 in product((0, 1), repeat=2):
            # Physical lane 0 has factor (1 + u^{r1}), lane 1 has factor 1
            factors = ((1 + pow(u_M, r1, mod_M)) % mod_M, 1)
            total_center = 0
            ordered_term = [None, None]
            for phys in (0, 1):
                p1 = phys ^ sw1  # planned lane entering step 1 & tune2
                p2 = p1 ^ sw2    # planned lane entering step n2+1 & pad
                full_w = tunes[p1] + ((1, -1)[p2], pad_pair[p2])
                assert len(full_w) == N_rel
                if full_w not in word_x0_cache:
                    wx, _ = sys.eval_word_and_norm_deriv(full_w, 0, N_rel + 2)
                    ywx, _ = sys.eval_series_and_deriv(Y_base, wx, N_rel + 2)
                    word_x0_cache[full_w] = ywx
                    # Terminal map modulo q^{m+1} = q^3 (tighter than q^2)
                    # Reuse wx (mod q^{N_rel+2})? Compute exact val at z_pt mod q^3 via big_m = N_rel+3
                    sig_base = []
                    w0_3, _ = sys.eval_word_and_norm_deriv(full_w, 0, N_rel + 3)
                    uw0_3, _ = sys.eval_series_and_deriv(Y_base, w0_3, N_rel + 3)
                    inv_d_N = inv_mod(pow(sys.d, N_rel, q ** 3), q ** 3)
                    for z_pt in (-1, 1, 2):
                        wz_3, _ = sys.eval_word_and_norm_deriv(full_w, z_pt, N_rel + 3)
                        uwz_3, _ = sys.eval_series_and_deriv(Y_base, wz_3, N_rel + 3)
                        df = (uwz_3 - uw0_3) % (q ** (N_rel + 3))
                        assert df % (q ** N_rel) == 0
                        sig_base.append(((df // (q ** N_rel)) * inv_d_N) % (q ** 3))
                    word_sig_cache[full_w] = tuple(sig_base)
                total_center = (total_center + factors[phys] * word_x0_cache[full_w]) % mod_M
                ordered_term[p2] = tuple((factors[phys] * v) % (q ** 3) for v in word_sig_cache[full_w])
            sums[sw1, sw2] = total_center
            term_maps.add(tuple(ordered_term))

        # Terminal maps (up to permutation) agree mod q^3 (hence mod q^2 = q^m!)
        assert len(term_maps) == 1
        # All schedules match same target mod q^{N_rel}
        assert len({v % (q ** N_rel) for v in sums.values()}) == 1
        # Exact center shifts: sw1 shifts by -2*u^{N_rel} mod q^{N_rel+1}, sw2 by -2*u^{N_rel+1} mod q^{N_rel+2}
        for b_sw in (0, 1):
            assert (sums[1, b_sw] - sums[0, b_sw] + 2 * pow(u_M, N_rel, mod_M)) % (q ** (N_rel + 1)) == 0
            assert (sums[b_sw, 1] - sums[b_sw, 0] + 2 * pow(u_M, N_rel + 1, mod_M)) % mod_M == 0

    # 6f. Full same-digit residue exhaustion + fixed-core compatibility check at q=3, k=5 (m=1, M=q-1=2 switches on j=0)
    sys3 = make_asymmetric_system(3, 1, variant=0)
    q3 = 3
    r2_3 = 2
    l2_3 = 3 * 3 + 2 * (q3 ** 2)  # 27
    N_3 = 1 + l2_3 + 2  # 30
    r1_3 = N_3  # 30
    mod_3 = q3 ** (N_3 + 1)
    u_3 = sys3.u_mod(mod_3)
    Y3 = (1, q3 % mod_3, (q3 * q3) % mod_3)
    mod3_3 = q3 ** 3
    u3_3 = sys3.u_mod(mod3_3)
    tunes3 = []
    for idx_l, s1 in enumerate((1, -1)):
        target_sl = (1 + pow(u3_3, r2_3, mod3_3)) % mod3_3 if idx_l == 0 else 1
        found = None
        for r_val in range(3, 3 + q3 ** 2):
            tw = (s1,) + sys3.tune_word(3, r_val)
            if sys3.slope_U_colon_W(Y3, tw, 0, 3) == target_sl:
                found = tw
                break
        assert found is not None
        tunes3.append(found)
    # Build baseline free-pair words and a fixed 3-lane core compatible with an arbitrary target t_init mod q3^{N_3+1}
    base_free = [tunes3[0] + (1, 1), tunes3[1] + (-1, -1)]
    t_init = 123456789 % mod_3
    # Solve 3-lane core step-by-step (k-2 = 3 >= q3-1 = 2 covers every residue!)
    core_w = [(), (), ()]
    for step in range(N_3):
        lev = step + 1
        mod_lev = q3 ** lev
        free_sum = sum(
            sys3.eval_series_and_deriv(
                Y3, sys3.eval_word_and_norm_deriv(base_free[i][:lev], 0, lev)[0], lev
            )[0] * ((1 + pow(u_3, r1_3, mod_lev)) if i == 0 else 1)
            for i in (0, 1)
        ) % mod_lev
        # Find 3 core signs making total sum == t_init mod q3^lev
        found_c = None
        for c_col in product(SIGNS, repeat=3):
            c_sum = sum(sys3.eval_word_and_norm_deriv(core_w[j] + (c_col[j],), 0, lev)[0] for j in range(3)) % mod_lev
            if (free_sum + c_sum - t_init) % mod_lev == 0:
                found_c = c_col
                break
        assert found_c is not None
        for j in range(3):
            core_w[j] = core_w[j] + (found_c[j],)
    # Now keep core_w FIXED and toggle (sw1, sw2) in {(0,0), (1,0), (1,1)} -> must exhaust ALL 3 residues mod q3!
    core_sum_full = sum(sys3.eval_word_and_norm_deriv(w, 0, N_3 + 1)[0] for w in core_w) % mod_3
    reached_residues = set()
    for sw1, sw2 in ((0, 0), (1, 0), (1, 1)):
        factors = ((1 + pow(u_3, r1_3, mod_3)) % mod_3, 1)
        f_sum = 0
        for phys in (0, 1):
            p1 = phys ^ sw1
            p2 = p1 ^ sw2
            fw = tunes3[p1] + ((1, -1)[p2], (1, -1)[p2])
            wx, _ = sys3.eval_word_and_norm_deriv(fw, 0, N_3 + 1)
            ywx, _ = sys3.eval_series_and_deriv(Y3, wx, N_3 + 1)
            f_sum = (f_sum + factors[phys] * ywx) % mod_3
        diff_res = (t_init - core_sum_full - f_sum) % mod_3
        assert diff_res % (q3 ** N_3) == 0  # Compatible at EVERY intermediate level 1..N_3!
        t_N_mod_q = ((diff_res // (q3 ** N_3)) * inv_mod(pow(sys3.d, N_3, q3), q3)) % q3
        reached_residues.add(t_N_mod_q)
    assert reached_residues == {0, 1, 2}

    print(f"  PASS: Exhaustive §7.1 controller (q=7..27) + live root->core (q=7,9) + {slope_checks} §7.2 slopes + padded §7.3 switches.")


# ---------------------------------------------------------------------------
# PROBE 7: §8 Five obstructions (incl. live Obstruction 5) & §9 small boundary
# ---------------------------------------------------------------------------

def probe_7_obstructions_and_boundary():
    print("[Probe 7] Testing §8 five obstructions (incl. live Obstruction 5) and §9 small boundary...")
    # 7a. Obstructions 1-4 across all odd prime powers <= 257
    for _, _, q in odd_prime_powers(257):
        for k in range(1, q + 1):
            residues = [(2 * r - k) % q for r in range(k + 1)]
            if k < q - 1:
                assert len(set(residues)) < q
                if k == q - 2:
                    assert 0 not in residues
            else:
                assert set(residues) == set(range(q))
            if k <= q - 1:
                # Diagonal y = k*x forces unique pure count at every step
                assert residues.count(residues[0]) == 1
                assert residues.count(residues[-1]) == 1
            else:
                # At k=q, j=0 has exactly 2 pure choices; j!=0 has >= q >= 3 choices
                assert [r for r, val in enumerate(residues) if val == 0] == [0, q]
        assert (1 << (q - 1)) > q
        assert Fraction(1 << q, q) > 2  # beta_q > 2

    # 7b. Live Obstruction 5 at q = 3, 5, 7, 9!
    # Tune q lanes from a nontrivial actual root prefix to slopes (1^{q-1}, 1-q) mod q^m,
    # append m common pluses, form exact target y, and exhaustively verify that at the tuned
    # node there are EXACTLY 2^m compatible relative depth-m tuples (all pure) and ZERO mixed!
    for p, e, m in ((3, 1, 3), (5, 1, 2), (7, 1, 2), (3, 2, 2)):
        q = p ** e
        sys = make_asymmetric_system(p, e, variant=0)
        mod = q ** m
        # Start from nontrivial distinct actual root prefixes of length 2
        prefixes = [((1, -1) if i % 2 == 0 else (-1, 1)) for i in range(q)]
        tuned_words = []
        for i in range(q):
            target_slope = 1 if i < q - 1 else (1 - q) % mod
            found = None
            for r_val in range(m, m + q ** (m - 1)):
                cand = prefixes[i] + sys.tune_word(m, r_val)
                _, sl = sys.eval_word_and_norm_deriv(cand, 0, m)
                if sl == target_slope:
                    found = cand
                    break
            assert found is not None
            tuned_words.append(found)
        # Verify common-input sum vanishes mod q^m for EVERY x!
        for x in (-2, -1, 0, 1, 2, p, q + 1):
            tot = sum(sys.apply_U_colon_W((1,), w, x, m)[0] for w in tuned_words) % mod
            assert tot == 0
        # Append m common pluses + arbitrary further tail to create an actual target y
        N_tuned = len(tuned_words[0])
        full_tail = (1,) * m + (-1, 1)
        m_full = N_tuned + m + 2
        mod_full = q ** m_full
        y_exact = sum(sys.eval_word_and_norm_deriv(w + full_tail, 0, m_full)[0] for w in tuned_words) % mod_full
        # Compute exact residual t_tuned at the tuned node (mod q^m)
        center_tuned = sum(sys.eval_word_and_norm_deriv(w, 0, N_tuned + m)[0] for w in tuned_words) % (q ** (N_tuned + m))
        diff_t = (y_exact - center_tuned) % (q ** (N_tuned + m))
        assert diff_t % (q ** N_tuned) == 0
        t_tuned = ((diff_t // (q ** N_tuned)) * inv_mod(pow(sys.d, N_tuned, mod), mod)) % mod
        assert t_tuned == 0  # Residual is 0 mod q^m!

        # Recursively enumerate ALL compatible relative depth-m tuples (step by step!)
        def count_compat(cur_words, rem_steps):
            if rem_steps == 0:
                return 1, 1  # (total, pure_only)
            depth_now = len(cur_words[0]) - N_tuned
            # Check residual mod q at this node
            # Since cur_words are relative words from tuned_words, compute sum mod q^{depth_now + 1}
            lev = depth_now + 1
            mod_lev = q ** lev
            # Compute partial sum of U_i(W_i(0)) mod q^lev
            s_cur = sum(sys.apply_U_colon_W((1,), tuned_words[i],
                        sys.eval_word_and_norm_deriv(cur_words[i][N_tuned:], 0, lev)[0], lev)[0]
                        for i in range(q)) % mod_lev
            # Actually compute t_sub mod q directly via U_i(W_i(s_i))
            # Just iterate over columns with valid residue mod q:
            # First compute current residual mod q:
            if depth_now == 0:
                t_sub_q = t_tuned % q
            else:
                # exact residual from tuned node
                t_sub_q = (((t_tuned - s_cur) % mod_lev) // (q ** depth_now)
                           * inv_mod(pow(sys.d, depth_now, q), q)) % q
            j_req = ((q + t_sub_q) * inv_mod(2, q)) % q
            tot_c = 0
            pure_c = 0
            # Only columns with plus-count == j_req mod q are compatible!
            if j_req == 0:
                # ONLY the two pure columns are allowed!
                for s in SIGNS:
                    nxt = [cur_words[i] + (s,) for i in range(q)]
                    tc, pc = count_compat(nxt, rem_steps - 1)
                    tot_c += tc
                    pure_c += pc
            else:
                raise AssertionError(f"Unexpected mixed j_req={j_req} inside pure subtree!")
            return tot_c, pure_c

        tot_compat, pure_compat = count_compat(tuned_words, m)
        assert tot_compat == 2 ** m and pure_compat == 2 ** m

    # 7c. §9 Small boundary checks at q=3, 5
    for q in (3, 5):
        D = 2 * q.bit_length()
        assert D + 1 == q + 2
        # p_{q-1} = Q - (q-1)/2 > 0 <=> q^2 > 2^{q-1}
        assert q * q > (1 << (q - 1))
        # Split-core failure: at q=3, [1, q-3] empty; at q=5, b=1 gives b-2=4, b+2=3 both in {3,4,0}
        assert any(all(not (1 <= (b - 2 * o) % q <= q - 3) for o in SIGNS) for b in range(q))

    print("  PASS: All 5 obstructions (incl. live Obstruction 5 at q=3,5,7,9) and §9 small boundary verified.")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so all assertions execute.")
    probe_1_eq6_and_log()
    probe_2_eq10_and_eq12()
    probe_3_lemma2_table_and_ledger()
    probe_4_theorem4_thresholds()
    probe_5_local_constancy_and_fourier()
    probe_6_steering_slopes_switches()
    probe_7_obstructions_and_boundary()
    print("[EXACT COMPUTATION] R11-RT-A HOSTILE VERIFIER PASS: all 7 probes verified with zero failures.")


if __name__ == "__main__":
    main()
