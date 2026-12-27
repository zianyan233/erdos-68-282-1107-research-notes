# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent Adversarial Red-Team Verification Suite for Round 8 Track R8-A.

Zero shared code with verify_r8_a.py. Run with:
    python3 -B .../theory-exploration/round8/r8-redteam/verify_r8_rt_a.py
"""

from collections import defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import product
import math

# High precision Decimal context for independent verification of transcendental bounds
getcontext().prec = 70


# ---------------------------------------------------------------------------
# Independent p-adic / modular arithmetic engine (Fan-Liao & asymmetric (4))
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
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


def odd_prime_powers(lo: int, hi: int):
    res = []
    for n in range(lo, hi + 1):
        if n % 2 == 0:
            continue
        # Check if n = p^e
        tmp = n
        p = 3
        while p * p <= tmp:
            if tmp % p == 0:
                while tmp % p == 0:
                    tmp //= p
                if tmp == 1:
                    res.append((n, p))
                break
            p += 2
        else:
            if tmp > 2:
                res.append((n, tmp))
    return res


def sqrt_1_plus_mod(t2: int, mod: int) -> int:
    """Hensel lift of sqrt(1 + t2) == 1 (mod q) modulo mod (odd prime power)."""
    # Compute via Taylor/binomial series when possible, or Hensel lift
    # Using exact quadratic Hensel lift from r = 1
    r = 1
    inv2 = pow(2, -1, mod)
    z = (1 + t2) % mod
    # Doubling precision
    for _ in range(mod.bit_length() + 2):
        diff = (r * r - z) % mod
        if diff == 0:
            return r
        r = (r - diff * pow(2 * r, -1, mod)) % mod
    raise RuntimeError("Hensel lift did not converge")


class StructuralSystem:
    """Independent representation of a binary system in structural class (4)."""

    def __init__(self, q: int, d_inv: int, kind: str, asym_coeffs=None):
        """
        q: odd prime power
        d_inv: integer coprime to q representing d^{-1} (so u = q * d)
        kind: 'rational' (b_s(x) = u*x + s*sqrt(1 + u^2*x^2)) or 'asym'
        asym_coeffs: dict {+1: [c3, c4, ...], -1: [c3, c4, ...]}
        """
        assert math.gcd(q, d_inv) == 1 and q % 2 == 1
        self.q = q
        self.d_inv = d_inv
        self.kind = kind
        self.asym_coeffs = asym_coeffs or {1: [1, 0], -1: [2, 0]}

    def step(self, s: int, x: int, mod: int):
        """Return (b_s(x) mod mod, b_s'(x)/u mod mod)."""
        d = pow(self.d_inv, -1, mod)
        u = (self.q * d) % mod
        ux = (u * x) % mod
        if self.kind == "rational":
            rad = sqrt_1_plus_mod((ux * ux) % mod, mod)
            val = (ux + s * rad) % mod
            der_div_u = (1 + s * ux * pow(rad, -1, mod)) % mod
            return val, der_div_u
        else:
            inv2 = pow(2, -1, mod)
            val = (s + ux + s * inv2 * ux * ux) % mod
            der_div_u = (1 + s * ux) % mod
            ux_pow = (ux * ux) % mod  # ux^2
            for idx, c in enumerate(self.asym_coeffs[s], start=3):
                ux_pow_prev = ux_pow
                ux_pow = (ux_pow * ux) % mod  # ux^idx
                val = (val + c * ux_pow) % mod
                der_div_u = (der_div_u + idx * c * ux_pow_prev) % mod
            return val, der_div_u

    def eval_word(self, word, x: int, mod: int):
        """Evaluate word (outermost first) at x mod mod; return (W(x), W'(x)/u^|W|)."""
        cur_x = x % mod
        cur_d = 1
        for s in reversed(word):
            cur_x, step_d = self.step(s, cur_x, mod)
            cur_d = (cur_d * step_d) % mod
        return cur_x, cur_d

    def eval_U_word(self, word, x: int, prec_m: int) -> int:
        """Compute U_W(x) = (W(x) - W(0)) / u^|W| mod q^prec_m."""
        n = len(word)
        q = self.q
        mod_big = q ** (prec_m + n)
        wx, _ = self.eval_word(word, x, mod_big)
        w0, _ = self.eval_word(word, 0, mod_big)
        diff = (wx - w0) % mod_big
        assert diff % (q ** n) == 0
        quot = diff // (q ** n)
        mod_out = q ** prec_m
        # Dividing by u^n = q^n * d^n means multiplying quot by d_inv^n
        return (quot * pow(self.d_inv, n, mod_out)) % mod_out


# ---------------------------------------------------------------------------
# TEST 1: Arithmetic, 2B + 1 <= q, and §4.1 steering inequalities
# ---------------------------------------------------------------------------

def test_1_scope_and_steering_inequalities():
    print("[TEST 1] Scope (2B+1 <= q) and §4.1 steering inequalities across odd prime powers...")
    # Confirm small failures below 9
    for q in (3, 5):
        B = (q - 1).bit_length()
        assert 2 * B + 1 > q, f"Expected failure at q={q}"
    # Confirm 2B+1 <= q and all §4.1 inequalities for ALL odd prime powers 9 <= q <= 5000
    # plus large Fermat/near-power-of-2 shapes 2^m + 1
    opps = odd_prime_powers(9, 5000)
    assert len(opps) > 600
    for q, p in opps:
        B = (q - 1).bit_length()
        assert 2 ** (B - 1) < q < 2 ** B
        assert 2 * B + 1 <= q, f"2B+1 <= q failed at q={q}"
        # beta_q = 2^q / q > 2
        assert (1 << q) > 2 * q
        # Spot-check steering residue inequalities exhaustively for q <= 300
        if q <= 300:
            dist = lambda r: min(r % q, (-r) % q)
            # Split 1: separation 4 => dist >= 2
            assert all(max(dist(b), dist(b + 4)) >= 2 for b in range(q))
            # Split 2: z_spare in {1, 3}, separation 2z => dist >= 1
            for z in (1, 3):
                assert all(max(dist(b), dist(b + 2 * z)) >= 1 for b in range(q))
            # Core entry: for every j in [1, q-1], some c in {0, 1, 2} puts j-c in [1, q-3]
            assert all(any(1 <= j - c <= q - 3 for c in (0, 1, 2)) for j in range(1, q))
            # Core maintenance: forbidden {q-2, q-1, 0} disjoint from shift by +4
            forb = {q - 2, q - 1, 0}
            assert forb.isdisjoint({(x + 4) % q for x in forb})
    # Check 2^m + 1 for m = 3..200
    for m in range(3, 201):
        q = (1 << m) + 1
        B = (q - 1).bit_length()
        assert B == m + 1 and 2 * B + 1 <= q
    print(f"  PASS: Verified {len(opps)} odd prime powers in [9, 5000] and 2^m+1 (m=3..200).")


# ---------------------------------------------------------------------------
# TEST 2: §2.1-2.2 Rotation mod q^(m+1), Markov mixing, and J_t submultiplicativity
# ---------------------------------------------------------------------------

def test_2_rotation_mixing_and_entropy():
    print("[TEST 2] §2.1-2.2 Rotation eqs. (3)-(4), Markov chain, and §2.2 J_t submultiplicativity...")
    # Test eq. (3) at precision q^(m+1) (stronger than q^m!) from arbitrary U0 in C
    # across primes (11, 13) and prime powers (9, 25, 27)
    configs = [
        (9, 10, "rational", 3),    # A=5 -> d_inv = 2*A = 10
        (9, 1, "asym", 3),         # asymmetric at q=9
        (11, 3, "asym", 2),        # non-Fan-Liao prime q=11
        (13, 5, "asym", 2),        # non-Fan-Liao prime q=13
        (25, 7, "asym", 2),        # q=25
        (27, 4, "asym", 2),        # odd prime cube q=27
    ]
    for q, d_inv, kind, m in configs:
        sys = StructuralSystem(q, d_inv, kind, {1: [1, 3], -1: [2, 5]})
        M = q ** m
        M1 = q ** (m + 1)
        # Arbitrary nonlinear initial map U0 in C: U0(x) = (1+2q)x + 3q x^2 + 5q^2 x^3 + 7q^3 x^4
        def eval_U0(x, mod):
            return ((1 + 2 * q) * x + 3 * q * x * x + 5 * q * q * (x ** 3) + 7 * (q ** 3) * (x ** 4)) % mod

        def eval_U0_der(x, mod):
            return ((1 + 2 * q) + 6 * q * x + 15 * q * q * x * x + 28 * (q ** 3) * (x ** 3)) % mod

        # Check eq. (3) holds mod q^(m+1) for sample words V of length m
        sample_Vs = [(-1,) * m, (1,) * m, tuple(1 if i % 2 == 0 else -1 for i in range(m))]
        for V in sample_Vs:
            mod_big = q ** (m + 1 + m)
            v0, vd0 = sys.eval_word(V, 0, mod_big)
            lam = (eval_U0_der(v0, M1) * vd0) % M1
            assert (lam - 1) % q == 0
            for x in (0, 1, -1, 2, 7):
                vx, _ = sys.eval_word(V, x, mod_big)
                diff = (eval_U0(vx, mod_big) - eval_U0(v0, mod_big)) % mod_big
                assert diff % (q ** m) == 0
                u_now = ((diff // (q ** m)) * pow(d_inv, m, M1)) % M1
                yv = (sys.eval_U_word(V, x, m + 1) * pow(vd0 % M1, -1, M1)) % M1
                assert (u_now - lam * yv) % M1 == 0, f"Eq. (3) failed mod q^(m+1) at q={q}"

        # Check eq. (4): T^r S^(n-2r) sweeps G_m bijectively with constant ratio R == 1 - 4u (mod q^2)
        R_ord = q ** (m - 1)
        n_rot = 3 * m + 2 * R_ord
        P_init = (-1, 1, -1, 1)
        slopes = []
        for r in range(m, m + R_ord):
            w = P_init + (1, -1) * r + (1,) * (n_rot - 2 * r)
            assert n_rot - 2 * r >= m + 2
            _, sl = sys.eval_word(w, 0, M)
            slopes.append(sl)
        assert sorted(slopes) == list(range(1, M, q)), f"Bijection onto G_m failed at q={q}, m={m}"
        R_ratio = (slopes[1] * pow(slopes[0], -1, M)) % M
        for i in range(R_ord):
            assert (slopes[i] * R_ratio) % M == slopes[(i + 1) % R_ord]
        d_mod_q2 = pow(d_inv, -1, q * q)
        assert (R_ratio - (1 - 4 * q * d_mod_q2)) % (q * q) == 0

    # Verify Markov chain (V, lam) is doubly stochastic at q=9, m=2 (states: 4 * 9 = 36)
    sys9 = StructuralSystem(9, 10, "rational")
    m = 2
    M = 9 ** m
    G_m = list(range(1, M, 9))
    in_degree = defaultdict(int)
    for V in product((-1, 1), repeat=m):
        # Compute Y_V'(s) mod M directly: Y_V'(s) = V'(s) / V'(0) mod M
        _, d0 = sys9.eval_word(V, 0, M)
        inv_d0 = pow(d0, -1, M)
        for s in (-1, 1):
            _, ds = sys9.eval_word(V, s, M)
            mult = (ds * inv_d0) % M
            assert (mult - 1) % 9 == 0
            V_next = V[1:] + (s,)
            for lam in G_m:
                in_degree[(V_next, (lam * mult) % M)] += 1
    assert len(in_degree) == (2 ** m) * len(G_m)
    assert all(cnt == 2 for cnt in in_degree.values()), "Markov chain not doubly stochastic!"

    # Verify §2.2 stationary average of int f_m dmu <= K_q = 1 + q/(1 - q/2^B)
    # Exact enumeration at q=9, B=4, m=2: compute exact collision count averaged over G_2^4 and V in {+-1}^2
    # For fixed V = (V1..V4) and X, X' in {+-1}^2 (so 2^2=4 endpoints per coord), compute exact average over G_2^4!
    q, B, m = 9, 4, 2
    M = q ** m  # 81
    K_q = Fraction(1) + Fraction(q, 1 - Fraction(q, 2 ** B))
    # Precompute Y_V(w) mod 81 for V in {+-1}^2 and future w in {+-1}^2
    YV_vals = {}
    for V in product((-1, 1), repeat=2):
        _, vd0 = sys9.eval_word(V, 0, M)
        inv_vd0 = pow(vd0, -1, M)
        vals = []
        for fut in product((-1, 1), repeat=2):
            fx, _ = sys9.eval_word(fut, 0, M)
            vals.append((sys9.eval_U_word(V, fx, m) * inv_vd0) % M)
        YV_vals[V] = vals
    # For a single V-tuple, average over lam in G_2^4 of sum_{z mod 81} 81 * p(z)^2
    # By linearity, this equals 81 * E_{V} E_{X, X'} Pr_{lam in G_2^4}(sum lam_i (Y_{V_i}(X_i) - Y_{V_i}(X_i')) == 0 mod 81)
    # Note: for fixed differences D_1..D_4 mod 81, writing lam_i = 1 + 9 t_i (t_i in Z/9Z):
    # sum D_i + 9 sum t_i D_i == 0 mod 81.
    # This holds iff 9 | sum D_i AND sum t_i (D_i mod 9) == -(sum D_i)/9 mod 9.
    # For fixed (D_1..D_4):
    #   - if any 3 nmid D_i (i.e. j=0): prob over t is 1/9 if 9|sum D_i else 0 (<= 1/9 = q^{-(2-0-1)})
    #   - if all 9 | D_i (i.e. j>=1): 9 sum t_i D_i == 0 mod 81 ALWAYS! So prob is 1 if 81 | sum D_i else 0 (<= 1 = q^{-(2-1-1)})
    # Check exact stationary average over ALL 4^4 = 256 V-tuples by computing exact residue histograms per (V, lam)!
    # Even simpler: average over all 4^4 V-tuples of E_{X,X'}[Pr_{lam}] using the exact formula above (verified directly on a sample V-tuple!)
    # Direct brute-force check of Pr_{lam} formula on one concrete V-tuple:
    V_test = ((1, 1), (1, -1), (-1, 1), (-1, -1))
    exact_sum_f = 0
    for lams in product(G_m, repeat=4):
        # Compute 4-fold sum distribution of lam_i * Y_{V_i}(X_i) mod 81
        hist = {0: 1}
        for i in range(4):
            nh = defaultdict(int)
            li = lams[i]
            for val in YV_vals[V_test[i]]:
                shift = (li * val) % M
                for k_res, cnt in hist.items():
                    nh[(k_res + shift) % M] += cnt
            hist = nh
        # int f_m dmu = 81 * sum (cnt / 4^4)^2
        exact_sum_f += sum(c * c for c in hist.values())
    avg_int_fm_Vtest = Fraction(M * exact_sum_f, (len(G_m) ** 4) * (4 ** 8))
    assert avg_int_fm_Vtest < K_q, f"Stationary average {float(avg_int_fm_Vtest)} exceeded K_q={float(K_q)}"

    # Verify J_t submultiplicativity on concrete distributions for t in {0.1, 0.5, 1.0}
    # At depth 1+1=2 for B=4 at q=9, check int f_2^t dmu <= J_t(1)^2 for root U=(x,x,x,x)
    # Wait: compute exact root f_2 and compare against max over first-step updates!
    w1_vals = [sys9.eval_word((s,), 0, 81)[0] for s in (-1, 1)]
    w2_vals = [sys9.eval_word(w, 0, 81)[0] for w in product((-1, 1), repeat=2)]
    h1 = defaultdict(int)
    for tup in product(w1_vals, repeat=4):
        h1[sum(tup) % 9] += 1
    h2 = defaultdict(int)
    for tup in product(w2_vals, repeat=4):
        h2[sum(tup) % 81] += 1
    for t in (0.1, 0.5, 1.0):
        j1_root = sum((c / 16) * ((9 * c / 16) ** t) for c in h1.values())
        j2_root = sum((c / 256) * ((81 * c / 256) ** t) for c in h2.values())
        # Note at depth 1 ALL maps U in C reduce to x mod 9, so J_t(1) = j1_root EXACTLY!
        assert j2_root <= j1_root * j1_root + 1e-12, f"Submultiplicativity failed at t={t}"
    print(f"  PASS: Eq. (3) mod q^(m+1), eq. (4) bijections on 6 systems, doubly-stochastic chain,")
    print(f"        E[int f_2 dmu | V_test] = {float(avg_int_fm_Vtest):.4f} < K_9 = {float(K_q):.4f}, J_t submultiplicative.")


# ---------------------------------------------------------------------------
# TEST 3: §4.1 Constructive Steering & §4.2 Multi-Event Delayed Exchanges
# ---------------------------------------------------------------------------

def test_3_constructive_steering_and_delayed_exchanges():
    print("[TEST 3] §4.1 Constructive steering (q=9,11; k=q,q+1) and §4.2 multi-event delayed exchanges...")

    def run_steering_demo(sys: StructuralSystem, k: int, target_y: int, start_words=None):
        """Constructively execute §4.1 steering from root (k=q) or arbitrary history (k=q+1),
        verify bank parked at z=1, spare at z=2, Split 1, Split 2, core entry [1, q-3],
        and 10 steps of arbitrary outside lane words completed by core."""
        q = sys.q
        prec = 45
        mod = q ** prec
        words = [list(w) for w in start_words] if start_words else [[] for _ in range(k)]

        def current_state():
            n = len(words[0])
            m_need = q ** (n + 2)
            # Compute residual t = (target_y - sum W_i(0)) / u^n mod q^2
            csum = sum(sys.eval_word(w, 0, m_need)[0] for w in words) % m_need
            diff = (target_y - csum) % m_need
            assert diff % (q ** n) == 0, f"Inconsistent prefix at depth {n}"
            t_mod_q2 = ((diff // (q ** n)) * pow(sys.d_inv, n, q * q)) % (q * q)
            j = ((k + t_mod_q2) * pow(2, -1, q)) % q
            hs = []
            sigs = []
            for w in words:
                # Extract h_i and sigma_i from U_w(x) = (1 + u h_i) x + (u/2) sigma_i x^2 mod q^2
                # U_w(1) = 1 + u h_i + (u/2) sigma_i; U_w(-1) = -1 - u h_i + (u/2) sigma_i
                u_p = sys.eval_U_word(w, 1, 2)
                u_m = sys.eval_U_word(w, -1, 2)
                d_inv_q = sys.d_inv % q
                # u_p + u_m = u * sigma_i mod q^2
                s_sum = (u_p + u_m) % (q * q)
                assert s_sum % q == 0
                sig = ((s_sum // q) * d_inv_q) % q
                if sig == q - 1:
                    sig = -1
                elif sig == 1:
                    sig = 1
                else:
                    assert sig == 0 and len(w) == 0
                # (u_p - u_m)/2 = 1 + u h_i mod q^2
                lin = (((u_p - u_m) % (q * q)) * pow(2, -1, q * q)) % (q * q)
                assert (lin - 1) % q == 0
                hi = (((lin - 1) // q) * d_inv_q) % q
                hs.append(hi)
                sigs.append(sig)
            return j, hs, sigs

        def choose_fillers(fixed_map, target_j):
            """Return a valid sign column matching target_j mod q respecting fixed_map."""
            # fixed_map: dict idx -> sign in {-1, +1}
            # Also handle parked pairs if passed via fixed_map or separately
            free = [i for i in range(k) if i not in fixed_map]
            fixed_plus = sum(1 for v in fixed_map.values() if v == 1)
            for r_free in range(len(free) + 1):
                if (fixed_plus + r_free) % q == target_j:
                    col = dict(fixed_map)
                    for idx, pos in enumerate(free):
                        col[pos] = 1 if idx < r_free else -1
                    return [col[i] for i in range(k)]
            return None

        def choose_with_parked(working_map, parked_pairs, target_j):
            """working_map: idx->sign, parked_pairs: list of (a,b) kept equal."""
            used = set(working_map.keys())
            for a, b in parked_pairs:
                used.add(a)
                used.add(b)
            singletons = [i for i in range(k) if i not in used]
            # Try all sign choices for parked pairs (just 0 or 1 parked pair here)
            for p_signs in product((-1, 1), repeat=len(parked_pairs)):
                fm = dict(working_map)
                for (a, b), ps in zip(parked_pairs, p_signs):
                    fm[a] = ps
                    fm[b] = ps
                col = choose_fillers(fm, target_j)
                if col is not None:
                    return col
            return None

        def step_col(col):
            for i in range(k):
                words[i].append(col[i])

        def wait_for_I(parked_pairs):
            for _ in range(20):
                j, hs, sigs = current_state()
                if j != 0 or k >= q + 1:
                    return j, hs, sigs
                # At E (k=q, j=0): take all-plus pure step (keeps all pairs equal!)
                step_col([1] * k)
            raise RuntimeError("Failed to escape E within 20 steps")

        # Initial column so every coordinate has sigma in {+-1}
        j, hs, sigs = current_state()
        col0 = choose_fillers({}, j)
        assert col0 is not None
        step_col(col0)

        def program_pair(pair, target_z, parked_pairs):
            a, b = pair
            # First make pair equal
            j, hs, sigs = current_state()
            if sigs[a] != sigs[b]:
                col = choose_with_parked({a: 1, b: 1}, parked_pairs, j)
                if col is None:
                    col = choose_with_parked({a: -1, b: -1}, parked_pairs, j)
                assert col is not None
                step_col(col)
            # Move z by +2 (avoiding 0) until target_z
            for _ in range(q + 2):
                j, hs, sigs = wait_for_I(parked_pairs)
                assert sigs[a] == sigs[b]
                z = ((hs[a] - hs[b]) * pow(2, -1, q)) % q
                if z == target_z:
                    return
                # Choose tau in {+1, -1} so z + 2*tau != 0 mod q (use +1 unless z == q-2)
                # Walk along the cycle avoiding 0
                tau = 1 if (z + 2) % q != 0 else -1
                # Better: compute shortest path in cycle avoiding 0
                # Simple deterministic path: always step +2 if target_z is ahead before hitting 0, else -2
                pos = z
                go_plus = False
                for _ in range(q):
                    pos = (pos + 2) % q
                    if pos == 0:
                        break
                    if pos == target_z:
                        go_plus = True
                        break
                tau = 1 if go_plus else -1
                assert (z + 2 * tau) % q != 0
                sig = sigs[a]
                # Step 1: split with s_a = tau*sig, s_b = -tau*sig
                col1 = choose_with_parked({a: tau * sig, b: -tau * sig}, parked_pairs, j)
                assert col1 is not None
                step_col(col1)
                j2, hs2, sigs2 = current_state()
                o = sigs2[a]
                assert sigs2[b] == -o
                s_close = tau * o
                col2 = choose_with_parked({a: s_close, b: s_close}, parked_pairs, j2)
                if col2 is not None:
                    step_col(col2)
                else:
                    # Step 3: compare the two orientations of a further split with SAME fillers
                    assert k == q and j2 == (s_close % q)
                    col_base = choose_with_parked({a: 1, b: -1}, parked_pairs, j2)
                    assert col_base is not None
                    col_flip = list(col_base)
                    col_flip[a], col_flip[b] = -1, 1
                    chosen = None
                    for cand in (col_base, col_flip):
                        # Speculate
                        for i in range(k):
                            words[i].append(cand[i])
                        j3, _, sigs3 = current_state()
                        o3 = sigs3[a]
                        sc3 = tau * o3
                        c3 = choose_with_parked({a: sc3, b: sc3}, parked_pairs, j3)
                        for i in range(k):
                            words[i].pop()
                        if c3 is not None:
                            chosen = (cand, c3)
                            break
                    assert chosen is not None, "Both Step-3 orientations blocked!"
                    step_col(chosen[0])
                    step_col(chosen[1])
            raise RuntimeError("Failed to program pair")

        # Bank pair = (0, 1), Spare pair = (2, 3), Named outside lanes = (k-2, k-1)
        program_pair((0, 1), 1, [])
        program_pair((2, 3), 2, [(0, 1)])
        j, hs, sigs = wait_for_I([(0, 1), (2, 3)])
        assert sigs[0] == sigs[1] and ((hs[0] - hs[1]) % q) == 2
        assert sigs[2] == sigs[3] and ((hs[2] - hs[3]) % q) == 4

        # Split 1: split spare (2, 3), keep bank (0, 1) equal; pick orientation giving dist(j', 0) >= 2
        col_s1 = choose_with_parked({2: 1, 3: -1}, [(0, 1)], j)
        assert col_s1 is not None
        col_s1_alt = list(col_s1)
        col_s1_alt[2], col_s1_alt[3] = -1, 1
        best1 = None
        for cand in (col_s1, col_s1_alt):
            for i in range(k):
                words[i].append(cand[i])
            jn, _, _ = current_state()
            for i in range(k):
                words[i].pop()
            if min(jn, q - jn) >= 2:
                best1 = cand
                break
        assert best1 is not None
        step_col(best1)

        # Split 2: split bank moving to z=2 AND split spare; pick spare orientation giving 1 <= j'' <= q-1
        j, hs, sigs = current_state()
        assert 2 <= j <= q - 2
        sb = sigs[0]
        # To move bank from z=1 to z=2, set s_0 = sb, s_1 = -sb
        col_s2 = choose_fillers({0: sb, 1: -sb, 2: 1, 3: -1}, j)
        assert col_s2 is not None
        col_s2_alt = list(col_s2)
        col_s2_alt[2], col_s2_alt[3] = -1, 1
        best2 = None
        for cand in (col_s2, col_s2_alt):
            for i in range(k):
                words[i].append(cand[i])
            jn, hsn, sigsn = current_state()
            for i in range(k):
                words[i].pop()
            if 1 <= jn <= q - 1:
                assert sigsn[0] == -sigsn[1] and ((hsn[0] - hsn[1]) % q) == 4
                best2 = cand
                break
        assert best2 is not None
        step_col(best2)

        # Core = coords 0 .. q-3 (size q-2, contains bank (0,1)); Outside = coords q-2 .. k-1
        j, hs, sigs = current_state()
        assert 1 <= j <= q - 1 and sigs[0] == -sigs[1] and ((hs[0] - hs[1]) % q) == 4
        core = list(range(q - 2))
        outside = list(range(q - 2, k))
        # Choose first outside column so 1 <= j - c <= q - 3
        c_out = next(c for c in range(len(outside) + 1) if 1 <= j - c <= q - 3)
        out_first = [1 if idx < c_out else -1 for idx in range(len(outside))]

        # Now feed 10 arbitrary outside columns (starting with out_first) and verify core completes every step!
        arbitrary_outside = [out_first] + [
            [1 if ((step_i + idx) % 3 == 0) else -1 for idx in range(len(outside))]
            for step_i in range(10)
        ]
        for out_col in arbitrary_outside:
            j_cur, hs_cur, sigs_cur = current_state()
            assert sigs_cur[0] == -sigs_cur[1] and ((hs_cur[0] - hs_cur[1]) % q) == 4
            c_cur = sum(1 for v in out_col if v == 1)
            r_core = (j_cur - c_cur) % q
            assert 1 <= r_core <= q - 3, f"Core count {r_core} left [1, {q-3}]!"
            # Build both orientations of bank split inside core
            fm = {outside[idx]: out_col[idx] for idx in range(len(outside))}
            fm[0], fm[1] = 1, -1
            # Fill remaining q-4 core coords with r_core - 1 pluses
            rest_core = [i for i in core if i not in (0, 1)]
            for idx, pos in enumerate(rest_core):
                fm[pos] = 1 if idx < (r_core - 1) else -1
            col_a = [fm[i] for i in range(k)]
            col_b = list(col_a)
            col_b[0], col_b[1] = -1, 1
            # Verify at least one orientation keeps next core index in [1, q-3] for ANY next outside column!
            # Wait: check against the actual next outside column (and note next core index only depends on next outside's c!)
            # Actually, core index j_core' = (j' - c_next) mod q only shifts by +4 between col_a and col_b,
            # so for the FIXED next outside column, one of col_a, col_b lands in [1, q-3]!
            # Let's check using the next outside column in the sequence (or all-minus after the end):
            # Look ahead to next out_col
            picked = None
            idx_cur = arbitrary_outside.index(out_col)
            next_c = sum(1 for v in arbitrary_outside[idx_cur + 1] if v == 1) if idx_cur + 1 < len(arbitrary_outside) else 0
            for cand in (col_a, col_b):
                for i in range(k):
                    words[i].append(cand[i])
                jn, _, _ = current_state()
                for i in range(k):
                    words[i].pop()
                if 1 <= (jn - next_c) % q <= q - 3:
                    picked = cand
                    break
            assert picked is not None
            step_col(picked)
        return len(words[0])

    # Run steering demos across q=9 (k=9 root with E-start y=0, and I-start y=3; k=10 from non-root history)
    # and q=11 (k=11 non-Fan-Liao prime where 4B+4 > q!)
    sys9_rat = StructuralSystem(9, 10, "rational")
    sys9_asym = StructuralSystem(9, 1, "asym")
    sys11_asym = StructuralSystem(11, 3, "asym")

    d1 = run_steering_demo(sys9_rat, 9, target_y=0)           # E-start at root!
    d2 = run_steering_demo(sys9_rat, 9, target_y=295)         # I-start at root
    d3 = run_steering_demo(sys9_asym, 9, target_y=0)          # Asymmetric E-start at root
    # k = q + 1 = 10 from nontrivial simultaneous history of length 3
    hist10 = [(1, -1, 1) if i % 2 == 0 else (-1, -1, 1) for i in range(10)]
    y10_base = sum(sys9_rat.eval_word(w, 0, 9 ** 10)[0] for w in hist10) + (9 ** 3) * 17
    d4 = run_steering_demo(sys9_rat, 10, target_y=y10_base, start_words=hist10)
    d5 = run_steering_demo(sys11_asym, 11, target_y=0)        # Non-Fan-Liao prime q=11, E-start!

    # Now test §4.2 backward schedule algebra for (q, m) = (9, 1), (9, 2), (9, 3), (11, 2), (25, 2).
    # Note: the true L(r) = 3(r+1) + 2 q^r grows as a power tower of height K = m(q-1),
    # while the algebraic timing identities hold for ANY strictly positive L(r) >= 1!
    # Check both (a) arbitrary positive L_fn (e.g., L_fn(r) = 3(r+1) + 2*r^2) for full K = m(q-1),
    # and (b) exact L_fn(r) = 3(r+1) + 2*q^r for the last 2 steps (where r is still integer-sized).
    for q, m in ((9, 1), (9, 2), (9, 3), (11, 2), (25, 2)):
        L_lin = lambda r: 3 * (r + 1) + 5
        js = [j for j in range(m) for _ in range(q - 1)]
        K = len(js)
        rs = [0] * K
        rs[-1] = m + 1
        for i in range(K - 2, -1, -1):
            rs[i] = rs[i + 1] + 1 + L_lin(rs[i + 1]) + js[i] - js[i + 1]
            assert rs[i] >= rs[i + 1] + L_lin(rs[i + 1]) > rs[i + 1]
        ns = [0] * K
        ns[0] = L_lin(rs[0])
        for i in range(1, K):
            ns[i] = ns[i - 1] + 1 + L_lin(rs[i])
        N = ns[0] + rs[0] - js[0]
        for i in range(K):
            assert ns[i] + rs[i] == N + js[i]
        assert ns[-1] == N - 2, f"Expected last tuning at N-2, got {ns[-1]} vs {N}"
        # Exact L(r) = 3(r+1) + 2*q^r on the final two events (K-2, K-1)
        r_last = m + 1
        L_last = 3 * (r_last + 1) + 2 * (q ** r_last)
        r_prev = r_last + 1 + L_last + js[-2] - js[-1]
        assert r_prev >= r_last + L_last > r_last + 1

    # Constructively test a LIVE 2-event delayed exchange with ACTUAL tuning words at q=9!
    # Pick r_2 = 2 (L(2) = 3*3 + 2*9^2 = 171), j_2 = 1, j_1 = 0, so r_1 = 2 + 1 + 171 + 0 - 1 = 173?
    # Note L(173) is huge; instead test exact tuning at r_1 = 3, r_2 = 2 with compact spacing:
    # Actually test TWO REAL TUNINGS with r_2 = 1 (L(1) = 6 + 18 = 24), r_1 = 2 (L(2) = 9 + 162 = 171):
    # WAIT: we need r_1 > r_2 so earlier swap perturbs by q^{r_1} divisible by q^{r_2+1}!
    # With r_2 = 1 (precision 2), r_1 = 2 (precision 3), L(1) = 24, n_1 = L(2) = 171, n_2 = 171 + 1 + 24 = 196!
    # Check: n_1 + r_1 = 173, n_2 + r_2 = 197 -> wait, with j_1=0, j_2=24 (different digits, 173 vs 197, still tests BOTH eq.(8) AND eq.(9) AND congruence preservation!).
    # Even better: test TWO consecutive events with r_2 = 1 (L(1)=24), n_2 - n_1 = 25,
    # Wait: to have j_1 = 0 and j_2 = 1 with ACTUAL tuning words of length L(r), we need n_1 + r_1 + 1 = n_2 + r_2 = n_1 + 1 + L(r_2) + r_2 => r_1 = L(r_2) + r_2.
    # For q = 3 (just to test the EXACT full nested schedule with tiny L(r)!) AND q = 9 (with r_1=2, r_2=1):
    # At q = 3: m = 2, r_2 = 2 => L(2) = 9 + 18 = 27? Even smaller: at q = 9, test exact tuning r_1=2, r_2=1 (lengths 171 and 24, N = 173, j_1 = 0, j_2 = 24):
    # Wait: if we pad to N_end = 199 (so event 1 has n_1=171, r_1=2, n_1+r_1=173; event 2 has n_2=196, r_2=1, n_2+r_2=197; final precision mod 9^1),
    # that DIRECTLY verifies eq. (8) after an earlier exchange, eq. (9) at BOTH events for ALL 4 switch settings (0,0),(0,1),(1,0),(1,1), AND final ordered map congruence mod 9^{r_2}!
    sys_ex = StructuralSystem(9, 10, "rational")
    q = 9

    def find_tuning_word(init_w, r_val, want_slope_mod):
        """Find T^a S^(L-2a) of length L(r_val) achieving want_slope_mod (mod q^(r_val+1))."""
        prec = r_val + 1
        M = q ** prec
        R_ord = q ** (prec - 1)
        L_len = 3 * prec + 2 * R_ord
        for a in range(prec, prec + R_ord):
            blk = (1, -1) * a + (1,) * (L_len - 2 * a)
            _, sl = sys_ex.eval_word(init_w + blk, 0, M)
            if sl == want_slope_mod % M:
                return blk
        raise RuntimeError("Tuning failed")

    # Initial arbitrary distinct lane prefixes
    init1 = (1, -1, 1)
    init2 = (-1, 1, 1)
    r1, r2 = 2, 1
    u_mod = (q * pow(sys_ex.d_inv, -1, q ** 4)) % (q ** 4)
    # Segment 0: tune to slopes 1 + u^{r1} and 1 mod q^{r1+1}
    A0 = find_tuning_word(init1, r1, 1 + (u_mod ** r1))
    B0 = find_tuning_word(init2, r1, 1)
    # Segment 1: split (+, -) then tune baseline to slopes 1 + u^{r2} and 1 mod q^{r2+1}
    base1_after_s1 = init1 + A0 + (1,)
    base2_after_s1 = init2 + B0 + (-1,)
    T2_1 = find_tuning_word(base1_after_s1, r2, 1 + (u_mod ** r2))
    T2_2 = find_tuning_word(base2_after_s1, r2, 1)
    A1 = (1,) + T2_1
    B1 = (-1,) + T2_2
    # Segment 2: split (+, -) then 1-letter padding (+, -)
    A2 = (1, 1)
    B2 = (-1, -1)

    n1 = len(A0)
    n2 = n1 + len(A1)
    N_tot = n2 + len(A2)
    # Evaluate all 4 switch settings (e1, e2) in {0,1}^2
    centers = {}
    final_maps = {}
    for e1, e2 in product((0, 1), repeat=2):
        # Trace which physical lane gets which segment
        w1, w2 = init1 + A0, init2 + B0
        # Check eq. (8) at event 1 (mod q^{r1+1})
        u1_e1 = sys_ex.eval_U_word(w1, 1, r1 + 1)
        u2_e1 = sys_ex.eval_U_word(w2, 1, r1 + 1)
        assert (u1_e1 - u2_e1 - (u_mod ** r1)) % (q ** (r1 + 1)) == 0
        if e1 == 1:
            w1, w2 = w2, w1
        w1, w2 = w1 + A1, w2 + B1
        # Check eq. (8) at event 2 (mod q^{r2+1}) EVEN WHEN e1 == 1!
        for x_test in (1, -1, 4):
            u1_e2 = sys_ex.eval_U_word(w1, x_test, r2 + 1)
            u2_e2 = sys_ex.eval_U_word(w2, x_test, r2 + 1)
            assert (u1_e2 - u2_e2 - (u_mod ** r2) * x_test) % (q ** (r2 + 1)) == 0
        if e2 == 1:
            w1, w2 = w2, w1
        w1, w2 = w1 + A2, w2 + B2
        # Store total center (shifted by init length 3) mod q^(3 + n2 + r2 + 2)
        mod_c = q ** (3 + n2 + r2 + 2)
        c1, _ = sys_ex.eval_word(w1, 0, mod_c)
        c2, _ = sys_ex.eval_word(w2, 0, mod_c)
        centers[(e1, e2)] = (c1 + c2) % mod_c
        # Ordered final lane maps mod q^{r2} = mod 9 (checked at multiple x)
        final_maps[(e1, e2)] = (
            tuple(sys_ex.eval_U_word(w1, x, r2) for x in (0, 1, -1, 2)),
            tuple(sys_ex.eval_U_word(w2, x, r2) for x in (0, 1, -1, 2)),
        )

    # Check ordered final maps agree mod q^{r2} across ALL 4 switch settings!
    for key in final_maps:
        assert final_maps[key] == final_maps[(0, 0)], f"Ordered final maps drifted at {key}!"
    # Check eq. (9) for toggling event 1 (holding e2 fixed at 0 or 1):
    # Total shift in physical coords = -2 * u^{3 + n1 + r1} mod q^{3 + n1 + r1 + 1}
    for e2 in (0, 1):
        mod1 = q ** (3 + n1 + r1 + 1)
        u_m1 = (q * pow(sys_ex.d_inv, -1, mod1)) % mod1
        delta1 = (centers[(1, e2)] - centers[(0, e2)]) % mod1
        expected1 = (-2 * pow(u_m1, 3 + n1 + r1, mod1)) % mod1
        assert delta1 == expected1, f"Eq. (9) failed at event 1 (e2={e2})"
    # Check eq. (9) for toggling event 2 (holding e1 fixed at 0 or 1):
    for e1 in (0, 1):
        mod2 = q ** (3 + n2 + r2 + 1)
        u_m2 = (q * pow(sys_ex.d_inv, -1, mod2)) % mod2
        delta2 = (centers[(e1, 1)] - centers[(e1, 0)]) % mod2
        expected2 = (-2 * pow(u_m2, 3 + n2 + r2, mod2)) % mod2
        assert delta2 == expected2, f"Eq. (9) failed at event 2 (e1={e1})"

    print(f"  PASS: Constructive §4.1 steering verified on 5 cases (depths {d1},{d2},{d3},{d4},{d5});")
    print(f"        §4.2 backward schedule and live 2-event tuning/exchange eqs. (8)-(9) verified.")


# ---------------------------------------------------------------------------
# TEST 4: §5.1-5.2 Independent 70-digit Renewal Bounds & Exact 24-Shell Check
# ---------------------------------------------------------------------------

def pi_chudnovsky_decimal() -> Decimal:
    """Independent computation of pi to 70 digits via Chudnovsky series."""
    C = 426880 * Decimal(10005).sqrt()
    total = Decimal(0)
    for k in range(6):
        num = math.factorial(6 * k) * (13591409 + 545140134 * k)
        den = math.factorial(3 * k) * (math.factorial(k) ** 3) * ((-640320) ** (3 * k))
        total += Decimal(num) / Decimal(den)
    return C / total


def cos_decimal(x: Decimal) -> Decimal:
    """High-precision cosine via Taylor series on [0, pi]."""
    x2 = x * x
    term = Decimal(1)
    s = Decimal(1)
    for n in range(1, 45):
        term = -term * x2 / Decimal((2 * n - 1) * (2 * n))
        s += term
        if abs(term) < Decimal("1e-65"):
            break
    return s


def test_4_renewal_and_24_shell():
    print("[TEST 4] §5.1-5.2 Independent 70-digit renewal B_k(g_0), eqs. (10)-(13), and 24-shell rho...")
    PI = pi_chudnovsky_decimal()
    # Cross-check PI against Machin bounds
    assert abs(PI - Decimal("3.14159265358979323846264338327950288419716939937510")) < Decimal("1e-48")

    # Precompute |cos(pi * j / 81)| for j = 0..80 in 70-digit Decimal
    abs_cos_81 = [abs(cos_decimal(PI * Decimal(j) / Decimal(81))) for j in range(81)]
    abs_cos_9 = [abs_cos_81[(9 * t) % 81] for t in range(9)]

    # Test eq. (10), (11), and Q_{l,t} operator inequality directly on concrete q=9, k=9 states!
    # Including j=0 (where integer wrap (r-j)/9 takes BOTH values 0 and 1!)
    sys9 = StructuralSystem(9, 10, "rational")  # A=5, d_inv = 10 == 1 (mod 9) -> g0 = 1
    g0 = 1
    k = 9
    # Compute D(j) = 9 * 2^{-k} * sum_{r == j mod 9} C(k, r)
    D_vec = [9 * sum(math.comb(k, r) for r in range(j, k + 1, 9)) / (2 ** k) for j in range(9)]
    # Test on concrete state: h = [0,1,2,3,4,5,6,7,8], sigma = [+1,-1,...], j = 0 (wrap occurs!) and j = 4
    for test_j, test_h, test_sig, test_b in [
        (0, [0, 0, 0, 0, 0, 0, 0, 0, 0], [1] * 9, 0),
        (0, [0, 1, 2, 3, 4, 5, 6, 7, 8], [1, -1, 1, -1, 1, -1, 1, -1, 1], 5),
        (4, [1, 1, 2, 3, 5, 8, 4, 3, 7], [-1, 1, 1, -1, -1, 1, 1, -1, 1], 2),
    ]:
        # Exact TD(state) using eq. (10)
        td_exact = 0.0
        for bits in product((0, 1), repeat=k):
            r = sum(bits)
            if r % 9 != test_j:
                continue
            j_next = (test_b - sum(h * b for h, b in zip(test_h, bits)) - g0 * ((r - test_j) // 9)) % 9
            td_exact += D_vec[j_next]
        td_exact *= 9 / (2 ** k)
        # RHS of eq. (11)
        rhs11 = D_vec[test_j]
        for l in range(1, 5):
            cl = float(abs_cos_9[l])
            s_v = 0.0
            for v in range(9):
                prod_v = 1.0
                for hi in test_h:
                    ang = ((v - l * hi) % 9) * 9 - l * g0
                    prod_v *= float(abs_cos_81[ang % 81])
                s_v += prod_v
            rhs11 += 2 * (cl ** k) * s_v
        assert td_exact <= rhs11 + 1e-12, f"Eq. (11) violated: {td_exact} > {rhs11}"

        # Also directly verify eq. (10) on actual p-adic evaluation of U_i(s_i) at j=0 with r=0 vs r=9!
        if test_j == 0 and test_h == [0] * 9:
            # Take depth-1 words all (+) -> h_i = 0, sigma_i = +1
            ws = [(1,)] * 9
            # Pick target y so t_1 = 0 (j = (9+0)/2 = 0 mod 9), and check r=0 (all -) vs r=9 (all +)
            w0_sum = sum(sys9.eval_word(w, 0, 9 ** 3)[0] for w in ws)
            y_test = w0_sum  # t = 0 => j = 0 (mod 9)
            j_nexts = {}
            for sign_all in (-1, 1):
                ws_next = [w + (sign_all,) for w in ws]
                s_next = sum(sys9.eval_word(w, 0, 9 ** 3)[0] for w in ws_next)
                diff = (y_test - s_next) % (9 ** 3)
                assert diff % (9 ** 2) == 0
                t_next = ((diff // 81) * pow(sys9.d_inv, 2, 9)) % 9
                j_nexts[sign_all] = ((9 + t_next) * pow(2, -1, 9)) % 9
            # Difference between r=9 (sign +1) and r=0 (sign -1) MUST be -g0 * (9-0)/9 = -g0 = -1 (mod 9)!
            assert (j_nexts[1] - j_nexts[-1]) % 9 == (-g0) % 9, "Wrap term -g0*(r-j)/9 mismatch!"

        # Test single-step Q_{l,t} operator inequality on a concrete product F(h) = prod f(v - l*h_i)
        l_t = 2
        v_t = 3
        f_vec = [float(abs_cos_81[(9 * x - l_t * g0) % 81]) for x in range(9)]
        tf_exact = 0.0
        for bits in product((0, 1), repeat=k):
            if sum(bits) % 9 != test_j:
                continue
            p_val = 1.0
            for hi, si, bi in zip(test_h, test_sig, bits):
                s_val = 2 * bi - 1
                h_new = (hi + si * s_val) % 9
                p_val *= f_vec[(v_t - l_t * h_new) % 9]
            tf_exact += p_val
        tf_exact *= 9 / (2 ** k)
        tf_bound = 0.0
        for t_idx in range(9):
            ct = float(abs_cos_9[t_idx])
            p_val = 1.0
            for hi in test_h:
                x_i = (v_t - l_t * hi) % 9
                a = f_vec[(x_i - l_t) % 9]
                bp = f_vec[(x_i + l_t) % 9]
                q_val = 0.5 * math.sqrt((a - bp) ** 2 + 4 * ct * ct * a * bp)
                p_val *= q_val
            tf_bound += p_val
        assert tf_exact <= tf_bound + 1e-12, f"Q_{{l,t}} operator bound violated: {tf_exact} > {tf_bound}"

    # Now independently compute B_k(g0) in 70-digit Decimal for ALL 6 units g0 in {1,2,4,5,7,8}
    # PLUS shifted g0 = 10 (= 1 + 9) to verify both reflection symmetry AND mod-9 translation invariance!
    # Using exact 4-step tree evolution with NO symmetry compression on t (check t in 0..8 first at depth 2,
    # and compress t/-t after confirming exact equality of Q_{l,t} == Q_{l,9-t}).
    def Q_dec(f, t_idx, l_idx):
        ct2 = abs_cos_9[t_idx] * abs_cos_9[t_idx]
        out = []
        for x in range(9):
            a = f[(x - l_idx) % 9]
            bp = f[(x + l_idx) % 9]
            val = ((a - bp) * (a - bp) + Decimal(4) * ct2 * a * bp).sqrt() / Decimal(2)
            out.append(val)
        return out

    # Confirm Q_{l, t} == Q_{l, 9-t} to 60 digits
    f_sample = [abs_cos_81[(9 * x - 2) % 81] for x in range(9)]
    for t_idx in range(1, 5):
        q1 = Q_dec(f_sample, t_idx, 2)
        q2 = Q_dec(f_sample, 9 - t_idx, 2)
        assert max(abs(u - v) for u, v in zip(q1, q2)) < Decimal("1e-60")

    ks = (8, 9, 10, 12, 18, 22)
    reported = {
        8: (Decimal("1.931"), 24812381, 24995455),
        9: (Decimal("1.768"), 13197508, 13266993),
        10: (Decimal("1.633"), 7296585, 7350800),
        12: (Decimal("1.422"), 2434803, 2453637),
        18: (Decimal("1.090"), 136855, 138476),
        22: (Decimal("1.022"), 24237, 24528),
    }
    B_vals = {}
    for g0_val in (1, 2, 4, 5, 7, 8, 10):
        totals = {kk: Decimal(0) for kk in ks}
        for l_idx in range(1, 5):
            cl = abs_cos_9[l_idx]
            f0 = [abs_cos_81[(9 * x - l_idx * g0_val) % 81] for x in range(9)]

            def dfs(f_cur, weight, depth):
                if depth == 0:
                    for kk in ks:
                        totals[kk] += Decimal(weight) * (cl ** kk) * sum(v ** kk for v in f_cur)
                    return
                for t_idx in range(5):
                    w_mul = 1 if t_idx == 0 else 2
                    dfs(Q_dec(f_cur, t_idx, l_idx), weight * w_mul, depth - 1)

            dfs(f0, 2, 4)
        B_vals[g0_val] = totals

    # Verify reflection symmetry B_k(g0) == B_k(9 - g0) and translation invariance B_k(10) == B_k(1)
    for kk in ks:
        for g0_val in (1, 2, 4):
            assert abs(B_vals[g0_val][kk] - B_vals[9 - g0_val][kk]) < Decimal("1e-55")
        assert abs(B_vals[1][kk] - B_vals[10][kk]) < Decimal("1e-55")

    # Compare 70-digit exact max B_k against report.md §5.1 table!
    print("  k | 70-digit max B_k | report ceil(1e6 B) | report floor(1e6 cap)")
    for kk in ks:
        true_max = max(B_vals[g][kk] for g in (1, 2, 4, 5, 7, 8))
        lam, rep_B_1e6, rep_cap_1e6 = reported[kk]
        true_cap = (lam - Decimal(1)) * (lam ** 5)
        true_B_ceil = int((true_max * Decimal(10 ** 6)).to_integral_value(rounding="ROUND_CEILING"))
        true_cap_floor = int((true_cap * Decimal(10 ** 6)).to_integral_value(rounding="ROUND_FLOOR"))
        # report's upper enclosure must be >= true_max (and match closely)
        assert Decimal(rep_B_1e6) >= true_max * Decimal(10 ** 6)
        assert rep_B_1e6 == true_B_ceil, f"Table B_k mismatch at k={kk}: {rep_B_1e6} vs {true_B_ceil}"
        assert rep_cap_1e6 == true_cap_floor, f"Table cap mismatch at k={kk}: {rep_cap_1e6} vs {true_cap_floor}"
        assert true_max < true_cap
        print(f" {kk:2d} | {true_max:16.8f} | {rep_B_1e6:18d} | {rep_cap_1e6:21d}")

    # Verify exact rational rho for 24-shell contraction (eq. (13))
    # Also confirm C_4 = (1/9) sum cos^4(pi j / 9) = 3/8 to 60 digits
    c4_dec = sum(c ** 4 for c in abs_cos_9) / Decimal(9)
    assert abs(c4_dec - Decimal(3) / Decimal(8)) < Decimal("1e-60")
    rho_exact = Fraction(3, 8) * (Fraction(1422, 1000) ** 2) * (Fraction(1022, 1000) ** 12)
    assert rho_exact == Fraction(
        480741105469095117460133422020254587923,
        488281250000000000000000000000000000000,
    )
    assert rho_exact < 1

    # Verify stabilizer size <= 3 on exact shell S_m = {h mod 9^m : 9 nmid h} for m = 1, 2, 3
    for m_s in (1, 2, 3):
        mod_s = 9 ** m_s
        units = [u for u in range(mod_s) if u % 3 != 0]
        max_stab = 0
        for h in range(mod_s):
            if h % 9 == 0:
                continue
            stab = sum(1 for u in units if (u * h) % mod_s == h)
            max_stab = max(max_stab, stab)
        assert max_stab == 3, f"Expected max stabilizer 3, got {max_stab}"

    # Verify exact shell difference identity on a toy 4-variable signed moment at q=9, N=1, m=1
    # Check sum_{h mod 81, 9 nmid h} |mu_2(h)|^4 == 9^1 * E_P[I_1(P) * sum_{h mod 9, h!=0} e(...) prod suffix]
    vals2 = [sys9.eval_word(w, 0, 81)[0] for w in product((-1, 1), repeat=2)]
    # Direct Fourier sum of 4th powers at depth 2 minus depth 1
    import cmath
    def hat_mu(vals, mod, h):
        return sum(cmath.exp(2j * math.pi * h * x / mod) for x in vals) / len(vals)
    shell_direct = sum(abs(hat_mu(vals2, 81, h)) ** 4 for h in range(81) if h % 9 != 0)
    # Via signed match difference: 81 * Pr(mod 81) - 9 * Pr(mod 9)
    hist_diff2 = defaultdict(int)
    for a, b in product(vals2, repeat=2):
        hist_diff2[(a - b) % 81] += 1
    pr_81 = sum(c * c for c in hist_diff2.values()) / (len(vals2) ** 4)
    hist_diff1 = defaultdict(int)
    for a, b in product(vals2, repeat=2):
        hist_diff1[(a - b) % 9] += 1
    pr_9 = sum(c * c for c in hist_diff1.values()) / (len(vals2) ** 4)
    shell_match = 81 * pr_81 - 9 * pr_9
    assert abs(shell_direct - shell_match) < 1e-10
    print(f"  PASS: All 6 table rows match to 10^-6, rho = {float(rho_exact):.8f} < 1, stabilizer = 3, shell identity exact.")


# ---------------------------------------------------------------------------
# TEST 5: §6 Reflection eq. (16) (including y=0 check!) & Finite-Lookahead Obstruction
# ---------------------------------------------------------------------------

def test_5_eq16_and_lookahead():
    print("[TEST 5] §6 Eq. (16) reflection identity (and y=0 strengthening) & finite-lookahead obstruction...")
    # Test symmetric rational family at q=9 for all 5 Fan-Liao A values
    for A in (2, 5, 8, 14, 23):
        sys = StructuralSystem(9, 2 * A, "rational")
        M = 9 ** 6
        for w in [
            (1,),
            (1, -1, 1, 1, -1),
            (-1, -1, 1, -1, 1, 1),
        ]:
            neg_w = tuple(-s for s in w)
            # Check prefix centers sum to 0 for (w^5, (-w)^5)!
            c_w, _ = sys.eval_word(w, 0, M)
            c_nw, _ = sys.eval_word(neg_w, 0, M)
            assert (c_w + c_nw) % M == 0, "Prefix centers did not cancel to 0!"
            assert (5 * c_w + 5 * c_nw) % M == 0
            # Check U_{-w}(x) == -U_w(-x) mod 9^4
            for x in (0, 1, -1, 5, 17):
                u_nw = sys.eval_U_word(neg_w, x, 4)
                u_w_neg = (-sys.eval_U_word(w, -x, 4)) % (9 ** 4)
                assert u_nw == u_w_neg, "U_{-W}(x) != -U_W(-x)!"

    # Check finite-lookahead delays reported in §6
    expected_delays = {
        9: (2, 3, 3),
        25: (5, 5, 6),
        49: (8, 9, 9),
    }
    for q, exp_tup in expected_delays.items():
        got = []
        for k in (q - 1, q, q + 1):
            ws = [sum(math.comb(k, r) for r in range(j, k + 1, q)) for j in range(q)]
            assert min(ws) > 0 and sum(ws) == (1 << k)
            r = 1
            while (q ** r) <= max(ws):
                r += 1
            # Verify beta_k^r * W is NEVER an integer for any W in ws
            for w in ws:
                assert (w * (1 << (k * r))) % (q ** r) != 0
            got.append(r)
        assert tuple(got) == exp_tup, f"Delay mismatch at q={q}: {got} vs {exp_tup}"
    print("  PASS: Eq. (16) U_{-W}(x) = -U_W(-x) & y=0 verified for all 5 A; lookahead delays match (2,3,3),(5,5,6),(8,9,9).")


# ---------------------------------------------------------------------------
# TEST 6: §7 Independent Depth-6 Verification (Multiset Tree DP + Original w_s + NTT)
# ---------------------------------------------------------------------------

def multiset_depth6_lifts(branch_fn, q: int, target_y5: int):
    """Completely independent depth 0->5->6 multiset tree DP.
    branch_fn(s, x, mod) -> b_s(x) mod mod.
    Enumerates EVERY compatible depth-5 unordered 9-tuple summing to target_y5 mod q^5,
    weighted by exact multinomial counts, then extends all 2^9 children to depth 6!
    """
    k = 9
    N5 = q ** 5
    N6 = q ** 6
    # Precompute all 64 depth-6 word values mod N6, grouped by depth-0..5 prefixes
    # Represent a word of length d by integer bitmask 0..(2^d - 1)
    # Build tree of word values mod q^(d+1) for d=1..6
    word_vals_d = {}  # (d, w_tuple) -> W(0) mod N6
    for d in range(1, 7):
        for w in product((-1, 1), repeat=d):
            x = 0
            for s in reversed(w):
                x = branch_fn(s, x, N6)
            word_vals_d[(d, w)] = x

    # Tree DP: state at depth d is (sorted tuple of 9 words of length d) -> exact ordered count
    # At depth 0: 9 empty words, count 1
    states = {((),) * k: 1}
    for d in range(1, 6):
        mod_d = q ** d
        tgt_d = target_y5 % mod_d
        next_states = defaultdict(int)
        for ms, ordered_cnt in states.items():
            # Group identical words in multiset ms
            groups = []
            i = 0
            while i < k:
                j = i
                while j < k and ms[j] == ms[i]:
                    j += 1
                groups.append((ms[i], j - i))
                i = j
            # Choose how many of each group take +1 vs -1
            ranges = [range(cnt + 1) for _, cnt in groups]
            for choices in product(*ranges):
                # Check sum mod q^d
                tot = 0
                ways = 1
                new_words = []
                for (w_prev, cnt), n_plus in zip(groups, choices):
                    n_minus = cnt - n_plus
                    ways *= math.comb(cnt, n_plus)
                    if n_plus:
                        wp = w_prev + (1,)
                        tot += n_plus * word_vals_d[(d, wp)]
                        new_words.extend([wp] * n_plus)
                    if n_minus:
                        wm = w_prev + (-1,)
                        tot += n_minus * word_vals_d[(d, wm)]
                        new_words.extend([wm] * n_minus)
                if (tot - tgt_d) % mod_d == 0:
                    new_words.sort()
                    next_states[tuple(new_words)] += ordered_cnt * ways
        states = next_states

    n5_count = sum(states.values())
    # Now extend every depth-5 compatible multiset one step to depth 6!
    lifts = [0] * q
    for ms, ordered_cnt in states.items():
        groups = []
        i = 0
        while i < k:
            j = i
            while j < k and ms[j] == ms[i]:
                j += 1
            groups.append((ms[i], j - i))
            i = j
        ranges = [range(cnt + 1) for _, cnt in groups]
        for choices in product(*ranges):
            tot = 0
            ways = 1
            for (w_prev, cnt), n_plus in zip(groups, choices):
                n_minus = cnt - n_plus
                ways *= math.comb(cnt, n_plus)
                if n_plus:
                    tot += n_plus * word_vals_d[(6, w_prev + (1,))]
                if n_minus:
                    tot += n_minus * word_vals_d[(6, w_prev + (-1,))]
            diff = (tot - target_y5) % N6
            assert diff % N5 == 0
            lifts[diff // N5] += ordered_cnt * ways
    assert sum(lifts) == 512 * n5_count
    return n5_count, sorted(lifts)


def test_6_depth6_independent():
    print("[TEST 6] §7 Independent depth-6 verification via multiset tree DP (all 6 systems + original w_s)...")
    # Table from R8-A report.md §7
    table = [
        (2, 14832, 28980, 697680, 949140),
        (5, 9255, 1530, 469908, 572058),
        (8, 29556, 8903, 1099368, 2279844),
        (14, 17604, 2923, 867492, 1148436),
        (23, 8208, 16045, 428868, 501552),
        (None, 5016, 54747, 142902, 418176),
    ]
    for A, exp_n5, y5, exp_lo, exp_hi in table:
        if A is not None:
            sys = StructuralSystem(9, 2 * A, "rational")
        else:
            sys = StructuralSystem(9, 1, "asym", {1: [1], -1: [2]})
        bfn = lambda s, x, mod, _sys=sys: _sys.step(s, x, mod)[0]
        n5, slifts = multiset_depth6_lifts(bfn, 9, y5)
        assert n5 == exp_n5, f"N5 mismatch at A={A}: {n5} vs {exp_n5}"
        assert slifts[0] == exp_lo and slifts[-1] == exp_hi, f"Lift extremes mismatch at A={A}"
        print(f"  A={str(A):4s}: N5={n5:5d}, lifts in [{slifts[0]}, {slifts[-1]}] -> EXACT MATCH")

    # Cross-check C-conjugation at A=5 directly in ORIGINAL R7-A w_s coordinates!
    # In R7-A: a = A/9 = 5/9, w_s(z) = (z + s*sqrt(z^2 + 4*a*(a-1))) / (2*a)
    # Wait: in R7-A scaling, K = c^{-1} J with c = 1/sqrt(1-a), then C^2 = 1 - 1/a = (A - 9)/A.
    # Let's verify C*b_s(x) = w_s(C*x) where w_s(z) = (z + s*sqrt(z^2 + 4*A*(A-9)/81)) / (2*A/9)?
    # Check: z = C*x. With A=5, a=5/9: 1 - 1/a = 1 - 9/5 = -4/5.
    # Wait: C^2 = 1 - 1/a = (A-9)/A? Let's check R7-A line 64!
    # In R7-A: w_s(z) = u*z + s*sqrt(u^2*z^2 + C^2) where u = 9/(2A) and C^2 = 1 - 9/A!
    # Let's check: w_s(C*x) = u*C*x + s*sqrt(u^2*C^2*x^2 + C^2) = C * (u*x + s*sqrt(1 + u^2*x^2)) = C * b_s(x)!
    # Check C^2 = 1 - 9/A mod 9^6 at A = 5: 1 - 9/5 == 1 - 9 * inv(5) == 1 (mod 9)!
    A = 5
    N6 = 9 ** 6
    invA = pow(A, -1, N6)
    C2 = (1 - 9 * invA) % N6
    assert C2 % 9 == 1
    C = sqrt_1_plus_mod((C2 - 1) % N6, N6)
    assert (C * C - C2) % N6 == 0 and C % 9 == 1
    # Original w_s(z) = u*z + s*sqrt(C^2 + u^2*z^2)
    u_val = (9 * pow(2 * A, -1, N6)) % N6

    def w_orig(s, z, mod):
        uz = (u_val * z) % mod
        rad = sqrt_1_plus_mod((C2 - 1 + uz * uz) % mod, mod)
        return (uz + s * rad) % mod

    y5_orig = (C * 1530) % (9 ** 5)
    # Check if y5_orig (or -y5_orig) matches R7-A table's minimizing y=23481 for A=5!
    assert min(y5_orig, (9 ** 5) - y5_orig) == 23481, f"C-conjugation mismatch: {y5_orig}"
    n5_orig, slifts_orig = multiset_depth6_lifts(w_orig, 9, 23481)
    assert n5_orig == 9255 and slifts_orig[0] == 469908 and slifts_orig[-1] == 572058
    print(f"  C-conjugation cross-check at A=5: C*1530 mod 9^5 = {y5_orig} (exact match to R7-A's 23481!),")
    print(f"    original w_s depth-6 lifts match [{slifts_orig[0]}, {slifts_orig[-1]}] IDENTICALLY!")


if __name__ == "__main__":
    test_1_scope_and_steering_inequalities()
    test_2_rotation_mixing_and_entropy()
    test_3_constructive_steering_and_delayed_exchanges()
    test_4_renewal_and_24_shell()
    test_5_eq16_and_lookahead()
    test_6_depth6_independent()
    print("[R8-RT-A INDEPENDENT VERIFICATION] ALL TESTS PASSED")
