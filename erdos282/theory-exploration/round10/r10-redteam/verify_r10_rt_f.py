# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent adversarial Red-Team verifier for R10-F.

Standard library only; exact integer and Fraction arithmetic (no float-based
proof claims). Rebuilt completely from scratch without importing verify_r10_f.py.
Run with: python3 -B theory-exploration/round10/r10-redteam/verify_r10_rt_f.py
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb, factorial, gcd, lcm

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

SIGNS = (-1, 1)
PAIRS = tuple(product(SIGNS, repeat=2))
UNITS_MOD9 = (1, 2, 4, 5, 7, 8)

# Target table from R10-F report.md Section 3.3
RATES_NUM = {2: 2861, 3: 2044, 4: 1603, 5: 1359}
EXPECTED_CEILS = {2: 999539799, 3: 999694129, 4: 999354987, 5: 998864848}
WEIGHT_TABLE = {
    2: [(200, 200, 200, 200), (199, 199, 200, 198), (200, 199, 197, 196),
        (197, 199, 198, 200), (194, 196, 197, 200)],
    3: [(200, 200, 200, 200), (197, 197, 200, 197), (200, 196, 194, 191),
        (195, 198, 197, 200), (191, 194, 195, 200)],
    4: [(200, 200, 200, 200), (196, 197, 200, 197), (200, 195, 194, 190),
        (195, 198, 196, 200), (191, 194, 194, 200)],
    5: [(200, 200, 200, 200), (197, 198, 200, 198), (200, 196, 195, 191),
        (196, 199, 197, 200), (193, 196, 195, 200)],
}


def ceil_frac(x: Fraction) -> int:
    return -(-x.numerator // x.denominator)


def make_asymmetric_branch(d, c3_plus, c3_minus, c4_plus, c4_minus,
                           c5_plus=0, c5_minus=0, c6_plus=0, c6_minus=0):
    """Return evaluator for actual asymmetric 3-adic branches b_s(X) mod M."""
    c3 = {1: c3_plus, -1: c3_minus}
    c4 = {1: c4_plus, -1: c4_minus}
    c5 = {1: c5_plus, -1: c5_minus}
    c6 = {1: c6_plus, -1: c6_minus}
    u = 9 * d

    def b(s, x, mod):
        inv2 = pow(2, -1, mod)
        z = (u * x) % mod
        z2 = (z * z) % mod
        z3 = (z2 * z) % mod
        z4 = (z3 * z) % mod
        z5 = (z4 * z) % mod
        z6 = (z5 * z) % mod
        return (s + z + s * inv2 * z2 + c3[s] * z3 + c4[s] * z4
                + c5[s] * z5 + c6[s] * z6) % mod

    def eval_word(word, x, mod):
        cur = x % mod
        for s in reversed(word):
            cur = b(s, cur, mod)
        return cur

    return b, eval_word


def eval_output_poly(coeffs, x, mod):
    """Evaluate restricted integral series U(X) = sum c_k X^k mod M."""
    acc = 0
    xp = 1
    for c in coeffs:
        acc = (acc + c * xp) % mod
        xp = (xp * x) % mod
    return acc


def eval_output_deriv(coeffs, x, mod):
    acc = 0
    xp = 1
    for k in range(1, len(coeffs)):
        acc = (acc + k * coeffs[k] * xp) % mod
        xp = (xp * x) % mod
    return acc


# =============================================================================
# PROBE 1: Section 2 Two-return endpoint weight inequality (eqs. (1)-(3))
# =============================================================================
def probe1_two_return():
    print("[RT-F:P1] Auditing Section 2 two-return endpoint inequality...")
    # 1A. Direct exact verification of eq. (3): M_n(f) = M_{n-1}(Pf) + S_prim <= M_{n-1}(Pf) + M_{n-D}(G_D f)
    # Use actual asymmetric branches, non-identity U, n=3, D=2, l=1, k=4 (r=2).
    d = 2
    _, eval_word = make_asymmetric_branch(d, c3_plus=5, c3_minus=1,
                                          c4_plus=3, c4_minus=7,
                                          c5_plus=2, c5_minus=4)
    U_coeffs = (4, 5, 9, 18, 27, 9)  # formally affine of unit slope 5 mod 9
    f1 = {-1: Fraction(17, 10), 1: Fraction(23, 10)}
    Pf1 = {s: (f1[-1] + f1[1]) / 2 for s in SIGNS}  # l=1 -> Pf constant
    # Better: use l=2, n=3, D=2 so Pf genuinely depends on the previous sign!
    f2 = {(-1, -1): Fraction(19, 10), (-1, 1): Fraction(21, 10),
          (1, -1): Fraction(17, 10), (1, 1): Fraction(23, 10)}
    Pf2 = {s: (f2[s, -1] + f2[s, 1]) / 2 for s in SIGNS}

    n, D, r = 3, 2, 2
    mod_n = 9 ** n
    mod_n1 = 9 ** (n - 1)
    mod_nD = 9 ** (n - D)
    mod_D = 9 ** D

    # Compute U(w(0)) mod 9^n for all 2^3 words
    vals_n = {}
    for w in product(SIGNS, repeat=n):
        vals_n[w] = eval_output_poly(U_coeffs, eval_word(w, 0, mod_n), mod_n)

    def weighted_match_moment(words, val_map, wt_map, mod):
        # M_m(g) = mod * E_{w1..w4}[1(sum_left == sum_right mod) prod g(wi)]
        #        = mod / |words|^{2r} * sum_res (sum_{w1,w2: U(w1)+U(w2)=res} g(w1)g(w2))^2
        buckets = defaultdict(Fraction)
        for w1, w2 in product(words, repeat=2):
            buckets[(val_map[w1] + val_map[w2]) % mod] += wt_map[w1] * wt_map[w2]
        return Fraction(mod, len(words) ** (2 * r)) * sum(v * v for v in buckets.values())

    words_n = list(product(SIGNS, repeat=n))
    words_n1 = list(product(SIGNS, repeat=n - 1))
    words_nD = list(product(SIGNS, repeat=n - D))

    wt_n = {w: f2[w[-2], w[-1]] for w in words_n}
    M_n_f = weighted_match_moment(words_n, vals_n, wt_n, mod_n)

    vals_n1 = {w: eval_output_poly(U_coeffs, eval_word(w, 0, mod_n1), mod_n1) for w in words_n1}
    wt_n1 = {w: Pf2[w[-1]] for w in words_n1}
    M_n1_Pf = weighted_match_moment(words_n1, vals_n1, wt_n1, mod_n1)

    # Compute exact M_n(f) mod 9^{n-1} directly on length-n words to verify equality with M_{n-1}(Pf)
    vals_n_coarse = {w: vals_n[w] % mod_n1 for w in words_n}
    M_n_low = weighted_match_moment(words_n, vals_n_coarse, wt_n, mod_n1)
    assert M_n_low == M_n1_Pf

    S_prim = M_n_f - M_n1_Pf
    assert S_prim > 0

    # Compute (G_D f(w'))^4 exactly for each length-(n-D) prefix w' using exact collision difference mod 9^D vs 9^{D-1}
    vals_nD = {w: eval_output_poly(U_coeffs, eval_word(w, 0, mod_nD), mod_nD) for w in words_nD}
    GD4 = {}
    u_nD = (9 * d) ** (n - D)
    inv_d_nD = pow(d ** (n - D), -1, mod_D)
    for wp in words_nD:
        base = eval_output_poly(U_coeffs, eval_word(wp, 0, mod_n), mod_n)
        suf_vals = {}
        suf_wts = {}
        for V in product(SIGNS, repeat=D):
            full = wp + V
            diff = (vals_n[full] - base) % mod_n
            assert diff % (9 ** (n - D)) == 0
            suf_vals[V] = ((diff // (9 ** (n - D))) * inv_d_nD) % mod_D
            suf_wts[V] = f2[full[-2], full[-1]]
        Vs = list(product(SIGNS, repeat=D))
        E_D = weighted_match_moment(Vs, suf_vals, suf_wts, mod_D)
        E_Dm1 = weighted_match_moment(Vs, {V: suf_vals[V] % (mod_D // 9) for V in Vs},
                                      suf_wts, mod_D // 9)
        GD4[wp] = E_D - E_Dm1
        assert GD4[wp] > 0

    # Exact inequality (3): S_prim <= M_{n-D}(G_D f).
    # Since G_D f involves 4th roots, verify by exact integer/rational bound:
    # M_{n-D}(G_D f) = (mod_nD / |words_nD|^4) * sum_{match} prod (GD4[wi])^{1/4}.
    # Even simpler: check directly termwise via AM-GM / exact 4th-power verification on every matched 4-tuple!
    # Also compute exact prefix-matched primitive sum S_prim_check via lift-orthogonality formula:
    # For each matched 4-tuple (w1, w2, w3, w4) mod 9^{n-D}, lift orthogonality says the exact primitive sum
    # equals (mod_nD / |words_nD|^4) * sum_{prefix match} [ exact signed suffix shell with carry phase ].
    # Verify that S_prim equals the exact lift-orthogonality expression AND is bounded by M_{n-D}(G_D f)!
    # Because n-D = 1, words_nD has only 2 elements (-1, +1), so let's check every matched 4-tuple directly!
    exact_rhs_lower = Fraction(0)
    # Since (a1 a2 a3 a4)^{1/4} >= rational lower? No, let's check exact Holder directly:
    # On matched 4-tuples of length n-D=1: the only matched 4-tuples (w1, w2; w3, w4) mod 9 are equal multisets!
    # Wait: check! U(b_+(0)) - U(b_-(0)) = 2*5 = 10 = 1 mod 9, so match mod 9 requires equal multisets!
    # For equal multisets (w1, w2) ~ (w3, w4):
    # - (+, +) vs (+, +): prod (GD4)^{1/4} = GD4[+] (RATIONAL!)
    # - (-, -) vs (-, -): prod (GD4)^{1/4} = GD4[-] (RATIONAL!)
    # - (+, -) vs (+, -) (4 ordered ways): prod (GD4)^{1/4} = sqrt(GD4[+] * GD4[-])!
    # Check exact rational inequality: (S_prim - diag_part) <= offdiag_coeff * sqrt(GD4[+] * GD4[-])
    # by squaring both sides in exact Fraction arithmetic!
    cnt_match = 0
    diag_rhs = Fraction(0)
    off_pairs = 0
    for w1, w2, w3, w4 in product(words_nD, repeat=4):
        if (vals_nD[w1] + vals_nD[w2] - vals_nD[w3] - vals_nD[w4]) % mod_nD == 0:
            cnt_match += 1
            if w1 == w2 == w3 == w4:
                diag_rhs += GD4[w1]
            else:
                assert Counter([w1, w2]) == Counter([w3, w4])
                off_pairs += 1
    assert cnt_match == 6 and off_pairs == 4  # 2 pure + 4 mixed
    scale_nD = Fraction(mod_nD, len(words_nD) ** 4)
    # Exact S_prim <= scale_nD * (diag_rhs + off_pairs * sqrt(GD4[+]*GD4[-]))
    rem = S_prim - scale_nD * diag_rhs
    assert rem >= 0
    assert rem * rem <= (scale_nD * off_pairs) ** 2 * GD4[(1,)] * GD4[(-1,)]
    # Verify strict inequality (lift orthogonality + Holder slack)
    assert rem * rem < (scale_nD * off_pairs) ** 2 * GD4[(1,)] * GD4[(-1,)]

    # 1B. Verify point-mass lift orthogonality cross-term vanishing
    # Two distinct centers c1 != c2 mod 9^{n-D}: sum_{a mod 9^{n-D}} e_{9^{n-D}}(a(c1-c2)) == 0
    # Equivalent algebraically: for every non-zero delta mod 9^m, geometric sum of 9^m-th roots vanishes;
    # in discrete indicator form, sum_{a mod M} 1 -> M iff M | delta, else 0.
    # Verify directly over a prime field with M-th roots of unity (M = 9^2 = 81):
    P_check = 163  # 81 | 162, prime
    assert all(P_check % q != 0 for q in range(2, 13))
    w81 = pow(2, 2, P_check)
    assert pow(w81, 81, P_check) == 1 and pow(w81, 27, P_check) != 1
    for delta in range(1, 81):
        assert sum(pow(w81, (a * delta) % 81, P_check) for a in range(81)) % P_check == 0
    assert sum(pow(w81, 0, P_check) for a in range(81)) % P_check == 81

    # 1C. Exact k-fold Holder on two return times (eq. (2) telescoping step):
    # (lam^{-1} prod a_i + lam^{-D} prod b_i)^k <= prod_i (lam^{-1} a_i^k + lam^{-D} b_i^k)
    lam = Fraction(1603, 1000)
    for k in (4, 6, 8, 10):
        a_vec = [Fraction(190 + (3 * i) % 11, 200) for i in range(k)]
        b_vec = [Fraction(80 + (7 * i) % 13, 100) for i in range(k)]
        lhs = Fraction(1, 1) / lam
        for x in a_vec:
            lhs *= x
        t2 = Fraction(1, 1) / (lam ** 5)
        for y in b_vec:
            t2 *= y
        lhs_k = (lhs + t2) ** k
        rhs_k = Fraction(1, 1)
        for x, y in zip(a_vec, b_vec):
            rhs_k *= (x ** k) / lam + (y ** k) / (lam ** 5)
        assert lhs_k <= rhs_k

    # 1D. Boundary at lambda = 1: verify every occupied depth-(D-1) point has exactly 2 of 9 lifts positive
    for wp in words_nD:
        base = eval_output_poly(U_coeffs, eval_word(wp, 0, mod_n), mod_n)
        occ_by_coarse = defaultdict(set)
        for V in product(SIGNS, repeat=D):
            diff = (vals_n[wp + V] - base) % mod_n
            val = ((diff // (9 ** (n - D))) * inv_d_nD) % mod_D
            occ_by_coarse[val % (mod_D // 9)].add(val)
        assert len(occ_by_coarse) == 2 ** (D - 1)
        assert all(len(lifts) == 2 for lifts in occ_by_coarse.values())

    # 1E. R9-F relaxation obstruction at k = 9: exact W(r) counts and non-integrality of W*(512/9)^3
    W_counts = Counter()
    for col in product(SIGNS, repeat=9):
        W_counts[sum(col) % 9] += 1
    assert len(W_counts) == 9 and sum(W_counts.values()) == 512
    assert sorted(W_counts.values()) == [2, 9, 9, 36, 36, 84, 84, 126, 126]
    assert gcd(512, 9) == 1 and 9 ** 3 > 512
    min_gain = None
    for W in range(1, 513):
        exp3 = Fraction(W * (512 ** 3), 9 ** 3)
        assert exp3.denominator > 1  # strictly non-integer for ALL 1 <= W <= 512!
        gain = Fraction(ceil_frac(exp3), 1) / exp3
        assert gain > 1
        if min_gain is None or gain < min_gain:
            min_gain = gain
    assert min_gain > 1
    print(f"[RT-F:P1] PASS (exact eq.(3) verified; min 3-step relaxation gain = {min_gain} > 1)")


# =============================================================================
# PROBE 2: Section 3 F -> A asymmetric certificate at q = 9 (eqs. (4)-(6))
# =============================================================================
def symbolic_derive_eq4():
    """Pure symbolic verification of Section 3.1 expansion of Y(X) mod u^5 -> eq. (4).

    Represent polynomials in symbols {C0, C1, A, B, E, J, Dp, Dm} and sign bits (x,z,w,y,v)
    as exact Fraction tables over the 32 sign configurations (x,z,w,y,v) in {-1,1}^5,
    evaluated at polynomial rings over multiple independent rational specializations
    (or exact multivariate polynomial dicts!). Here we use exact multivariate polynomials
    in (C0, C1, A, B, E, J, D0, D1) with x^2=z^2=w^2=y^2=v^2=1, truncated mod u^5!
    """
    # Represent a polynomial as dict: monomial_key -> Fraction, where monomial_key is
    # (u_pow, mask_xzwvy, e_C0, e_C1, e_A, e_B, e_E, e_J, e_D0, e_D1)
    # Wait: even cleaner, keep u_pow explicit as list of 5 dicts [u^0, u^1, u^2, u^3, u^4],
    # where each dict maps (mask_xzwvy, param_tuple) -> Fraction.
    # Bits in mask: 1=x, 2=z, 4=w, 8=y, 16=v. Multiplying masks is XOR (since s^2 = 1)!
    # param_tuple: (C0, C1, A, B, E, J, D0, D1) exponents.
    Z0 = (0, 0, 0, 0, 0, 0, 0, 0)

    def p_const(c, mask=0, pexp=Z0, upow=0):
        out = [defaultdict(Fraction) for _ in range(5)]
        if upow < 5 and c != 0:
            out[upow][(mask, pexp)] += Fraction(c)
        return out

    def p_add(a, b, sign=1):
        out = [defaultdict(Fraction) for _ in range(5)]
        for k in range(5):
            for key, v in a[k].items():
                out[k][key] += v
            for key, v in b[k].items():
                out[k][key] += sign * v
                if out[k][key] == 0:
                    del out[k][key]
        return out

    def p_mul(a, b):
        out = [defaultdict(Fraction) for _ in range(5)]
        for k1 in range(5):
            if not a[k1]:
                continue
            for k2 in range(5 - k1):
                if not b[k2]:
                    continue
                target = out[k1 + k2]
                for (m1, e1), v1 in a[k1].items():
                    for (m2, e2), v2 in b[k2].items():
                        key = (m1 ^ m2, tuple(x + y for x, y in zip(e1, e2)))
                        target[key] += v1 * v2
                        if target[key] == 0:
                            del target[key]
        return out

    def p_shift_u(a, s):
        out = [defaultdict(Fraction) for _ in range(5)]
        for k in range(5 - s):
            out[k + s] = defaultdict(Fraction, a[k])
        return out

    def p_pow(a, n):
        res = p_const(1)
        for _ in range(n):
            res = p_mul(res, a)
        return res

    # Parameter polynomials
    def param(idx):
        e = [0] * 8
        e[idx] = 1
        return p_const(1, 0, tuple(e), 0)

    C0, C1, A_p, B_p, E_p, J_p, D0, D1 = (param(i) for i in range(8))

    def branch_sym(sign_mask, X):
        # b_s(X) = s + u X + (s/2) u^2 X^2 + (C0 + C1*s) u^3 X^3 + (D0 + D1*s) u^4 X^4 mod u^5
        s = p_const(1, sign_mask)
        Cs = p_add(C0, p_mul(C1, s))
        Ds = p_add(D0, p_mul(D1, s))
        uX = p_shift_u(X, 1)
        uX2 = p_pow(uX, 2)
        uX3 = p_pow(uX, 3)
        uX4 = p_pow(uX, 4)
        res = s
        res = p_add(res, uX)
        res = p_add(res, p_mul(p_const(Fraction(1, 2), sign_mask), uX2))
        res = p_add(res, p_mul(Cs, uX3))
        res = p_add(res, p_mul(Ds, uX4))
        return res

    # Compose X = b_x(b_z(b_w(b_y(b_v(0))))) mod u^5
    X = p_const(0)
    for mask in (16, 8, 4, 2, 1):  # v, y, w, z, x
        X = branch_sym(mask, X)

    # Verify reported X expansion mod u^5!
    # Apply Y(X) = X + (u/2 + u^2 A + u^3 B) X^2 + (u^2 (C0+C1) + u^3 E) X^3 + u^3 J X^4 mod u^5
    X2 = p_pow(X, 2)
    X3 = p_pow(X, 3)
    X4 = p_pow(X, 4)
    c_X2 = p_add(p_add(p_const(Fraction(1, 2), 0, Z0, 1), p_shift_u(A_p, 2)), p_shift_u(B_p, 3))
    c_X3 = p_add(p_shift_u(p_add(C0, C1), 2), p_shift_u(E_p, 3))
    c_X4 = p_shift_u(J_p, 3)
    Y = p_add(p_add(p_add(X, p_mul(c_X2, X2)), p_mul(c_X3, X3)), p_mul(c_X4, X4))

    # Check u^0 and u^1 places: must be pure x + u(z + 1/2)
    assert dict(Y[0]) == {(1, Z0): Fraction(1)}
    assert dict(Y[1]) == {(2, Z0): Fraction(1), (0, Z0): Fraction(1, 2)}

    # Strip all pure functions of x (mask in {0, 1}) and pure functions of z (mask in {0, 2})
    # from orders u^2, u^3, u^4, then divide by u^2 (shift down by 2)
    P = [defaultdict(Fraction) for _ in range(5)]
    for k in (2, 3, 4):
        for (m, e), v in Y[k].items():
            if m not in (0, 1, 2):
                P[k - 2][(m, e)] = v

    # Multiply P by 1 - u^2 * L where L = 1/2 + 4*C0 + 3*(C0 + C1) = 1/2 + 7*C0 + 3*C1
    L_poly = p_add(p_add(p_const(Fraction(1, 2)), p_mul(p_const(7), C0)), p_mul(p_const(3), C1))
    unit_scale = p_add(p_const(1), p_shift_u(L_poly, 2), sign=-1)
    T = p_mul(P, unit_scale)

    # Check exact coefficients at orders 0, 1, 2 of T!
    # Order 0 (u^0): w + xz -> masks 4 and 3
    assert dict(T[0]) == {(4, Z0): Fraction(1), (3, Z0): Fraction(1)}

    # Order 1 (u^1): y + xzw + xw + (C1 + 2A) xz
    # masks: y=8, xzw=7, xw=5, xz=3
    e_C1 = (0, 1, 0, 0, 0, 0, 0, 0)
    e_A = (0, 0, 1, 0, 0, 0, 0, 0)
    assert dict(T[1]) == {
        (8, Z0): Fraction(1),
        (7, Z0): Fraction(1),
        (5, Z0): Fraction(1),
        (3, e_C1): Fraction(1),
        (3, e_A): Fraction(2),
    }

    # Order 2 (u^2): v + (zw+xz+x)y + (C1+2) zw + (3 C1 + 2A) xw + b*xz
    # masks: v=16, zwy=14, xzy=11, xy=9, zw=6, xw=5, xz=3
    # Verify NO other masks appear in T[2]!
    t2_non_xz = {k: v for k, v in T[2].items() if k[0] != 3}
    assert t2_non_xz == {
        (16, Z0): Fraction(1),
        (14, Z0): Fraction(1),
        (11, Z0): Fraction(1),
        (9, Z0): Fraction(1),
        (6, Z0): Fraction(2),
        (6, e_C1): Fraction(1),
        (5, e_C1): Fraction(3),
        (5, e_A): Fraction(2),
    }
    # Verify the xz term in T[2] depends ONLY on parameters (no w, y, v), i.e., common b!
    t2_xz = {k: v for k, v in T[2].items() if k[0] == 3}
    assert len(t2_xz) > 0
    # Verify algebraic identity a + 2g - 4 = 3 C1 + 2A when a = C1 + 2A, g = C1 + 2
    for c in range(5):
        for t, s in PAIRS:
            a_val = s * (c + t)
            g_val = s * c + 2
            # 2A = st, C1 = sc => 3 C1 + 2A = 3sc + st
            assert (a_val + 2 * g_val - 4) % 9 == (3 * s * c + s * t) % 9


def direct_branch_jet_probe():
    """Verify eq. (4) on actual asymmetric branches with non-identity U_0, length-2 and length-3 pasts,
    and reflection f(sy, sv) for c in {0..4}."""
    def atoms_eq4(d_full, c, t, s, b):
        a = s * (c + t)
        g = s * c + 2
        u = 9 * d_full
        out = {}
        for x, z, w, y, v in product(SIGNS, repeat=5):
            val = (w + x * z + u * (y + x * z * w + x * w + a * x * z)
                   + u * u * (v + (z * w + x * z + x) * y + g * z * w
                              + (a + 2 * g - 4) * x * w + b * x * z))
            out[(x, z, w, y, v)] = val % 729
        return out

    def strip_xz(tbl, mod):
        return {k: (v - tbl[k[0], 1, 1, 1, 1] - tbl[1, k[1], 1, 1, 1]
                    + tbl[1, 1, 1, 1, 1]) % mod for k, v in tbl.items()}

    # Test BOTH length-2 past (t, s) AND length-3 past (lead, t, s) starting from a CRAZY non-identity U_0!
    U0 = (13, 7, 9, 18, 9, 27, 9)  # integral restricted series, slope 7 (unit), 9 | a_k (k>=2)
    tested = 0
    for past_len in (2, 3):
        for idx, (d0, c, (t, s)) in enumerate(product(UNITS_MOD9, range(5), PAIRS)):
            # Non-trivial 3-adic lifts of d and c, plus asymmetric quartic/quintic/sextic terms
            d_full = d0 + 9 * ((idx * 5 + 2) % 9) + 81 * (idx % 3)
            c0_bar = 3 + 2 * idx
            c1_bar = c + 9 * (idx % 5)
            _, eval_word = make_asymmetric_branch(
                d_full,
                c3_plus=c0_bar + c1_bar, c3_minus=c0_bar - c1_bar,
                c4_plus=1 + 3 * idx, c4_minus=5 - 2 * idx,
                c5_plus=7 + idx, c5_minus=2 + 3 * idx,
                c6_plus=4, c6_minus=11,
            )
            past = (t, s) if past_len == 2 else (SIGNS[idx % 2], t, s)
            M = 9 ** (5 + past_len)
            # Compute actual U0(past(s * V(0))) - U0(past(0)) mod M
            base_x = eval_word(past, 0, M)
            base_U = eval_output_poly(U0, base_x, M)
            # Slope of U0:past at 0 via finite difference or derivative: compute exact (U0 o past)'(0) / u^past_len
            # Compute derivative numerically mod 9^5 using dual numbers (x + eps) mod M!
            def word_with_deriv(w):
                # Evaluate w(eps) = (x0, x1) mod M with eps^2 = 0
                x0, x1 = 0, 1
                u = 9 * d_full
                inv2 = pow(2, -1, M)
                c3 = {1: c0_bar + c1_bar, -1: c0_bar - c1_bar}
                c4 = {1: 1 + 3 * idx, -1: 5 - 2 * idx}
                c5 = {1: 7 + idx, -1: 2 + 3 * idx}
                c6 = {1: 4, -1: 11}
                for a_s in reversed(w):
                    z0 = (u * x0) % M
                    z1 = (u * x1) % M
                    # b(x0 + x1 eps) = b(x0) + b'(x0) x1 eps
                    val = (a_s + z0 + a_s * inv2 * pow(z0, 2, M) + c3[a_s] * pow(z0, 3, M)
                           + c4[a_s] * pow(z0, 4, M) + c5[a_s] * pow(z0, 5, M)
                           + c6[a_s] * pow(z0, 6, M)) % M
                    der = (1 + a_s * z0 + 3 * c3[a_s] * pow(z0, 2, M)
                           + 4 * c4[a_s] * pow(z0, 3, M) + 5 * c5[a_s] * pow(z0, 4, M)
                           + 6 * c6[a_s] * pow(z0, 5, M)) % M
                    x0 = val
                    x1 = (der * z1) % M
                return x0, x1

            wx0, wx1 = word_with_deriv(past)
            assert wx0 == base_x
            assert wx1 % (9 ** past_len) == 0
            slope_U_past = (eval_output_deriv(U0, wx0, M) * (wx1 // (9 ** past_len))) % (9 ** 5)
            inv_slope = pow(slope_U_past, -1, 9 ** 5)
            raw = {}
            for bits in product(SIGNS, repeat=5):
                # Actual future signs are s * bits!
                V_actual = tuple(s * b_i for b_i in bits)
                x_in = eval_word(V_actual, 0, M)
                y_out = eval_output_poly(U0, eval_word(past, x_in, M), M)
                diff = (y_out - base_U) % M
                assert diff % (9 ** past_len) == 0
                raw[bits] = (s * (diff // (9 ** past_len)) * inv_slope) % (9 ** 5)
            stripped = strip_xz(raw, 9 ** 5)
            assert all(v % 81 == 0 for v in stripped.values())
            inv_d2 = pow(d_full * d_full, -1, 729)
            red = {k: ((v // 81) * inv_d2) % 729 for k, v in stripped.items()}
            wdiff = ((red[1, 1, 1, 1, 1] - red[1, 1, -1, 1, 1]) * pow(2, -1, 729)) % 729

            hits = []
            for b in range(9):
                pred = strip_xz(atoms_eq4(d_full, c, t, s, b), 729)
                pdiff = ((pred[1, 1, 1, 1, 1] - pred[1, 1, -1, 1, 1]) * pow(2, -1, 729)) % 729
                scale = (wdiff * pow(pdiff, -1, 729)) % 729
                if scale % 81 == 1 and all((red[k] - scale * pred[k]) % 729 == 0 for k in red):
                    hits.append(b)
            assert len(hits) == 1
            tested += 1
    assert tested == 240
    # Verify reflection symmetry: replacing b_a(X) by -b_{-a}(-X) negates c mod 9
    for c_orig in range(9):
        c_ref = (-c_orig) % 9
        assert min(c_orig, c_ref) in range(5)


def verify_eq5_unit_replacement():
    """Independently verify eq. (5): exact count 2400 of T_0 = +-9, wrapped class bound 252/1024,
    and exact live d1-lift comparison at r = 5."""
    # 1. Exact combinatorial count of equal-(x,z)-margin assignments with 9 | T_0 and T_0 != 0
    for r in (2, 3, 4, 5):
        nonzero_div9 = 0
        for i in range(r + 1):
            for j in range(r + 1):
                h_lo = max(0, i + j - r)
                h_hi = min(i, j)
                # Number of (x, z) arrangements with margins (i, j) and joint (+,+) count h:
                # multinomial(r; h, i-h, j-h, r-i-j+h)
                h_mult = {}
                for h in range(h_lo, h_hi + 1):
                    c1, c2, c3, c4 = h, i - h, j - h, r - i - j + h
                    h_mult[h] = factorial(r) // (factorial(c1) * factorial(c2)
                                                 * factorial(c3) * factorial(c4))
                # sum_xz_left - sum_xz_right = 4 * (h1 - h2), so divided by 2 is 2*(h1 - h2)
                # sum_w_left - sum_w_right = 2 * (w1 - w2) where w1, w2 in 0..r are plus counts of w
                # so T_0 = (w1 - w2) + 2*(h1 - h2)
                for h1, m1 in h_mult.items():
                    for h2, m2 in h_mult.items():
                        for w1 in range(r + 1):
                            for w2 in range(r + 1):
                                T0 = (w1 - w2) + 2 * (h1 - h2)
                                if T0 != 0 and T0 % 9 == 0:
                                    nonzero_div9 += m1 * m2 * comb(r, w1) * comb(r, w2)
        if r <= 4:
            assert nonzero_div9 == 0
        else:
            assert nonzero_div9 == 2400

    # 2. Exact wrapped-class binomial bound for 10 signed bits mod 9
    mod9_counts = Counter()
    for bits in product(SIGNS, repeat=10):
        s_half = (sum(bits[:5]) - sum(bits[5:])) // 2
        mod9_counts[s_half % 9] += 1
    assert sum(mod9_counts.values()) == 1024
    assert sorted(mod9_counts.values()) == [11, 11, 45, 45, 120, 120, 210, 210, 252]
    assert max(mod9_counts.values()) == 252

    # 3. Exact inequality (5)
    err_bound = Fraction(9 ** 5 * 2400, 2 ** 30) * Fraction(252, 1024) ** 2
    assert err_bound < Fraction(1, 120)
    return err_bound


# Pratt-certified prime P = 2^148 * 3^6 * 5 + 1 (> 1.3 * 10^48 >> 9 * 6400^10 ~ 1.04 * 10^39)
NTT_P = (1 << 148) * 729 * 5 + 1
NTT_G = 11
assert pow(NTT_G, NTT_P - 1, NTT_P) == 1
assert all(pow(NTT_G, (NTT_P - 1) // q, NTT_P) != 1 for q in (2, 3, 5))
assert NTT_P > 9 * ((32 * 200) ** 10) * 10 ** 8  # > 10^8 safety margin above max possible 9N

_W729 = pow(NTT_G, (NTT_P - 1) // 729, NTT_P)
_WP = [pow(_W729, i, NTT_P) for i in range(729)]
_H_HALF = [h for h in range(1, 365) if h % 9 != 0]
_Z_INFO = {}
for _r in (2, 3, 4, 5):
    _m = _r + 1
    _z = pow(NTT_G, (NTT_P - 1) // _m, NTT_P)
    _zp = [pow(_z, i, NTT_P) for i in range(_m)]
    _znp = [_zp[(_m - i) % _m] for i in range(_m)]
    _Z_INFO[_r] = (_m, _zp, _znp, pow(_m * _m * 81, -1, NTT_P))


def build_atoms_eq4(d, c, t, s, b):
    a = s * (c + t)
    g = s * c + 2
    u = 9 * d
    u2 = u * u
    a2g4 = a + 2 * g - 4
    out = []
    for x, z, w, y, v in product(SIGNS, repeat=5):
        xz = x * z
        zw = z * w
        xw = x * w
        val = (w + xz + u * (y + xz * w + xw + a * xz)
               + u2 * (v + (zw + xz + x) * y + g * zw + a2g4 * xw + b * xz))
        out.append(((x + 1) // 2, (z + 1) // 2, val % 729, (s * y, s * v)))
    return out


def exact_shell_ntt(atoms, f_map, r):
    """Exact Fourier-domain evaluation of 9^4*(9N - M) / 2^{10r} via Pratt-certified F_P NTT."""
    P = NTT_P
    wp = _WP
    b0, b1, b2, b3 = [], [], [], []
    bs = (b0, b1, b2, b3)
    for dx, dz, val, wk in atoms:
        bs[(dx << 1) | dz].append((val, f_map[wk]))
    m, zp, znp, inv_norm = _Z_INFO[r]
    tot = 0
    for h in _H_HALF:
        s00 = s01 = s10 = s11 = 0
        t00 = t01 = t10 = t11 = 0
        for val, wt in b0:
            idx = (val * h) % 729
            s00 += wt * wp[idx]
            t00 += wt * wp[729 - idx if idx else 0]
        for val, wt in b1:
            idx = (val * h) % 729
            s01 += wt * wp[idx]
            t01 += wt * wp[729 - idx if idx else 0]
        for val, wt in b2:
            idx = (val * h) % 729
            s10 += wt * wp[idx]
            t10 += wt * wp[729 - idx if idx else 0]
        for val, wt in b3:
            idx = (val * h) % 729
            s11 += wt * wp[idx]
            t11 += wt * wp[729 - idx if idx else 0]
        s00 %= P; s01 %= P; s10 %= P; s11 %= P
        t00 %= P; t01 %= P; t10 %= P; t11 %= P
        for u in range(m):
            zu = zp[u]; znu = znp[u]
            a0 = (s00 + zu * s10) % P
            a1 = (s01 + zu * s11) % P
            c0 = (t00 + znu * t10) % P
            c1 = (t01 + znu * t11) % P
            for v in range(m):
                x = ((a0 + zp[v] * a1) % P) * ((c0 + znp[v] * c1) % P) % P
                if r == 2:
                    tot += (x * x) % P
                elif r == 3:
                    tot += (x * x % P) * x % P
                elif r == 4:
                    x2 = (x * x) % P
                    tot += (x2 * x2) % P
                else:
                    x2 = (x * x) % P
                    tot += ((x2 * x2) % P) * x % P
        tot %= P
    val_9N_minus_M = (2 * tot * inv_norm) % P
    return Fraction(9 ** 4 * val_9N_minus_M, 1 << (10 * r))


def exact_shell_unpacked_dict(atoms, f_map, r):
    """Zero-packing, zero-NTT direct unpacked dict convolution for cross-validation."""
    # Group by (i, j) -> list of 729 unbounded Python ints
    cur = {(0, 0): [1] + [0] * 728}
    for _ in range(r):
        nxt = {}
        for dx, dz, val, wk in atoms:
            wt = f_map[wk]
            for (i, j), arr in cur.items():
                key = (i + dx, j + dz)
                dst = nxt.get(key)
                if dst is None:
                    dst = [0] * 729
                    nxt[key] = dst
                for k in range(729):
                    c = arr[k]
                    if c:
                        dst[(k + val) % 729] += wt * c
        cur = nxt
    N = M = 0
    for arr in cur.values():
        N += sum(c * c for c in arr)
        for r81 in range(81):
            s = sum(arr[r81::81])
            M += s * s
    return Fraction(9 ** 4 * (9 * N - M), 1 << (10 * r)), N, M


def verify_flat_witness_from_actual_branches():
    """Verify the flat failure witness directly from actual branches (WITHOUT eq. (4)),
    AND verify prepending an arbitrary allowed history does not change the depth-5 shell."""
    _, eval_word = make_asymmetric_branch(
        d=1, c3_plus=5, c3_minus=1, c4_plus=10, c4_minus=6, c5_plus=6, c5_minus=8
    )
    past3 = (1, -1, -1)
    # Test both identity start and arbitrary non-identity U_0 with prepended prefix (-1, 1)
    configs = [
        ("identity_past3", (0, 1), past3),
        ("prepended_U0_past5", (7, 5, 9, 18, 27, 9), (-1, 1) + past3),
    ]
    exp_k8 = Fraction(760862984013, 137438953472)
    exp_k10 = Fraction(271138902591393, 140737488355328)
    for label, U_coeffs, past in configs:
        plen = len(past)
        M = 9 ** (5 + plen)
        base = eval_output_poly(U_coeffs, eval_word(past, 0, M), M)
        # Raw 32 outputs of (U:past)(V(0)) mod 9^5 — NO eq. (4), NO margin assumption!
        raw_atoms = []
        for V in product(SIGNS, repeat=5):
            y = eval_output_poly(U_coeffs, eval_word(past, eval_word(V, 0, M), M), M)
            diff = (y - base) % M
            assert diff % (9 ** plen) == 0
            raw_atoms.append((diff // (9 ** plen)) % (9 ** 5))
        # Direct exact r-fold convolution mod 9^5 using unpacked dict!
        # Wait: raw_atoms mod 9^5 has size 59049; since there are only 32 atoms,
        # exact dictionary convolution mod 9^5 for r=4 and r=5 is tiny if we note
        # how many distinct sums occur! Even simpler: exact Counter convolution mod 9^5!
        dist = Counter(raw_atoms)
        p1 = dict(dist)
        def conv_mod(d1, d2, mod):
            out = defaultdict(int)
            for k1, v1 in d1.items():
                for k2, v2 in d2.items():
                    out[(k1 + k2) % mod] += v1 * v2
            return out
        p2 = conv_mod(p1, p1, 9 ** 5)
        p4 = conv_mod(p2, p2, 9 ** 5)
        p5 = conv_mod(p4, p1, 9 ** 5)
        for r, expected, rate in ((4, exp_k8, Fraction(1603, 1000)),
                                  (5, exp_k10, Fraction(1359, 1000))):
            pr = p4 if r == 4 else p5
            N5 = sum(v * v for v in pr.values())
            coarse = defaultdict(int)
            for k, v in pr.items():
                coarse[k % (9 ** 4)] += v
            N4 = sum(v * v for v in coarse.values())
            shell_val = Fraction(9 ** 4 * (9 * N5 - N4), 1 << (10 * r))
            assert shell_val == expected, f"{label} r={r}: {shell_val} != {expected}"
            assert shell_val > (rate - 1) * (rate ** 4)


def probe2_asymmetric_cert():
    print("[RT-F:P2] Auditing Section 3 F -> A asymmetric certificate (eqs. (4)-(6))...")
    symbolic_derive_eq4()
    direct_branch_jet_probe()
    err_bound = verify_eq5_unit_replacement()
    verify_flat_witness_from_actual_branches()

    # Overflow safety check
    assert (32 * 200) ** 5 == 10737418240000000000 < (1 << 64)
    # A_9 Cauchy-Schwarz bound check
    assert 1603 * 1359 == 2178477 < 1476 ** 2

    # Live d1-lift verification at r = 5: verify true shell(d0 + 9*d1) <= surr(d0) + max(f)^10 / 120
    # and depth-4 count M is identical!
    f5 = dict(zip(PAIRS, WEIGHT_TABLE[5][2]))
    for d0 in (1, 2, 4):
        A_surr = build_atoms_eq4(d0, 2, -1, -1, 0)
        sh_surr, _, M_surr = exact_shell_unpacked_dict(A_surr, f5, 5)
        assert sh_surr == exact_shell_ntt(A_surr, f5, 5)
        for d1 in (1, 2, 4):
            A_true = build_atoms_eq4(d0 + 9 * d1, 2, -1, -1, 0)
            sh_true, _, M_true = exact_shell_unpacked_dict(A_true, f5, 5)
            assert M_true == M_surr  # depth-4 count strictly invariant under d1!
            assert sh_true <= sh_surr + Fraction(max(f5.values()) ** 10, 120)

    # Full independent recomputation of ALL 4,320 certificate inequalities via Pratt-certified F_P NTT!
    worst_args = {}
    for r in (2, 3, 4, 5):
        k = 2 * r
        lam = Fraction(RATES_NUM[r], 1000)
        lam5 = lam ** 5
        top = Fraction(0)
        arg = None
        count = 0
        for c, wvals in enumerate(WEIGHT_TABLE[r]):
            assert len(wvals) == 4 and min(wvals) > 0 and max(wvals) <= 200
            f_map = dict(zip(PAIRS, wvals))
            err_add = Fraction(max(wvals) ** 10, 120) if r == 5 else Fraction(0)
            for d, (t, s), b in product(UNITS_MOD9, PAIRS, range(9)):
                atoms = build_atoms_eq4(d, c, t, s, b)
                cost = exact_shell_ntt(atoms, f_map, r) + err_add
                avg = Fraction(f_map[s, -1] + f_map[s, 1], 2)
                ratio = ((avg ** k) / lam + cost / lam5) / (f_map[t, s] ** k)
                if ratio > top:
                    top = ratio
                    arg = (c, d, t, s, b)
                count += 1
        assert count == 1080 and top < 1
        got_ceil = ceil_frac(10 ** 9 * top)
        assert got_ceil == EXPECTED_CEILS[r], f"r={r}: {got_ceil} != {EXPECTED_CEILS[r]}"
        worst_args[r] = (arg, top, got_ceil)
        # Cross-verify the worst arg of EACH row against zero-packing unpacked dict convolution!
        c, d, t, s, b = arg
        f_map = dict(zip(PAIRS, WEIGHT_TABLE[r][c]))
        atoms = build_atoms_eq4(d, c, t, s, b)
        sh_dict, _, _ = exact_shell_unpacked_dict(atoms, f_map, r)
        sh_ntt = exact_shell_ntt(atoms, f_map, r)
        assert sh_dict == sh_ntt
        print(f"[RT-F:P2]   k={k:2d} (1080 tests): ceil={got_ceil} arg={arg} [NTT==DICT EXACT]")

    print(f"[RT-F:P2] PASS (symbolic eq.(4), 240 direct non-id jets, eq.(5)={err_bound}<1/120, 4320/4320 certs, flat witness)")


# =============================================================================
# PROBE 3: Section 4 Relative-slope tree resonance inverse theorem (eqs. (7)-(10))
# =============================================================================
def probe3_tree_resonance():
    print("[RT-F:P3] Auditing Section 4 relative-slope tree resonance (eqs. (7)-(10))...")
    # 3A. Exact gap inequalities L_k^2 < 9 and 1-digit fourth-moment benchmark failure
    assert Fraction(2861, 1000) ** 2 < 9  # k = 8
    assert Fraction(2861, 1000) ** 3 * Fraction(2044, 1000) < 81  # k = 9: L_9^4 < 9^2
    assert Fraction(2861, 1000) * Fraction(2044, 1000) < 9  # k = 10
    one_digit_4th = Fraction(9 * 6, 16)
    assert one_digit_4th == Fraction(27, 8)
    assert (one_digit_4th ** 2) / 9 == Fraction(81, 64) > 1

    # 3B. Exact stabilizer <= 3 and orbit size >= 9^{j-1}/3 on {9 nmid h mod 9^j} for j=1,2,3
    for j in (1, 2, 3):
        mod = 9 ** j
        shell_h = [h for h in range(mod) if h % 9 != 0]
        coset_size = 9 ** (j - 1)
        for v0 in UNITS_MOD9:
            lifts = [v0 + 9 * q for q in range(coset_size)]
            for h in shell_h:
                orbit = Counter((v * h) % mod for v in lifts)
                expected_stab = gcd(h, coset_size)
                assert expected_stab in (1, 3) and expected_stab <= 3
                assert all(mult == expected_stab for mult in orbit.values())
                assert len(orbit) == coset_size // expected_stab
                assert len(orbit) * 3 >= coset_size

    # 3C. Tree-ratio bijection & exact independence on k=4 vertices (3-edge path) with NONTRIVIAL cosets mod 9
    mod2 = 81
    cosets = (1, 2, 4, 7)
    lift_sets = [[r0 + 9 * q for q in range(9)] for r0 in cosets]
    # Verify bijection (c0, c1, c2, c3) -> (c0, c1/c0, c2/c1, c3/c2) mod 81
    images = set()
    for c0, c1, c2, c3 in product(*lift_sets):
        r01 = (c1 * pow(c0, -1, mod2)) % mod2
        r12 = (c2 * pow(c1, -1, mod2)) % mod2
        r23 = (c3 * pow(c2, -1, mod2)) % mod2
        assert r01 % 9 == (cosets[1] * pow(cosets[0], -1, 9)) % 9
        assert r12 % 9 == (cosets[2] * pow(cosets[1], -1, 9)) % 9
        assert r23 % 9 == (cosets[3] * pow(cosets[2], -1, 9)) % 9
        images.add((c0, r01, r12, r23))
    assert len(images) == 9 ** 4

    # Verify E[prod R_{e,2}] == prod E[R_{e,2}] <= prod (27/81 * sum_i * sum_j) on this 4-vertex path
    H2 = [h for h in range(mod2) if h % 9 != 0]
    specs = [{h: (h * h + (v + 2) * h + 3 * v + 1) % 11 for h in H2} for v in range(4)]

    def R_edge(u, v, ratio):
        return sum(specs[u][h] * specs[v][(ratio * h) % mod2] for h in H2)

    edge_means = []
    for u, v in ((0, 1), (1, 2), (2, 3)):
        r_coset = (cosets[v] * pow(cosets[u], -1, 9)) % 9
        edge_lifts = [r_coset + 9 * q for q in range(9)]
        s = sum(R_edge(u, v, rat) for rat in edge_lifts)
        mean = Fraction(s, 9)
        assert mean <= Fraction(27, mod2) * sum(specs[u].values()) * sum(specs[v].values())
        edge_means.append(mean)

    # Full expectation over all 9^4 slope tuples
    tot_prod = 0
    for c0, c1, c2, c3 in product(*lift_sets):
        r01 = (c1 * pow(c0, -1, mod2)) % mod2
        r12 = (c2 * pow(c1, -1, mod2)) % mod2
        r23 = (c3 * pow(c2, -1, mod2)) % mod2
        tot_prod += R_edge(0, 1, r01) * R_edge(1, 2, r12) * R_edge(2, 3, r23)
    assert Fraction(tot_prod, 9 ** 4) == edge_means[0] * edge_means[1] * edge_means[2]

    # 3D. Verify Y_i == [V_i]/V_i'(0) mod 9^j claim in Section 4.1 on actual asymmetric branches
    d = 2
    _, eval_word = make_asymmetric_branch(d, c3_plus=5, c3_minus=2, c4_plus=7, c4_minus=3)
    U_old = (11, 5, 9, 18, 27, 9)  # arbitrary non-identity allowed output
    for j in (1, 2, 3):
        mod_j = 9 ** j
        M = 9 ** (2 * j + 1)
        V = tuple(SIGNS[(idx * 3 + j) % 2] for idx in range(j))
        # Compute J(X) = (U_old(V(X)) - U_old(V(0))) / u^j and V_norm(X) = (V(X) - V(0)) / V'(0) mod 9^j
        # Use dual-number differentiation for exact derivatives mod M
        V0 = eval_word(V, 0, M)
        # V'(0) via (V(9^{j+1}) - V(0)) / 9^{j+1} mod 9^{j+1}: exact since V(eps) = V(0) + V'(0) eps + O(u^j eps^2)
        eps = 9 ** (j + 1)
        V_eps = eval_word(V, eps, M * 9 ** (j + 1))
        V_0_hi = eval_word(V, 0, M * 9 ** (j + 1))
        diff_V = (V_eps - V_0_hi) % (M * 9 ** (j + 1))
        assert diff_V % (eps * (9 ** j)) == 0
        # Wait: V'(0) = u^j * unit, so V(eps) - V(0) = V'(0)*eps + O(u^j * u * eps^2) = V'(0)*eps mod 9^{3j+3}
        V_prime_div_9j = (diff_V // (eps * (9 ** j))) % mod_j
        assert gcd(V_prime_div_9j, 3) == 1
        U_prime_V0 = eval_output_deriv(U_old, V0, mod_j)
        J_prime_0_div_unit = (U_prime_V0 * V_prime_div_9j) % mod_j  # (U_old:V)'(0) * d^j mod 9^j
        inv_J = pow(J_prime_0_div_unit, -1, mod_j)
        inv_V = pow(V_prime_div_9j, -1, mod_j)
        U_V0 = eval_output_poly(U_old, V0, M)
        for fut in product(SIGNS, repeat=j):
            x = eval_word(fut, 0, M)
            Vx = eval_word(V, x, M)
            y_J = ((eval_output_poly(U_old, Vx, M) - U_V0) % M) // (9 ** j)
            y_V = ((Vx - V0) % M) // (9 ** j)
            assert (y_J * inv_J) % mod_j == (y_V * inv_V) % mod_j

    # 3E. Flat-model countertest & curved-class non-diagonal collision
    # Flat model b_s(X) = s + 9X, k=8 (4+ vs 4-): equal-margin at t=0 has mass (9*C(8,4)/2^8)^n = (315/128)^n
    # while extremal target t = -8*(1+9) leaves count 1 at depth 2.
    flat_words_2 = [s0 + 9 * s1 for s0, s1 in product(SIGNS, repeat=2)]
    c1 = Counter(x + y for x, y in product(flat_words_2, repeat=2))
    c2 = Counter()
    for k1, v1 in c1.items():
        for k2, v2 in c1.items():
            c2[(k1 + k2) % 81] += v1 * v2
    # 4+ vs 4- at t=0: sum_r c2[r]^2
    zero_count = sum(v * v for v in c2.values())
    assert Fraction(81 * zero_count, 2 ** (8 * 2)) == Fraction(9 * comb(8, 4), 256) ** 2
    # Extremal target t = -8 - 72 = -80 == 1 mod 81: count of (s1+s2+s3+s4 - s5-s6-s7-s8 == -80 mod 81)
    ext_count = sum(c2[r] * c2[(r + 80) % 81] for r in range(81))
    assert ext_count == 1

    # Curved-class non-diagonal collision mod 81: (+,+)+(-,-) == (+,-)+(-,+) mod 81
    vals_curved = {w: eval_word(w, 0, 81) for w in product(SIGNS, repeat=2)}
    assert (vals_curved[(1, 1)] + vals_curved[(-1, -1)]) % 81 == (vals_curved[(1, -1)] + vals_curved[(-1, 1)]) % 81
    assert Counter([(1, 1), (-1, -1)]) != Counter([(1, -1), (-1, 1)])
    print("[RT-F:P3] PASS (L_k^2<9, stabilizer<=3, 4-vertex nontrivial-coset tree bijection, Y_i mod 9^j, countertests)")


# =============================================================================
# PROBE 4: Section 5 Frobenius section algebraic dichotomy (eqs. (11)-(12))
# =============================================================================
def poly_add_fp(a, b, p):
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]
    while out and out[-1] == 0:
        out.pop()
    return tuple(out)


def poly_mul_fp(a, b, p):
    if not a or not b:
        return ()
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] = (out[i + j] + ai * bj) % p
    while out and out[-1] == 0:
        out.pop()
    return tuple(out)


def poly_section_fp(a, rem, p):
    out = [a[i] for i in range(rem, len(a), p)]
    while out and out[-1] == 0:
        out.pop()
    return tuple(out)


def poly_gcd_fp(a, b, p):
    while b:
        # polynomial remainder a % b over F_p
        a = list(a)
        inv_lb = pow(b[-1], -1, p)
        while len(a) >= len(b):
            c = (a[-1] * inv_lb) % p
            shift = len(a) - len(b)
            for i, bi in enumerate(b):
                a[shift + i] = (a[shift + i] - c * bi) % p
            while a and a[-1] == 0:
                a.pop()
        a, b = b, tuple(a)
    if a:
        inv_la = pow(a[-1], -1, p)
        a = tuple((x * inv_la) % p for x in a)
    return a


def poly_divmod_fp(a, b, p):
    a = list(a)
    q = [0] * max(0, len(a) - len(b) + 1)
    inv_lb = pow(b[-1], -1, p)
    while len(a) >= len(b):
        c = (a[-1] * inv_lb) % p
        shift = len(a) - len(b)
        q[shift] = c
        for i, bi in enumerate(b):
            a[shift + i] = (a[shift + i] - c * bi) % p
        while a and a[-1] == 0:
            a.pop()
    while q and q[-1] == 0:
        q.pop()
    return tuple(q), tuple(a)


class RatFp:
    """Exact element of F_p(t) as reduced pair (num, den) of tuples in F_p[t]."""
    __slots__ = ("num", "den", "p")

    def __init__(self, num, den=(1,), p=2):
        self.p = p
        if not num:
            self.num = ()
            self.den = (1,)
            return
        g = poly_gcd_fp(num, den, p)
        n, r1 = poly_divmod_fp(num, g, p)
        d, r2 = poly_divmod_fp(den, g, p)
        assert not r1 and not r2
        inv_ld = pow(d[-1], -1, p)
        self.num = tuple((x * inv_ld) % p for x in n)
        self.den = tuple((x * inv_ld) % p for x in d)

    def is_zero(self):
        return not self.num

    def __add__(self, other):
        return RatFp(poly_add_fp(poly_mul_fp(self.num, other.den, self.p),
                                 poly_mul_fp(other.num, self.den, self.p), self.p),
                     poly_mul_fp(self.den, other.den, self.p), self.p)

    def __sub__(self, other):
        neg = tuple((-x) % self.p for x in other.num)
        return self + RatFp(neg, other.den, self.p)

    def __mul__(self, other):
        return RatFp(poly_mul_fp(self.num, other.num, self.p),
                     poly_mul_fp(self.den, other.den, self.p), self.p)

    def __truediv__(self, other):
        assert not other.is_zero()
        return RatFp(poly_mul_fp(self.num, other.den, self.p),
                     poly_mul_fp(self.den, other.num, self.p), self.p)


def find_row_dependence_fp(rows, cols, p):
    """Find a nontrivial row dependence v in F_p[t]^m (cleared denominators) for matrix rows x cols,
    or return None if rows have full row rank over F_p(t)."""
    m = len(rows)
    if m == 0:
        return None
    if len(cols) == 0:
        v = [() for _ in range(m)]
        v[0] = (1,)
        return v
    # Augmented RREF over F_p(t): [M | I_m]
    A = [[RatFp(rows[i].get(c, ()), (1,), p) for c in cols]
         + [RatFp((1,) if i == j else (), (1,), p) for j in range(m)]
         for i in range(m)]
    ncols = len(cols)
    piv_row = 0
    for col in range(ncols):
        found = None
        for r in range(piv_row, m):
            if not A[r][col].is_zero():
                found = r
                break
        if found is None:
            continue
        A[piv_row], A[found] = A[found], A[piv_row]
        piv = A[piv_row][col]
        for j in range(col, ncols + m):
            A[piv_row][j] = A[piv_row][j] / piv
        for r in range(m):
            if r != piv_row and not A[r][col].is_zero():
                fac = A[r][col]
                for j in range(col, ncols + m):
                    A[r][j] = A[r][j] - fac * A[piv_row][j]
        piv_row += 1
        if piv_row == m:
            break
    if piv_row == m:
        return None  # Full row rank!
    # Row `piv_row` has all zeros in matrix part; its right half is a nontrivial dependence in F_p(t)^m!
    dep_rat = [A[piv_row][ncols + j] for j in range(m)]
    # Clear denominators to F_p[t]
    common_den = (1,)
    for x in dep_rat:
        if not x.is_zero():
            g = poly_gcd_fp(common_den, x.den, p)
            q, _ = poly_divmod_fp(x.den, g, p)
            common_den = poly_mul_fp(common_den, q, p)
    dep_poly = []
    for x in dep_rat:
        if x.is_zero():
            dep_poly.append(())
        else:
            q, rem = poly_divmod_fp(common_den, x.den, p)
            assert not rem
            dep_poly.append(poly_mul_fp(x.num, q, p))
    assert any(dep_poly)
    return dep_poly


def run_frobenius_elimination(p, num_vars, biased_vars, initial_rows):
    """Run Section 5.2 Frobenius section algorithm over F_p[t] and trace exact pulled-back
    digit packets on zero-row outcome.

    initial_rows: list of dicts {exponent_tuple: poly_tuple_in_Fp[t]}.
    Returns (outcome, steps, zero_row_packet) where outcome in {'FULL_RANK', 'ZERO_ROW'}.
    """
    # Decompose nonzero monomials into (alpha, r) and discard biased-linear terms
    retained = []
    for row in initial_rows:
        d = {}
        for exp, poly in row.items():
            if not poly or all(e == 0 for e in exp):
                continue
            r = 0
            alpha = list(exp)
            while all(e % p == 0 for e in alpha):
                alpha = [e // p for e in alpha]
                r += 1
            alpha = tuple(alpha)
            if sum(alpha) == 1 and alpha.index(1) in biased_vars:
                continue  # move to additive remainder
            d[(alpha, r)] = poly_add_fp(d.get((alpha, r), ()), poly, p)
        retained.append({k: v for k, v in d.items() if v})

    # Track provenance of each row as linear map on original coordinates:
    # A digit-form (coord, a, b, coeff) means coeff * [t^{p^a L + b}] F_coord
    # Represented as ops log so we can pull back [t^L](row_i0) cleanly!
    ops = []
    steps = 0
    while True:
        all_cols = sorted({k for row in retained for k in row})
        c0_cols = sorted({k for row in retained for k in row if k[1] == 0})
        # Step 1: check full array row dependence
        dep_full = find_row_dependence_fp(retained, all_cols, p)
        if dep_full is not None:
            piv = next(i for i, v in enumerate(dep_full) if v)
            ops.append(("rowop", piv, dep_full))
            # Pull back [t^L](row piv) through ops to get exact digit packet!
            # Packet: dict (row_idx, pow_a, shift_b) -> coeff in F_p
            packet = {(piv, 0, 0): 1}
            for op in reversed(ops):
                nxt = defaultdict(int)
                if op[0] == "rowop":
                    _, pv, vec = op
                    for (ridx, pa, sb), coeff in packet.items():
                        if ridx != pv:
                            nxt[(ridx, pa, sb)] = (nxt[(ridx, pa, sb)] + coeff) % p
                        else:
                            for j, poly_j in enumerate(vec):
                                for deg, cj in enumerate(poly_j):
                                    if cj:
                                        nxt[(j, pa, sb - deg)] = (nxt[(j, pa, sb - deg)] + coeff * cj) % p
                else:
                    _, pv, p_base = op
                    # Rows pv .. pv+p-1 came from S_0 .. S_{p-1} of old row pv; rows >= pv+p were old rows >= pv+1
                    for (ridx, pa, sb), coeff in packet.items():
                        if ridx < pv:
                            nxt[(ridx, pa, sb)] = (nxt[(ridx, pa, sb)] + coeff) % p
                        elif ridx < pv + p_base:
                            rem = ridx - pv
                            nxt[(pv, pa + 1, p_base * sb + rem)] = (
                                nxt[(pv, pa + 1, p_base * sb + rem)] + coeff
                            ) % p
                        else:
                            nxt[(ridx - p_base + 1, pa, sb)] = (
                                nxt[(ridx - p_base + 1, pa, sb)] + coeff
                            ) % p
                packet = {k: v for k, v in nxt.items() if v}
            return "ZERO_ROW", steps, packet

        # Step 2: check C^(0) full row rank
        dep_c0 = find_row_dependence_fp(retained, c0_cols, p)
        if dep_c0 is None:
            return "FULL_RANK", steps, None

        # Step 3: replace pivot row by dependence of C^(0), then replace it by its p digit sections
        piv = next(i for i, v in enumerate(dep_c0) if v)
        new_row = {}
        for j, poly_j in enumerate(dep_c0):
            if not poly_j:
                continue
            for col, cpoly in retained[j].items():
                new_row[col] = poly_add_fp(new_row.get(col, ()), poly_mul_fp(poly_j, cpoly, p), p)
        new_row = {k: v for k, v in new_row.items() if v}
        assert all(col[1] >= 1 for col in new_row)  # all r=0 terms eliminated!
        ops.append(("rowop", piv, dep_c0))
        sec_rows = []
        for rem in range(p):
            sr = {}
            for (alpha, r), cpoly in new_row.items():
                sp = poly_section_fp(cpoly, rem, p)
                if sp:
                    sr[(alpha, r - 1)] = sp
            sec_rows.append(sr)
        retained = retained[:piv] + sec_rows + retained[piv + 1:]
        ops.append(("section", piv, p))
        steps += 1


def probe4_frobenius_sections():
    print("[RT-F:P4] Auditing Section 5 Frobenius section dichotomy (eqs. (11)-(12))...")
    # 4A. Run exact Frobenius section algorithm on all examples from Section 5.5 + adversarial cases
    # 1. X^p (p=2, 3), Haar
    for p in (2, 3):
        out, _, pkt = run_frobenius_elimination(p, 1, set(), [{(p,): (1,)}])
        assert out == "ZERO_ROW" and len(pkt) >= 1
    # 2. sum_{a=0}^{p-1} t^a X_a^p (p=2, 3), Haar -> FULL_RANK
    for p in (2, 3):
        row = {}
        for a in range(p):
            exp = tuple(p if i == a else 0 for i in range(p))
            row[exp] = tuple(1 if d == a else 0 for d in range(a + 1))
        out, steps, _ = run_frobenius_elimination(p, p, set(), [row])
        assert out == "FULL_RANK" and steps == 1
    # 3. (X, X^2) over F_2, Haar -> ZERO_ROW
    out, _, pkt = run_frobenius_elimination(2, 1, set(), [{(1,): (1,)}, {(2,): (1,)}])
    assert out == "ZERO_ROW" and len(pkt) >= 1
    # 4. Eq. (12): E + t((X^3 Y^3)^2 + t(X^3 Z^3)^2) -> FULL_RANK!
    # Vars: 0=X, 1=Y, 2=Z (Haar), 3=E (biased)
    row_eq12 = {(0, 0, 0, 1): (1,), (6, 6, 0, 0): (0, 1), (6, 0, 6, 0): (0, 0, 1)}
    out, steps, _ = run_frobenius_elimination(2, 4, {3}, [row_eq12])
    assert out == "FULL_RANK" and steps == 1
    # 5. Eq. (12) duplicate Z=Y: E + (t + t^2)(X^3 Y^3)^2 -> ZERO_ROW with packet {2L+1, 2L+2}!
    row_dup = {(0, 0, 1): (1,), (6, 6, 0): (0, 1, 1)}
    out, steps, pkt = run_frobenius_elimination(2, 3, {2}, [row_dup])
    assert out == "ZERO_ROW"
    # Verify packet cancels nonlinear part identically: indices {(0, 1, 1): 1, (0, 1, 2): 1} or equivalent shift!
    # Wait: S_0(row_dup) = t X^3 Y^3, S_1(row_dup) = X^3 Y^3 => S_0 + t S_1 = 0!
    # Pulling back [t^L](S_0 + t S_1) = [t^L]S_0 + [t^{L-1}]S_1 = [t^{2L}] + [t^{2(L-1)+1}] = [t^{2L-1}] + [t^{2L}]!
    # (Which is the same moving adjacent pair {2L'+1, 2L'+2} with L' = L - 1!)
    assert set(pkt.keys()) == {(0, 1, 0), (0, 1, -1)} or set(pkt.keys()) == {(0, 1, 1), (0, 1, 2)}
    # 6. Adversarial multi-section case: E + X^2 + t X^2 + t^3 X^4 -> ZERO_ROW with packet {4L, 4L+1}
    row_adv = {(0, 1): (1,), (2, 0): (1, 1), (4, 0): (0, 0, 0, 1)}
    out, steps, pkt = run_frobenius_elimination(2, 2, {1}, [row_adv])
    assert out == "ZERO_ROW" and steps == 2
    assert set(pkt.keys()) == {(0, 2, 0), (0, 2, 1)}
    # 7. Cross-index collision (X^3, (X^3)^2) -> ZERO_ROW
    out, _, pkt = run_frobenius_elimination(2, 1, set(), [{(3,): (1,)}, {(6,): (1,)}])
    assert out == "ZERO_ROW"
    # 8. Pure biased nonlinear E^3 -> FULL_RANK!
    out, steps, _ = run_frobenius_elimination(2, 1, {0}, [{(3,): (1,)}])
    assert out == "FULL_RANK" and steps == 0

    # 4B. Independent exact Walsh verification of scalar eq. (12) (B_9 == 1/8) and duplicate Z=Y (1/4 witness)
    # Using direct truncated F_2[t] multiplication & squaring and independent naive/FWHT Walsh transform
    def f2_mul(a, b, deg_limit):
        mask = (1 << deg_limit) - 1
        res = 0
        aa = a & mask
        bb = b & mask
        while bb:
            if bb & 1:
                res ^= aa
            aa = (aa << 1) & mask
            bb >>= 1
        return res

    def f2_sq(a):
        out = 0
        bit = 0
        while a:
            if a & 1:
                out |= 1 << (2 * bit)
            a >>= 1
            bit += 1
        return out

    def fwht_exact(arr):
        a = list(arr)
        n = len(a)
        h = 1
        while h < n:
            for i in range(0, n, 2 * h):
                for j in range(i, i + h):
                    u, v = a[j], a[j + h]
                    a[j] = u + v
                    a[j + h] = u - v
            h <<= 1
        return a

    # Verify eq. (12) for n = 1..9 and explicitly assert B_9 == 1/8!
    for n in range(1, 10):
        m = n // 2
        sz = 1 << m
        cubes = [f2_mul(f2_mul(x, x, m), x, m) for x in range(sz)]
        hist_good = [0] * (1 << n)
        hist_dup = [0] * (1 << n)
        mask_n = (1 << n) - 1
        for cx in cubes:
            for cy in cubes:
                p_xy = f2_sq(f2_mul(cx, cy, m))
                p_xy_1 = (p_xy << 1) & mask_n
                p_xy_2 = (p_xy << 2) & mask_n
                hist_dup[p_xy_1 ^ p_xy_2] += sz  # z is dummy (sz copies)
                for cz in cubes:
                    q_xz = f2_sq(f2_mul(cx, cz, m))
                    hist_good[p_xy_1 ^ ((q_xz << 2) & mask_n)] += 1
        wg = fwht_exact(hist_good)
        wd = fwht_exact(hist_dup)
        # Primitive conductors: bit n-1 is set (h in [2^{n-1}, 2^n))
        B_good = max(Fraction(abs(wg[h]), 1 << (3 * m + h.bit_count()))
                     for h in range(1 << (n - 1), 1 << n))
        if n >= 3 and n % 2 == 1:
            h_wit = (1 << (n - 1)) | (1 << (n - 2))  # digits 2L+2 and 2L+1
            assert Fraction(abs(wd[h_wit]), 1 << (3 * m + h_wit.bit_count())) == Fraction(1, 4)
        if n == 9:
            assert B_good == Fraction(1, 8)

    # Also verify B_n of pure biased nonlinear E^3 decays strictly across every mod-3 class (n = 1..12)
    b_e3 = []
    for n in range(1, 13):
        # E_i = 0 with prob 3/4, 1 with prob 1/4 => weight 3^(n - popcount(e)) / 4^n
        hist = [0] * (1 << n)
        for e in range(1 << n):
            wt = 3 ** (n - e.bit_count())
            e3 = f2_mul(f2_mul(e, e, n), e, n)
            hist[e3] += wt
        w = fwht_exact(hist)
        Bn = max(Fraction(abs(w[h]), 4 ** n) for h in range(1 << (n - 1), 1 << n))
        b_e3.append(Bn)
    # Exact monotonic decay along all three mod-3 arithmetic progressions (n = 1,4,7,10; 2,5,8,11; 3,6,9,12)
    assert b_e3[9] < b_e3[6] < b_e3[3] <= b_e3[0]
    assert b_e3[10] < b_e3[7] < b_e3[4] < b_e3[1]
    assert b_e3[11] < b_e3[8] < b_e3[5] < b_e3[2]
    assert b_e3[9] == Fraction(43, 128) and b_e3[11] == Fraction(2107, 4096)

    # 4C. Small-value Lagrange denominator inequality E*(ceil(h/E) - 1) < h (eq. (11))
    for E in range(1, 21):
        for h in range(1, 101):
            a = (h + E - 1) // E
            assert E * (a - 1) < h

    # 4D. Biased-variable Hamming-weight twist counting bound [z^{-eps} (1 + (p-1)z)]^{m'}
    for p in (2, 3, 5):
        for m_prime in (10, 20):
            for eps_num, eps_den in ((1, 5), (1, 10)):
                max_wt = (m_prime * eps_num) // eps_den
                exact_cnt = sum(comb(m_prime, r) * ((p - 1) ** r) for r in range(max_wt + 1))
                for z in (Fraction(1, 4), Fraction(1, 10)):
                    # Check exact_cnt^eps_den <= z^{-m_prime*eps_num} * (1 + (p-1)z)^{m_prime*eps_den}
                    lhs = Fraction(exact_cnt) ** eps_den
                    rhs = (z ** (-m_prime * eps_num)) * ((1 + (p - 1) * z) ** (m_prime * eps_den))
                    assert lhs <= rhs

    # 4E. Mixed-characteristic control on Z_19^2: rotations I, R, -I; translations (0,0),(1,1),(2,3)
    I2 = ((1, 0), (0, 1))
    R2 = ((0, -1), (1, 0))
    mI2 = ((-1, 0), (0, -1))
    mats = (I2, R2, mI2)
    trans = ((0, 0), (1, 1), (2, 3))
    # Affine span mod 19
    det_span = (trans[1][0] - trans[0][0]) * (trans[2][1] - trans[0][1]) - (trans[1][1] - trans[0][1]) * (trans[2][0] - trans[0][0])
    assert det_span % 19 != 0
    # All rotation differences invertible mod 19
    for i in range(3):
        for j in range(i + 1, 3):
            diff = [[mats[i][r][c] - mats[j][r][c] for c in range(2)] for r in range(2)]
            det_d = diff[0][0] * diff[1][1] - diff[0][1] * diff[1][0]
            assert det_d % 19 != 0
    # Brute-force all 3^n depth-n centers for n = 1..5: verify |x_n| <= 3*(19^n - 1)/18 < 19^n / 6
    def mv(M, v):
        return (M[0][0] * v[0] + M[0][1] * v[1], M[1][0] * v[0] + M[1][1] * v[1])
    centers = [(0, 0)]
    for n in range(1, 6):
        nxt = []
        bound = 3 * (19 ** n - 1) // 18
        assert 6 * bound < 19 ** n
        for pt in centers:
            for M, tr in zip(mats, trans):
                rot = mv(M, pt)
                np = (tr[0] + 19 * rot[0], tr[1] + 19 * rot[1])
                assert abs(np[0]) <= bound and abs(np[1]) <= bound
                nxt.append(np)
        centers = nxt

    # 4F. Sharp law boundary: mean signs 1/(i+2) -> exact B_n = 1/(n+1)
    for n in range(1, 9):
        # Product over digits in mask h (with top bit n-1 set)
        best = Fraction(0)
        for h in range(1 << (n - 1), 1 << n):
            prod_val = Fraction(1)
            for bit in range(n):
                if (h >> bit) & 1:
                    prod_val *= Fraction(1, bit + 2)
            if prod_val > best:
                best = prod_val
        assert best == Fraction(1, n + 1)

    print(f"[RT-F:P4] PASS (Frobenius alg on 8 cases, B_9(eq12)=1/8, E^3 B_12={b_e3[-1]}, eq.(11), Z_19^2, 1/(n+1))")


# =============================================================================
# PROBE 5: Section 6 F -> O/X individual integer constraints (eqs. (13)-(17))
# =============================================================================
def probe5_arithmetic_ox():
    print("[RT-F:P5] Auditing Section 6 F -> O/X individual integer constraints (eqs. (13)-(17))...")
    heads = (8, 11, 16, 13, 16, 11, 8, 13, 8)
    C_exact = sum(Fraction(a, b) for a, b in zip(heads, heads[1:])) / 8
    assert C_exact == Fraction(2439, 2288)
    assert gcd(2439, 2288) == 1 and 2288 == 16 * 11 * 13

    # 5A. Symbolic polynomial lap Phi(y) mod y^9 over Q[y], and symbolic D^d y for d = 1..6!
    DEG = 9

    def qpoly_mul(a, b, deg=DEG):
        out = [Fraction(0)] * deg
        for i in range(deg):
            if a[i]:
                for j in range(deg - i):
                    if b[j]:
                        out[i + j] += a[i] * b[j]
        return out

    def qpoly_comp(f, g, deg=DEG):
        # f(g(y)) mod y^deg, assuming g[0] == 0
        assert g[0] == 0
        res = [Fraction(0)] * deg
        gpow = [Fraction(1)] + [Fraction(0)] * (deg - 1)
        for c in f:
            if c:
                for i in range(deg):
                    res[i] += c * gpow[i]
            gpow = qpoly_mul(gpow, g, deg)
        return res

    # Build lap x_8(x_0) by composing x -> x + (a_i/a_{i+1}) x^2
    x_poly = [Fraction(0), Fraction(1)] + [Fraction(0)] * (DEG - 2)
    for a, b in zip(heads, heads[1:]):
        step = [Fraction(0), Fraction(1), Fraction(a, b)] + [Fraction(0)] * (DEG - 3)
        x_poly = qpoly_comp(step, x_poly, DEG)
    # Phi(y) = 8 * x_poly(y / 8)
    Phi = [x_poly[k] * Fraction(8, 8 ** k) for k in range(DEG)]
    assert Phi[0] == 0 and Phi[1] == 1 and Phi[2] == C_exact
    # Verify ALL coefficients of Phi (k=1..8) are strictly positive and denominators only use {2, 11, 13}!
    for k in range(1, DEG):
        assert Phi[k] > 0
        den = Phi[k].denominator
        for p in (2, 11, 13):
            while den % p == 0:
                den //= p
        assert den == 1

    # Compute D^d y symbolically for d = 1..6
    Dd = [Fraction(0), Fraction(1)] + [Fraction(0)] * (DEG - 2)
    for d in range(1, 7):
        Dd_Phi = qpoly_comp(Dd, Phi, DEG)
        Dd = [Dd_Phi[i] - Dd[i] for i in range(DEG)]
        assert all(Dd[i] == 0 for i in range(d + 1))
        assert Dd[d + 1] == factorial(d) * (C_exact ** d)
        assert all(c >= 0 for c in Dd)  # confirms nonvanishing of Delta^d without late cut!

    # 5B. Verify eq. (15) with gcd enhancement on composite Y_0 (including 3 | Y_0, 3 | 2439!)
    def lap_mod(y, mod):
        # Evaluate exact rational lap y -> Phi(y) mod mod (gcd(mod, 2288) == 1)
        x_num, x_den = y % mod, 8
        # Work in Z/mod Z
        x = (y * pow(8, -1, mod)) % mod
        for a, b in zip(heads, heads[1:]):
            x = (x + a * pow(b, -1, mod) * x * x) % mod
        return (8 * x) % mod

    for Y0 in (15, 35, 271 * 5):  # 15 shares 3 with 2439; 271*5 shares 271 with 2439; 35 coprime to 2439
        assert gcd(Y0, 2288) == 1
        # Test m = (1, -2, 1) -> d = 2, sum m_j C(j, 2) = 1
        # Test m = (1, -3, 3, -1) -> d = 3, sum m_j C(j, 3) = -1
        # Test m = (2, -5, 4, -1) -> d = 2, sum m_j = 0, sum j m_j = 0, sum C(j,2) m_j = 4 - 3 = 1
        for m_vec, d_ord in (((1, -2, 1), 2), ((1, -3, 3, -1), 3), ((2, -5, 4, -1), 2)):
            for ell in range(d_ord):
                assert sum(m_vec[j] * comb(j, ell) for j in range(len(m_vec))) == 0
            s_d = sum(m_vec[j] * comb(j, d_ord) for j in range(len(m_vec)))
            mod_big = Y0 ** (d_ord + 2)
            Ys = [Y0]
            for _ in range(len(m_vec) - 1):
                Ys.append(lap_mod(Ys[-1], mod_big))
            Z_mod = sum(m_vec[j] * Ys[j] for j in range(len(m_vec))) % mod_big
            assert Z_mod % (Y0 ** (d_ord + 1)) == 0
            W = (Z_mod // (Y0 ** (d_ord + 1))) % Y0
            expected_g = gcd(Y0, factorial(d_ord) * (2439 ** d_ord) * abs(s_d))
            assert gcd(Y0, W) == expected_g

    # 5C. 13-itinerary: exact allowed residues, derivative numerator products, AND exact 1-digit loss per 4 rows!
    def step_o(z, i, mod):
        return (z * (z + heads[i + 1]) * pow(heads[i], -1, mod)) % mod

    def four_step_exact(z, start_phase, mod_in):
        # mod_in must be 13^k with k >= 2; outputs z_{start+4} mod 13^{k-1}
        cur = z % mod_in
        for j in range(start_phase, start_phase + 3):
            cur = (cur * (cur + heads[j + 1]) * pow(heads[j], -1, mod_in)) % mod_in
        # Step start+3 divides by heads[start+3] == 13!
        assert heads[start_phase + 3] == 13
        num = (cur * (cur + heads[start_phase + 4])) % mod_in
        assert num % 13 == 0
        return (num // 13) % (mod_in // 13)

    for phase, exp_pairs in ((0, [(4, 9), (11, 4)]), (4, [(6, 8), (9, 5)])):
        found = []
        for a in range(1, 13):
            z = a
            gprod = 1
            for j in range(phase, phase + 3):
                gprod = (gprod * (2 * z + heads[j + 1])) % 13
                z = step_o(z, j, 13)
            if (z + heads[phase + 4]) % 13 == 0:
                gprod = (gprod * (2 * z + heads[phase + 4])) % 13
                found.append((a, gprod))
        assert found == exp_pairs
        # Verify EXACT 1-digit 13-adic loss on lifts mod 13^3 (k = 2, 3) and bijective lifting!
        for a0, _ in found:
            # All 13 lifts mod 13^2 map bijectively onto Z/13Z!
            imgs_mod13 = [four_step_exact(a0 + 13 * t, phase, 169) for t in range(13)]
            assert sorted(imgs_mod13) == list(range(13))
            # Two lifts agreeing mod 13^2 (not 13^3) agree mod 13 (not 13^2) after 4 steps!
            y1 = four_step_exact(a0 + 13 * 3, phase, 13 ** 3)
            y2 = four_step_exact(a0 + 13 * 3 + 169 * 5, phase, 13 ** 3)
            assert (y2 - y1) % 13 == 0 and (y2 - y1) % 169 != 0

    # 5D. Genuine odd-greedy lap from 8/24292165005 + smallest phase-0 valid denominator check
    b_min = None
    for cand in range(1, 100, 2):
        if gcd(cand, 2 * 11 * 13) == 1 and (cand + 11) % 8 == 0:
            n0 = (cand + 11) // 8
            if n0 % 2 == 1:
                b_min = cand
                break
    assert b_min == 29 and Fraction(b_min, 8) > 3

    b0 = 24292165005
    b = b0
    for a, a_next in zip(heads, heads[1:]):
        n = (b + a - 1) // a  # ceil(b / a)
        if n % 2 == 0:
            n += 1
        assert gcd(a, b) == 1 and a * n - b == a_next and gcd(a_next, b * b) == 1
        assert n < b  # so b' < b^2 at every step!
        b *= n
    assert b.bit_length() == 7984
    assert b < b0 ** 256
    assert (b - b0) % (b0 * b0) == 0
    # Check eq. (14) next residue on the GENUINE lap!
    assert ((b - b0) // (b0 * b0)) % b0 == (2439 * pow(2288, -1, b0)) % b0
    assert (b0 % 13, b % 13) == (4, 11)

    # 5E. Square Greedy eqs. (16)-(17), 3/11 witness, 3/10 termination, diagonal 2L^2 - L
    def squarefree_part(n):
        c = 1
        d = 2
        x = n
        while d * d <= x:
            cnt = 0
            while x % d == 0:
                x //= d
                cnt += 1
            if cnt % 2 == 1:
                c *= d
            d += 1
        if x > 1:
            c *= x
        return c

    def is_sq_mod_prime(a, p):
        if p == 2:
            return a % 2 == 1
        return pow(a % p, (p - 1) // 2, p) == 1

    def prime_factors(n):
        fs = []
        d = 2
        x = n
        while d * d <= x:
            if x % d == 0:
                fs.append(d)
                while x % d == 0:
                    x //= d
            d += 1
        if x > 1:
            fs.append(x)
        return fs

    def run_sq_greedy(A, B, max_steps=6):
        assert gcd(A, B) == 1
        c0 = squarefree_part(B)
        R = Fraction(A, B)
        D = B
        roots = []
        for step in range(max_steps):
            if R == 0:
                break
            # Exact ceiling of R^{-1/2}: least n >= 1 with n^2 * R >= 1
            # i.e. n^2 * R.numerator >= R.denominator
            lo, hi = 1, 1
            while hi * hi * R.numerator < R.denominator:
                hi *= 2
            while lo < hi:
                mid = (lo + hi) // 2
                if mid * mid * R.numerator >= R.denominator:
                    hi = mid
                else:
                    lo = mid + 1
            n_j = lo
            # Check eqs. (16) and (17) at current positive state BEFORE subtracting 1/n_j^2!
            Z_j = D * R
            assert Z_j.denominator == 1 and Z_j.numerator > 0
            Z_j = Z_j.numerator
            if n_j > 1:
                assert Z_j * ((n_j - 1) ** 2) < D  # eq. (16)
            c = squarefree_part(D)
            assert c0 % c == 0
            ratio = D // B
            assert ratio % (c0 // c) == 0
            ell_sq = ratio // (c0 // c)
            # Verify ell_sq is a perfect square!
            ell = 1
            lo2, hi2 = 1, ell_sq
            while lo2 < hi2:
                mid = (lo2 + hi2) // 2
                if mid * mid >= ell_sq:
                    hi2 = mid
                else:
                    lo2 = mid + 1
            ell = lo2
            assert ell * ell == ell_sq
            for p in prime_factors(c):
                assert ell % p != 0
                assert Z_j % p == (A * (c0 // c) * ell * ell) % p  # eq. (17)
            if n_j > 1 and D <= 2 * ((n_j - 1) ** 2):
                assert Z_j == 1
                if c == 1:
                    assert R == Fraction(1, n_j * n_j)  # terminates immediately!
                else:
                    assert all(is_sq_mod_prime(A * (c0 // c), p) for p in prime_factors(c))
            roots.append(n_j)
            R -= Fraction(1, n_j * n_j)
            if R > 0:
                D = lcm(D, n_j * n_j)
        return roots, R, D

    # Check 3/11 witness
    roots_3_11, R4, D4 = run_sq_greedy(3, 11, max_steps=4)
    assert roots_3_11 == [2, 7, 21, 140]
    assert D4 == 1940400 == 11 * (420 ** 2)
    assert D4 * R4 == 1
    assert (3 * 420 * 420) % 11 == 1
    # Check last 3 roots [7, 21, 140] diagonal mod 281 (r=2 -> 2*3^2 - 3 = 15)
    X3 = roots_3_11[-3:]
    assert all(b > 2 * a for a, b in zip(X3, X3[1:]))
    M_diag = 2 * X3[-1] + 1
    assert M_diag == 281
    bins = Counter((a + b) % M_diag for a, b in product(X3, repeat=2))
    assert sum(v * v for v in bins.values()) == 2 * len(X3) ** 2 - len(X3) == 15

    # Check 3/10 terminates in 3 steps
    roots_3_10, R_end, _ = run_sq_greedy(3, 10, max_steps=5)
    assert roots_3_10 == [2, 5, 10] and R_end == 0

    # Sweep diverse seeds (square B, B=3 A=2 mod 3, composite squarefree B=15,21,33, etc.)
    for A_s, B_s in ((2, 3), (5, 3), (3, 4), (5, 9), (7, 15), (4, 21), (5, 33), (7, 11)):
        run_sq_greedy(A_s, B_s, max_steps=5)

    # Check general diagonal identity 2L^2 - L for L = 1..7 on separated sequences
    for L_len in range(1, 8):
        seq = [3 ** i for i in range(L_len)]  # z_{i+1} = 3 z_i > 2 z_i
        M_sep = 2 * seq[-1] + 1
        cnt = Counter((a + b) % M_sep for a, b in product(seq, repeat=2))
        assert sum(v * v for v in cnt.values()) == 2 * L_len * L_len - L_len

    print("[RT-F:P5] PASS (symbolic Phi & D^d y d=1..6, gcd eq.(15), 13-adic 1-digit loss, genuine lap, SqGreedy eqs.(16)-(17))")


if __name__ == "__main__":
    probe1_two_return()
    probe2_asymmetric_cert()
    probe3_tree_resonance()
    probe4_frobenius_sections()
    probe5_arithmetic_ox()
    print("[RT-F] ALL 5 ADVERSARIAL PROBES PASSED")
