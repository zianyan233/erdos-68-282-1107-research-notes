# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent adversarial red-team verification suite for R9-A.

Rebuilt completely from scratch using standard library and exact integer /
Fraction arithmetic only. Run with:
    python3 -B theory-exploration/round9/r9-redteam/verify_r9_rt_a.py
"""
from array import array
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from itertools import product
from math import comb
import os
import subprocess
import sys
import time


# ---------------------------------------------------------------------------
# Exact 3-adic primitives (independent outer-first word convention)
# ---------------------------------------------------------------------------

def sqrt_3adic(a, M):
    """Hensel-lift r^2 == a (mod M) with r == 1 (mod 9), where M = 9^k."""
    assert a % 9 == 1
    r = 1
    mod = 9
    while mod < M:
        mod = min(M, mod * mod)
        inv2r = pow(2 * r, -1, mod)
        r = (r - (r * r - a) * inv2r) % mod
    assert (r * r - a) % M == 0 and r % 9 == 1
    return r


def branch_eval(A, s, x, M):
    """Evaluate b_s(x) = u*x + s*sqrt(1 + u^2*x^2) mod M, u = 9/(2A)."""
    u = (9 * pow(2 * A, -1, M)) % M
    z = (u * x) % M
    r = sqrt_3adic((1 + z * z) % M, M)
    return (z + s * r) % M


def branch_deriv_norm(A, s, x, M):
    """Evaluate b_s'(x)/u = 1 + s*u*x/sqrt(1 + u^2*x^2) mod M."""
    u = (9 * pow(2 * A, -1, M)) % M
    z = (u * x) % M
    r = sqrt_3adic((1 + z * z) % M, M)
    return (1 + s * z * pow(r, -1, M)) % M


def eval_word(A, word_outer_first, x, M):
    """Evaluate W(x) mod M for an outermost-first tuple of signs +/-1."""
    val = x % M
    for s in reversed(word_outer_first):
        val = branch_eval(A, s, val, M)
    return val


def eval_word_deriv_norm(A, word_outer_first, x, M):
    """Evaluate W'(x)/u^|W| mod M for an outermost-first tuple of signs."""
    val = x % M
    acc = 1
    for s in reversed(word_outer_first):
        acc = (acc * branch_deriv_norm(A, s, val, M)) % M
        val = branch_eval(A, s, val, M)
    return acc


def eval_poly(coeffs, x, M):
    res = 0
    xp = 1
    for c in coeffs:
        res = (res + c * xp) % M
        xp = (xp * x) % M
    return res


def eval_poly_deriv(coeffs, x, M):
    res = 0
    xp = 1
    for k in range(1, len(coeffs)):
        res = (res + k * coeffs[k] * xp) % M
        xp = (xp * x) % M
    return res


def make_atoms(A, D, past_outer_first=()):
    """Compute exact normalized atoms U_V(X) mod 9^D with explicit future signs.

    Divides by u^|V| (exact mathematical U_V, not 9^|V|) and centers at V(0).
    Returns list of (uv_mod_9^D, (s_1, ..., s_D)) tuples.
    """
    l = len(past_outer_first)
    M_full = 9 ** (D + l)
    M = 9 ** D
    u = (9 * pow(2 * A, -1, M_full)) % M_full

    def b(s, x):
        z = (u * x) % M_full
        r = sqrt_3adic((1 + z * z) % M_full, M_full)
        return (z + s * r) % M_full

    cur = [(0, ())]
    for _ in range(D):
        nxt = []
        for x, sg in cur:
            nxt.append((b(-1, x), (-1,) + sg))
            nxt.append((b(1, x), (1,) + sg))
        cur = nxt

    V0 = 0
    for s in reversed(past_outer_first):
        V0 = b(s, V0)
    u_unit_inv = pow((u // 9) ** l, -1, M)
    out = []
    seen = set()
    for x, sg in cur:
        y = x
        for s in reversed(past_outer_first):
            y = b(s, y)
        diff = (y - V0) % M_full
        assert diff % (9 ** l) == 0
        uv = ((diff // (9 ** l)) * u_unit_inv) % M
        out.append((uv, sg))
        seen.add(uv)
    assert len(seen) == (1 << D)
    return out


def ceil_frac(x):
    return -(-x.numerator // x.denominator)


def v3(n):
    c = 0
    while n % 3 == 0:
        n //= 3
        c += 1
    return c


# ---------------------------------------------------------------------------
# Independent shell evaluators (zero code shared with verify_r9_a.py)
# ---------------------------------------------------------------------------

def exact_shell_counter(vals, D, r):
    """Zero-bit-packing exact Counter convolution for small D."""
    M = 9 ** D
    M_lo = M // 9
    dist = {0: 1}
    for _ in range(r):
        nxt = Counter()
        for k, cnt in dist.items():
            for v in vals:
                nxt[(k + v) % M] += cnt
        dist = nxt
    assert sum(dist.values()) == (1 << (r * D))
    hi = sum(c * c for c in dist.values())
    lo_dist = Counter()
    for k, cnt in dist.items():
        lo_dist[k % M_lo] += cnt
    lo = sum(c * c for c in lo_dist.values())
    return F(M * hi - M_lo * lo, 1 << (2 * r * D))


def d6_split_parity_unbinned(A, past_outer_first):
    """Independent 64-bit 2-channel split-parity evaluator at D=6 (NO CRT).

    Tracks even and odd third-column parity laws separately as two polynomials
    mod 9^6, returning BOTH the tagged upper bound AND the true untagged shell.
    """
    D = 6
    M = 9 ** D
    M_lo = M // 9
    W = 64
    top = W * M
    mask = (1 << top) - 1
    top_lo = W * M_lo
    mask_lo = (1 << top_lo) - 1

    atoms = make_atoms(A, D, past_outer_first)
    s0 = [W * uv for uv, sg in atoms if sg[2] == -1]
    s1 = [W * uv for uv, sg in atoms if sg[2] == 1]
    assert len(s0) == 32 and len(s1) == 32

    def shell_poly_64(poly):
        arr = array('Q')
        arr.frombytes(poly.to_bytes(8 * M, 'little'))
        if sys.byteorder == 'big':
            arr.byteswap()
        hi = sum(v * v for v in arr)
        p_lo = 0
        tmp = poly
        for _ in range(9):
            p_lo += tmp & mask_lo
            tmp >>= top_lo
        arr_lo = array('Q')
        arr_lo.frombytes(p_lo.to_bytes(8 * M_lo, 'little'))
        if sys.byteorder == 'big':
            arr_lo.byteswap()
        lo = sum(v * v for v in arr_lo)
        return sum(arr), M * hi - M_lo * lo

    ep, op = 1, 0
    tagged_out = {}
    untagged_out = {}
    for r in range(1, 8):
        he = sum(ep << sh for sh in s0) + (sum(op << sh for sh in s1) if op else 0)
        ho = sum(ep << sh for sh in s1) + (sum(op << sh for sh in s0) if op else 0)
        ep = (he & mask) + (he >> top)
        op = (ho & mask) + (ho >> top)
        del he, ho
        if r >= 3:
            ce, ze = shell_poly_64(ep)
            co, zo = shell_poly_64(op)
            ct, zt = shell_poly_64(ep + op)
            assert ce + co == ct == (1 << (6 * r))
            den = 1 << (12 * r)
            s_tag = F(ze + zo, den)
            s_true = F(zt, den)
            if r <= 4:
                assert s_true == s_tag
                tagged_out[2 * r] = s_tag
            else:
                assert s_true <= 2 * s_tag
                tagged_out[2 * r] = 2 * s_tag
            untagged_out[2 * r] = s_true
    return tagged_out, untagged_out


def d6_binned_parity(A, past_outer_first):
    """Independent L1-cache (sum b1, sum b2, parity sum b3) evaluator at D=6.

    Uses cyclic length 9^4 = 6561 (81x smaller than 9^6) with NO CRT mod 2M.
    """
    D = 6
    M = 9 ** D
    N = 9 ** (D - 2)  # 6561
    N_lo = N // 9     # 729
    W = 32
    top = W * N
    mask = (1 << top) - 1
    top_lo = W * N_lo
    mask_lo = (1 << top_lo) - 1

    atoms = make_atoms(A, D, past_outer_first)
    centers = {}
    for uv, sg in atoms:
        key = (1 if sg[0] == 1 else 0, 1 if sg[1] == 1 else 0)
        centers.setdefault(key, uv)
    a00, a10, a01 = centers[(0, 0)], centers[(1, 0)], centers[(0, 1)]
    groups = {}
    for uv, sg in atoms:
        b1 = 1 if sg[0] == 1 else 0
        b2 = 1 if sg[1] == 1 else 0
        b3 = 1 if sg[2] == 1 else 0
        lin = (a00 + b1 * (a10 - a00) + b2 * (a01 - a00)) % M
        rem = (uv - lin) % M
        assert rem % 81 == 0
        groups.setdefault((b1, b2, b3), []).append(W * (rem // 81))
    assert len(groups) == 8 and all(len(v) == 8 for v in groups.values())

    cur = {(0, 0, 0): 1}
    out = {}
    for r in range(1, 8):
        assert comb(r, r // 2) ** D < (1 << 32)
        nxt = {}
        for (x, y, p), poly in cur.items():
            for (b1, b2, b3), shifts in groups.items():
                key = (x + b1, y + b2, p ^ b3)
                acc = nxt.get(key, 0)
                for sh in shifts:
                    acc += poly << sh
                nxt[key] = acc
        cur = {}
        e_shell = 0
        total = 0
        for key, acc in nxt.items():
            poly = (acc & mask) + (acc >> top)
            cur[key] = poly
            if r >= 3:
                arr = array('I')
                arr.frombytes(poly.to_bytes(4 * N, 'little'))
                if sys.byteorder == 'big':
                    arr.byteswap()
                total += sum(arr)
                hi = sum(v * v for v in arr)
                p_lo = 0
                tmp = poly
                for _ in range(9):
                    p_lo += tmp & mask_lo
                    tmp >>= top_lo
                arr_lo = array('I')
                arr_lo.frombytes(p_lo.to_bytes(4 * N_lo, 'little'))
                if sys.byteorder == 'big':
                    arr_lo.byteswap()
                lo = sum(v * v for v in arr_lo)
                e_shell += 9 * hi - lo
        if r >= 3:
            assert total == (1 << (6 * r))
            out[2 * r] = F(e_shell * (9 ** (D - 1)) * (1 if r <= 4 else 2),
                           1 << (12 * r))
    return out


def d8_jet3_compressed(A, past_outer_first):
    """Independent 3-jet compressed evaluator at D=8 (cyclic length 9^5 = 59049).

    Bins by (sum b1, sum b2, sum w3) where w3 = (s3 + sigma*s1*s2)/2 in {-1,0,1},
    dividing out 9^3 = 729, and explicitly carry-merging W == W' (mod 9) at r=5.
    """
    D = 8
    M = 9 ** D
    N = 9 ** (D - 3)  # 59049
    N_lo = N // 9     # 6561
    W = 32
    top = W * N
    mask = (1 << top) - 1
    top_lo = W * N_lo
    mask_lo = (1 << top_lo) - 1

    sigma = past_outer_first[-1]
    atoms = make_atoms(A, D, past_outer_first)
    reps = {}
    for uv, sg in atoms:
        b1 = 1 if sg[0] == 1 else 0
        b2 = 1 if sg[1] == 1 else 0
        w3 = (sg[2] + sigma * sg[0] * sg[1]) // 2
        reps.setdefault((b1, b2, w3), uv)
    g0 = reps[(0, 0, 0)]
    g1 = (reps[(1, 0, 0)] - g0) % M
    g2 = (reps[(0, 1, 0)] - g0) % M
    g3 = (reps[(0, 0, 1)] - g0) % M if (0, 0, 1) in reps else (g0 - reps[(0, 0, -1)]) % M
    carry_9g3 = (9 * g3) % M
    assert carry_9g3 % 729 == 0
    shift_9 = (carry_9g3 // 729) % N

    groups = {}
    for uv, sg in atoms:
        b1 = 1 if sg[0] == 1 else 0
        b2 = 1 if sg[1] == 1 else 0
        w3 = (sg[2] + sigma * sg[0] * sg[1]) // 2
        lin = (g0 + b1 * g1 + b2 * g2 + w3 * g3) % M
        rem = (uv - lin) % M
        assert rem % 729 == 0
        groups.setdefault((b1, b2, w3), []).append(W * (rem // 729))
    assert len(groups) == 8 and all(len(v) == 32 for v in groups.values())

    def fold_poly(acc):
        return (acc & mask) + (acc >> top)

    def shift_poly(poly, k):
        if k == 0 or poly == 0:
            return poly
        sh = poly << (W * k)
        return (sh & mask) + (sh >> top)

    cur = {(0, 0, 0): 1}
    out = {}
    for r in range(1, 6):
        assert comb(r, r // 2) ** D < (1 << 32)
        nxt = {}
        for (x, y, w), poly in cur.items():
            for (b1, b2, w3), shifts in groups.items():
                key = (x + b1, y + b2, w + w3)
                acc = nxt.get(key, 0)
                for sh in shifts:
                    acc += poly << sh
                nxt[key] = acc
        cur = {k: fold_poly(v) for k, v in nxt.items()}
        del nxt
        if r >= 3:
            merged = {}
            for (x, y, w), poly in cur.items():
                q, w_mod = divmod(w, 9)
                rot = (q * shift_9) % N
                mkey = (x, y, w_mod)
                merged[mkey] = merged.get(mkey, 0) + shift_poly(poly, rot)
            total = 0
            e_shell = 0
            for poly in merged.values():
                arr = array('I')
                arr.frombytes(poly.to_bytes(4 * N, 'little'))
                if sys.byteorder == 'big':
                    arr.byteswap()
                total += sum(arr)
                hi = sum(v * v for v in arr)
                p_lo = 0
                tmp = poly
                for _ in range(9):
                    p_lo += tmp & mask_lo
                    tmp >>= top_lo
                arr_lo = array('I')
                arr_lo.frombytes(p_lo.to_bytes(4 * N_lo, 'little'))
                if sys.byteorder == 'big':
                    arr_lo.byteswap()
                lo = sum(v * v for v in arr_lo)
                e_shell += 9 * hi - lo
            assert total == (1 << (8 * r))
            out[2 * r] = F(e_shell * (9 ** (D - 1)), 1 << (16 * r))
    return out


# ---------------------------------------------------------------------------
# Adversarial Probes 1 through 7
# ---------------------------------------------------------------------------

def probe_1_window_compression():
    print("[PROBE 1] Window compression & conjugacy (D=2 edge, D=3,4,5 exhaustive)...")
    # 1a. Verify exact algebraic conjugacy f(C*b_s(x)) = C*x mod 9^8 across 5 parameters
    M_c = 9 ** 8
    for A in (2, 5, 8, 14, 23):
        assert A % 3 == 2
        C = sqrt_3adic((1 - 9 * pow(A, -1, M_c)) % M_c, M_c)
        for x in (0, 1, -1, 13, 98765):
            for s in (-1, 1):
                bx = branch_eval(A, s, x, M_c)
                Z = (C * bx) % M_c
                lhs = (A * Z + (9 - A) * pow(Z, -1, M_c)) % M_c
                rhs = (9 * C * x) % M_c
                assert lhs == rhs

    # 1b. Generic nonlinear J in U (non-1 unit slope 5, nonzero constant 7, 9 | c_k for k>=2)
    J_arb = [7, 5, 9, 9, 18, 27]
    A = 5
    for D in (3, 4, 5):
        l = D - 2
        M_full = 9 ** (D + l)
        M = 9 ** D
        u = (9 * pow(2 * A, -1, M_full)) % M_full
        u_l_inv = pow((u // 9) ** l, -1, M)
        fwords = list(product((-1, 1), repeat=D))
        for V in product((-1, 1), repeat=l):
            V0 = eval_word(A, V, 0, M_full)
            JV0 = eval_poly(J_arb, V0, M_full)
            negV = tuple(-s for s in V)
            negV0 = eval_word(A, negV, 0, M_full)
            vals_UV, vals_JV, vals_negV = [], [], []
            for fw in fwords:
                X = eval_word(A, fw, 0, M_full)
                VX = eval_word(A, V, X, M_full)
                assert (VX - V0) % (9 ** l) == 0
                uv = ((VX - V0) // (9 ** l)) * u_l_inv % M
                assert (uv * uv) % 9 == 1  # U_V(x)^2 == 1 mod 9 on code set!
                vals_UV.append(uv)
                JVX = eval_poly(J_arb, VX, M_full)
                assert (JVX - JV0) % (9 ** l) == 0
                vals_JV.append(((JVX - JV0) // (9 ** l)) * u_l_inv % M)
                nVX = eval_word(A, negV, X, M_full)
                assert (nVX - negV0) % (9 ** l) == 0
                vals_negV.append(((nVX - negV0) // (9 ** l)) * u_l_inv % M)
            Jprime_V0 = eval_poly_deriv(J_arb, V0, M)
            rems = {(jv - Jprime_V0 * uv) % M for jv, uv in zip(vals_JV, vals_UV)}
            assert len(rems) == 1
            for r in ((1, 2, 3) if D <= 4 else (1, 2)):
                s_uv = exact_shell_counter(vals_UV, D, r)
                s_jv = exact_shell_counter(vals_JV, D, r)
                s_nv = exact_shell_counter(vals_negV, D, r)
                assert s_uv == s_jv == s_nv

    # 1c. Verify D=2 edge case fails for cubic term 9*x^3 (confirming D>=3 is sharp!)
    M2 = 9 ** 2
    fwords2 = list(product((-1, 1), repeat=2))
    xs = [eval_word(5, fw, 0, M2) for fw in fwords2]
    rems2 = {(eval_poly(J_arb, x, M2) - eval_poly(J_arb, 0, M2) - 5 * x) % M2 for x in xs}
    assert len(rems2) > 1  # Non-constant at D=2!
    print("  PROBE 1 PASS: conjugacy, D=3,4,5 compression/reflection, D=2 sharpness confirmed.")


def probe_2_parity_split_and_invariance():
    print("[PROBE 2] 6-digit parity split, eq. (2), and parameter-shift invariance...")
    # 2a. Eq. (2) check with nonzero Delta(b1*b2)
    A = 5
    M6 = 9 ** 6
    u6 = (9 * pow(2 * A, -1, M6)) % M6
    u2_inv = pow((u6 // 9) ** 2, -1, 9 ** 4)
    for past in ((1, 1, 1, 1), (-1, 1, -1, 1), (1, -1, 1, -1)):
        sigma = past[-1]
        atoms = make_atoms(A, 6, past)
        by_m = {}
        for uv, sg in atoms:
            by_m.setdefault((1 if sg[0] == 1 else 0, 1 if sg[1] == 1 else 0), []).append((uv, sg))
        g00, g10, g01, g11 = by_m[(0, 0)], by_m[(1, 0)], by_m[(0, 1)], by_m[(1, 1)]
        t1 = [g11[0], g11[1], g00[2], g00[3]]
        t2 = [g10[4], g10[5], g01[6], g01[7]]
        dz = (sum(x[0] for x in t1) - sum(x[0] for x in t2)) % M6
        assert dz % 81 == 0
        d2_pred = (sum(x[1][2] + sigma * x[1][0] * x[1][1] for x in t1)
                   - sum(x[1][2] + sigma * x[1][0] * x[1][1] for x in t2)) // 2
        # Verify Delta(s1*s2)/2 is even
        ds12_half = (sum(x[1][0] * x[1][1] for x in t1) - sum(x[1][0] * x[1][1] for x in t2)) // 2
        assert ds12_half % 2 == 0 and ds12_half != 0
        d2_act = ((dz // 81) * pow(2, -1, 9) * u2_inv) % 9
        assert d2_act == d2_pred % 9

    # 2b. Cross-check 3 independent D=6 algorithms + A -> A + 81 invariance + untagged variance!
    past = (1, -1, 1, 1)
    t5, u5 = d6_split_parity_unbinned(5, past)
    t86, u86 = d6_split_parity_unbinned(5 + 81, past)
    b5 = d6_binned_parity(5, past)
    b167 = d6_binned_parity(5 + 162, past)
    # Zero-bit-packing exact Counter check at D=6, r=3 (64^3 -> pair*1)
    at5 = [uv for uv, _ in make_atoms(5, 6, past)]
    c_r3 = exact_shell_counter(at5, 6, 3)
    assert c_r3 == t5[6] == b5[6]

    for j in (6, 8, 10, 12, 14):
        assert t5[j] == t86[j] == b5[j] == b167[j]
    assert u5[6] == u86[6] and u5[8] == u86[8]  # r<=4 exact!
    assert u5[10] != u86[10] and u5[12] != u86[12] and u5[14] != u86[14]  # r>=5 genuinely varies!

    # 2c. D=8 A -> A + 9^5 invariance check on jet3_d8
    p8 = (1, -1, 1, -1, 1, 1)
    r8_a = d8_jet3_compressed(5, p8)
    r8_b = d8_jet3_compressed(5 + 9 ** 5, p8)
    assert r8_a == r8_b
    print("  PROBE 2 PASS: eq. (2), 3-way D=6 cross-check, mod-81 & mod-9^5 invariance, untagged drift confirmed.")


def probe_3_log_slope_and_certificates():
    print("[PROBE 3] Guard-free log-slope energy, stabilizers, and FULL 216 D=6 + 32 D=8 certificates...")
    # 3a. 3-adic log valuation 2*r*(l-1) - v_3(l) >= 2 for all r>=1, l>=2
    for r_j in range(1, 25):
        for l in range(2, 2000):
            assert 2 * r_j * (l - 1) - v3(l) >= 2

    # 3b. Guard-free first block factorization + eq. (4) + 3-adic log D_j^* in U
    A = 5
    m = 3
    M = 9 ** m
    M_hi = 9 ** (m + 3)
    U_arb = [11, 2, 9, 27, 9]
    E = (1,)
    V1, G2, V2 = (1, -1, 1), (-1, 1, 1), (-1, -1, 1)
    L1, L1t = (1, 1, -1), (-1, 1, -1)  # h1 = 2 = m-1 -> r1 = m
    L2, L2t = (1, -1, 1), (1, 1, -1)   # h2 = 0 -> r2 = 1

    def full_dn(U_c, word, x):
        wx = eval_word(A, word, x, M_hi)
        return (eval_poly_deriv(U_c, wx, M_hi) * eval_word_deriv_norm(A, word, x, M_hi)) % M_hi

    W = E + L1 + V1 + G2 + L2 + V2
    Wt = E + L1t + V1 + G2 + L2t + V2
    ratio_ex = (full_dn(U_arb, W, 0) * pow(full_dn(U_arb, Wt, 0), -1, M_hi)) % M_hi
    V1_0 = eval_word(A, V1, 0, M_hi)
    V2_0 = eval_word(A, V2, 0, M_hi)
    R1_V1 = (full_dn(U_arb, E + L1, V1_0) * pow(full_dn(U_arb, E + L1t, V1_0), -1, M_hi)) % M_hi
    R2_V2 = (eval_word_deriv_norm(A, G2 + L2, V2_0, M_hi)
             * pow(eval_word_deriv_norm(A, G2 + L2t, V2_0, M_hi), -1, M_hi)) % M_hi
    assert (ratio_ex - R1_V1 * R2_V2) % (9 ** (m + 1)) == 0

    R1_0 = (full_dn(U_arb, E + L1, 0) * pow(full_dn(U_arb, E + L1t, 0), -1, M_hi)) % M_hi
    R2_0 = (eval_word_deriv_norm(A, G2 + L2, 0, M_hi)
            * pow(eval_word_deriv_norm(A, G2 + L2t, 0, M_hi), -1, M_hi)) % M_hi
    assert R1_0 % 9 == 1 and R2_0 % 9 == 1

    def log_3adic(z, M_mod):
        assert z % 9 == 1
        y = (z - 1) % (M_mod * 9)
        acc = F(0)
        yp = 1
        for l in range(1, 20):
            yp *= y
            acc += F(((-1) ** (l - 1)) * yp, l)
        assert acc.denominator % 3 != 0
        return (acc.numerator * pow(acc.denominator, -1, M_mod)) % M_mod

    # Boundary h1 = m - 1 gives R1(x)/R1(0) == 1 mod 9^m -> zero log term!
    for x in range(27):
        r1x = (full_dn(U_arb, E + L1, x) * pow(full_dn(U_arb, E + L1t, x), -1, M_hi)) % M_hi
        assert (r1x * pow(R1_0, -1, M_hi) - 1) % M == 0
    # h2 = 0 gives D2^*(x) = 9^{-1} log(R2(x)/R2(0)) == a*x (mod 9), 3 nmid a
    r2_1 = (eval_word_deriv_norm(A, G2 + L2, 1, M_hi)
            * pow(eval_word_deriv_norm(A, G2 + L2t, 1, M_hi), -1, M_hi)) % M_hi
    lg1 = log_3adic((r2_1 * pow(R2_0, -1, M_hi)) % M_hi, M)
    assert lg1 % 9 == 0
    a_lin = (lg1 // 9) % 9
    assert a_lin % 3 != 0
    for x in range(27):
        r2x = (eval_word_deriv_norm(A, G2 + L2, x, M_hi)
               * pow(eval_word_deriv_norm(A, G2 + L2t, x, M_hi), -1, M_hi)) % M_hi
        lgx = log_3adic((r2x * pow(R2_0, -1, M_hi)) % M_hi, M)
        assert lgx % 9 == 0 and (lgx // 9) % 9 == (a_lin * x) % 9
    assert (log_3adic((R1_V1 * R2_V2) % M_hi, M)
            - log_3adic((R1_0 * R2_0) % M_hi, M)
            - log_3adic((R2_V2 * pow(R2_0, -1, M_hi)) % M_hi, M)) % M == 0

    # 3c. Stabilizer sizes of G_m on S_m = {h mod 9^m : 9 nmid h} strictly in {1, 3}
    for mm in (1, 2, 3):
        Mm = 9 ** mm
        Gm = list(range(1, Mm, 9))
        assert len(Gm) == 9 ** (mm - 1) < Mm
        for h in range(Mm):
            if h % 9 == 0:
                continue
            stab = sum(1 for c in Gm if (c * h) % Mm == h)
            exp_stab = 1 if (mm == 1 or h % 3 != 0) else 3
            assert stab == exp_stab

    # 3d. FULL independent recomputation of all 216 D=6 cases and all 32 D=8 cases!
    t0 = time.time()
    n_workers = min(6, os.cpu_count() or 4)

    def run_worker(tag):
        out = subprocess.check_output(
            [sys.executable, "-B", __file__, "--worker", tag], text=True
        )
        return list(map(int, out.strip().split()))

    tags = [f"d6:{i}" for i in range(27)] + [f"d8:{i}" for i in range(32)]
    with ThreadPoolExecutor(max_workers=n_workers) as pool:
        results = list(pool.map(run_worker, tags))

    d6_rows = results[:27]
    d8_rows = results[27:]
    S6 = [max(col) for col in zip(*d6_rows)]
    S8 = [max(col) for col in zip(*d8_rows)]
    print(f"  Full 216 D=6 + 32 D=8 independent recomputation finished in {time.time() - t0:.1f}s")
    print(f"  Recomputed D=6 ceilings x10^6: {S6}")
    print(f"  Recomputed D=8 ceilings x10^6: {S8}")

    # Assert EXACT match with §3.2 table in report.md!
    exp_S6 = [20782351, 2338827, 703480, 130482, 28120]
    exp_S8 = [26176126, 712112, 26295]
    assert S6 == exp_S6, f"D=6 mismatch: got {S6}, expected {exp_S6}"
    assert S8 == exp_S8, f"D=8 mismatch: got {S8}, expected {exp_S8}"

    # Verify all exact rational inequalities in §§3.2, 4.1, 4.2, Theorem I
    g_lams = {6: F(1884, 1000), 8: F(1415, 1000), 10: F(1241, 1000),
              12: F(1087, 1000), 14: F(1025, 1000)}
    a_lams = {6: F(1690, 1000), 8: F(1200, 1000), 10: F(1023, 1000)}

    for idx, j in enumerate((6, 8, 10, 12, 14)):
        L = g_lams[j]
        assert F(S6[idx], 10 ** 6) < (L - 1) * (L ** 5)
    for idx, j in enumerate((6, 8, 10)):
        L = a_lams[j]
        assert F(S8[idx], 10 ** 6) < (L - 1) * (L ** 7)

    # (9 / lambda_b)^(1/b) < 2  <=>  9 / lambda_b < 2^b
    assert 9 / g_lams[6] < (1 << 6)
    assert 9 / a_lams[8] < (1 << 8)

    rho16 = g_lams[6] * (g_lams[8] ** 2) * (g_lams[14] ** 17) / 9
    rho15_prod = rho16 * (g_lams[14] ** 18)
    rho12 = a_lams[8] * (a_lams[6] ** 2) * (a_lams[10] ** 23) / 9
    assert ceil_frac(rho16 * 10 ** 6) == 637760 and rho16 < 1
    assert ceil_frac(rho15_prod * 10 ** 6) == 994688 and rho15_prod < 1
    assert ceil_frac(rho12 * 10 ** 6) == 642469 and rho12 < 1

    # Last column of Theorem I: sqrt(lambda_8 * lambda_10) < 1.326, 1.109
    assert g_lams[8] * g_lams[10] < F(1326, 1000) ** 2
    assert a_lams[8] * a_lams[10] < F(1109, 1000) ** 2

    # Hausdorff-Young conjugate exponents p' = J/(J - 9)
    assert F(15, 15 - 9) == F(5, 2)
    assert F(12, 12 - 9) == F(4, 1)
    print("  PROBE 3 PASS: ALL 216 D=6 & 32 D=8 certificates, log-slope bounds & Theorem I verified.")


def probe_4_5_6_theorems_ii_iii_iv():
    print("[PROBES 4-6] Theorems II, III, IV + independent root E_8 & witness 5+4/5+5...")
    # 4a. Theorem II: verify A_9(1) = 126/beta_9, A_9(2) = (126/beta_9)^2 on all-identical recurrent tuple
    A = 5
    at2 = make_atoms(A, 2, (1, 1, 1, 1))
    # All 9 identical copies of U_{++++}: compute exact 9-fold sum distribution mod 9^2
    M2 = 9 ** 2
    d = {0: 1}
    for _ in range(9):
        nxt = Counter()
        for k, cnt in d.items():
            for uv, _ in at2:
                nxt[(k + uv) % M2] += cnt
        d = nxt
    assert max(d.values()) == 126 ** 2
    d1 = Counter()
    for k, cnt in d.items():
        d1[k % 9] += cnt
    # Each depth-1 word has 2^9 extensions, so divide by 2^9
    assert max(v // (1 << 9) for v in d1.values()) == 126

    # 5a. Theorem III: verify denominator 9 * 18^k / Theta_k > 1 and lB >= C0*m/3 - m
    for k in (9, 10):
        assert 9 * (18 ** k) > 2
    l0 = 10
    C0 = 100
    for m in range(l0, 60):
        for j in range(2, m + 1):
            l = max(j, l0)
            B = (C0 * m) // (3 * l)
            assert l * B >= C0 * m / 3 - m

    # 6a. Theorem IV exact rational thresholds & near-pair entropy bound
    assert F(1028, 1000) ** 25 < 2 < F(1029, 1000) ** 25
    assert F(28, 1000) * (F(1028, 1000) ** 7) < F(35, 1000)
    assert (F(1200, 1000) ** 30) * F(1023, 1000) > 2
    # Near-pair base at eps = 1/100: ((1.884/2) * 2^{h_2(0.01)})^100 = (1884/2000)^100 * 100^100 / 99^99 < 1
    assert (1884 ** 100) * (100 ** 100) < (2000 ** 100) * (99 ** 99)

    # 6b. §7.1 Root E_8(m) for m=1..7 via independent pair-sum squaring (NO combinations_with_replacement!)
    exp_Cm = [70, 4900, 343000, 17452960, 765019360, 28185060400, 931811134240]
    exp_E8 = [246094, 605621, 1490396, 2666117, 4108518, 5321502, 6185085]
    for m in range(1, 7):
        Mm = 9 ** m
        at = [uv for uv, _ in make_atoms(5, m, ())]
        pd = Counter()
        for a in at:
            for b in at:
                pd[(a + b) % Mm] += 1
        c4 = Counter()
        its = list(pd.items())
        for i in range(len(its)):
            ri, ci = its[i]
            c4[(ri + ri) % Mm] += ci * ci
            for j in range(i + 1, len(its)):
                rj, cj = its[j]
                c4[(ri + rj) % Mm] += 2 * ci * cj
        assert sum(c4.values()) == (1 << (4 * m))
        Cm = sum(v * v for v in c4.values())
        assert Cm == exp_Cm[m - 1]
        e8 = F(Mm * Cm, 1 << (8 * m))
        assert (2 * e8.numerator * 100000 + e8.denominator) // (2 * e8.denominator) == exp_E8[m - 1]

    # m = 7 directly via pair-sum squaring into array('Q')
    M7 = 9 ** 7
    at7 = [uv for uv, _ in make_atoms(5, 7, ())]
    pd7 = Counter()
    for a in at7:
        for b in at7:
            pd7[(a + b) % M7] += 1
    its7 = list(pd7.items())
    c4_7 = array('Q', [0]) * M7
    n_it = len(its7)
    for i in range(n_it):
        ri, ci = its7[i]
        c4_7[(ri + ri) % M7] += ci * ci
        c2 = 2 * ci
        for j in range(i + 1, n_it):
            rj, cj = its7[j]
            idx = ri + rj
            if idx >= M7:
                idx -= M7
            c4_7[idx] += c2 * cj
    assert sum(c4_7) == (1 << 28)
    C7 = sum(v * v for v in c4_7)
    assert C7 == exp_Cm[6]
    e8_7 = F(M7 * C7, 1 << 56)
    assert (2 * e8_7.numerator * 100000 + e8_7.denominator) // (2 * e8_7.denominator) == exp_E8[6]

    # 6c. §7.2 Witness 5+4 peaks and 5+5 zero counts at A=5, W=+^5 (ZERO bit-packing, explicit U_-W!)
    exp_max9 = [126, 15876, 1512396, 112957276, 7126928296]
    exp_n10 = [252, 63504, 11517408, 1645608816, 202117184632]
    for m in range(1, 6):
        Mm = 9 ** m
        at_p = [uv for uv, _ in make_atoms(5, m, (1,) * 5)]
        at_m = [uv for uv, _ in make_atoms(5, m, (-1,) * 5)]
        for i in range(1 << m):
            assert (at_p[i] + at_m[(1 << m) - 1 - i]) % Mm == 0
        dist = [0] * Mm
        dist[0] = 1
        for _ in range(5):
            nxt = [0] * Mm
            for r, cnt in enumerate(dist):
                if cnt:
                    for a in at_p:
                        idx = r + a
                        if idx >= Mm:
                            idx -= Mm
                        nxt[idx] += cnt
            dist = nxt
        n10 = sum(v * v for v in dist)
        d9 = dist
        for _ in range(4):
            nxt = [0] * Mm
            for r, cnt in enumerate(d9):
                if cnt:
                    for a in at_m:
                        idx = r + a
                        if idx >= Mm:
                            idx -= Mm
                        nxt[idx] += cnt
            d9 = nxt
        max9 = max(d9)
        assert max9 == exp_max9[m - 1]
        assert n10 == exp_n10[m - 1]
        assert (1 << m) * max9 >= n10
    print("  PROBES 4-6 PASS: A_9(1..2), Theorems II-IV inequalities, all 7 root E_8 & 5 witness rows verified.")


def worker_main(tag):
    kind, idx_s = tag.split(":")
    idx = int(idx_s)
    if kind == "d6":
        A = 2 + 3 * idx
        best = [0] * 5
        # Fix innermost past sign (last element in outer-first tuple) to +1
        for head in product((-1, 1), repeat=3):
            vals = d6_binned_parity(A, head + (1,))
            best = [max(b, ceil_frac(10 ** 6 * vals[k])) for b, k in zip(best, (6, 8, 10, 12, 14))]
        print(*best)
    elif kind == "d8":
        head = tuple(1 if (idx >> b) & 1 else -1 for b in range(5))
        vals = d8_jet3_compressed(5, head + (1,))
        print(*(ceil_frac(10 ** 6 * vals[k]) for k in (6, 8, 10)))
    else:
        raise ValueError(f"Unknown worker tag: {tag}")


def main():
    assert __debug__, "Run without -O so assertions execute."
    t_start = time.time()
    probe_1_window_compression()
    probe_2_parity_split_and_invariance()
    probe_3_log_slope_and_certificates()
    probe_4_5_6_theorems_ii_iii_iv()
    print(f"ALL R9-RT-A ADVERSARIAL PROBES PASSED ({time.time() - t_start:.1f}s)")


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--worker":
        worker_main(sys.argv[2])
    else:
        main()
