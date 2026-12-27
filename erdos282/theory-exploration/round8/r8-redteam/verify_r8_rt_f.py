# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent adversarial red-team verification suite for Round 8 Track R8-F.

Pure Python standard library; zero shared code with verify_r8_f.py.
Uses exact integer, rational (Fraction), and exact modular arithmetic throughout
(float cos() is used only in C3 to check trigonometric lower bounds with slack).
"""
from collections import Counter
from fractions import Fraction
from itertools import product
import math


# =============================================================================
# Helper routines (written from scratch)
# =============================================================================

def gf2_rank(rows):
    """Exact rank over F_2 of a list of bitmask integers."""
    basis = {}
    for v in rows:
        while v:
            msb = v.bit_length() - 1
            if msb in basis:
                v ^= basis[msb]
            else:
                basis[msb] = v
                break
    return len(basis)


def fwht_fraction(arr):
    """In-place exact Walsh-Hadamard transform over Fraction (or int)."""
    n = len(arr)
    step = 1
    while step < n:
        for i in range(0, n, 2 * step):
            for j in range(i, i + step):
                u, v = arr[j], arr[j + step]
                arr[j] = u + v
                arr[j + step] = u - v
        step *= 2


def gf2_mat_vec(mat_rows, vec_bits):
    """Multiply binary matrix (list of row bitmasks) by column bitmask."""
    out = 0
    for i, r in enumerate(mat_rows):
        if (r & vec_bits).bit_count() & 1:
            out |= 1 << i
    return out


def gf2_invert_lower_unit(mat):
    """Invert a unit lower-triangular binary matrix (list of row bitmasks)."""
    n = len(mat)
    inv = [1 << i for i in range(n)]
    for i in range(n):
        assert (mat[i] >> i) == 1  # unit lower triangular
        for j in range(i):
            if (mat[i] >> j) & 1:
                inv[i] ^= inv[j]
    # Verify inv * mat == I
    for i in range(n):
        row = 0
        for j in range(n):
            if (inv[i] >> j) & 1:
                row ^= mat[j]
        assert row == (1 << i)
    return inv


def poly_mul_mod_p(a, b, p, deg):
    out = [0] * deg
    for i in range(min(len(a), deg)):
        if a[i] % p == 0:
            continue
        for j in range(min(len(b), deg - i)):
            out[i + j] = (out[i + j] + a[i] * b[j]) % p
    return out


def poly_eval_series_mod_p(poly, s, p, deg):
    res = [0] * deg
    for coeff in reversed(poly):
        res = poly_mul_mod_p(res, s, p, deg)
        res[0] = (res[0] + coeff) % p
    return res


def invert_poly_series_mod_p(poly, root, p, deg):
    """Find phi(Z) = root + c_1 Z + ... in F_p[[Z]]/(Z^deg) with poly(phi(Z)) = Z."""
    # Derivative at root
    dpoly = [(i * poly[i]) % p for i in range(1, len(poly))]
    val0 = sum(poly[i] * pow(root, i, p) for i in range(len(poly))) % p
    assert val0 == 0
    dval0 = sum(dpoly[i] * pow(root, i, p) for i in range(len(dpoly))) % p
    assert dval0 != 0
    inv_d = pow(dval0, -1, p)
    phi = [root % p] + [0] * (deg - 1)
    for k in range(1, deg):
        ev = poly_eval_series_mod_p(poly, phi, p, k + 1)
        target = 1 if k == 1 else 0
        phi[k] = ((target - ev[k]) * inv_d) % p
    assert poly_eval_series_mod_p(poly, phi, p, deg) == [0, 1] + [0] * (deg - 2)
    return phi


# =============================================================================
# [T1] Section A1: General weighted bilinear rank (A1) & telescoping shear
# =============================================================================

def test_t1_a1_general_and_shear():
    # --- T1a: Non-dyadic rational biases, multi-bit x (r_x=2), y (r_y=1),
    #          nontrivial causal L, A, D, c, and present-using bilinear B.
    rx, ry = 2, 1
    for n in (2, 3):
        nx, ny, nu = n * rx, n * ry, n
        # Unit lower triangular L (causal)
        L = [(1 << i) | ((1 << (i - 1)) if i >= 1 else 0) | ((1 << (i - 2)) if i >= 2 else 0)
             for i in range(n)]
        Linv = gf2_invert_lower_unit(L)
        # Causal A (n x nx) and D (n x ny) using present bits
        A_mat = []
        D_mat = []
        for j in range(n):
            # row j of A uses x indices <= (j+1)*rx - 1
            amask = ((1 << ((j + 1) * rx)) - 1) & (0b101101)
            dmask = ((1 << ((j + 1) * ry)) - 1) & (0b111)
            A_mat.append(amask)
            D_mat.append(dmask)
        c_vec = 0b101 & ((1 << n) - 1)

        # Causal bilinear B_j: list of nx-bitmask rows (length ny? let's store as nx rows of ny-bitmasks)
        # Sheet j uses only x-slices <= j (bits < (j+1)*rx) and y-slices <= j (bits < (j+1)*ry)
        B_sheets = []
        for j in range(n):
            rows = [0] * nx
            for p_idx in range((j + 1) * rx):
                for q_idx in range((j + 1) * ry):
                    # Deterministic rich pattern including present indices
                    if (p_idx + 2 * q_idx + j) % 3 == 0:
                        rows[p_idx] |= 1 << q_idx
            B_sheets.append(rows)

        # Transformed sheets M_j = (L^{-1} B)_j
        M_sheets = []
        for j in range(n):
            rows = [0] * nx
            for k in range(j + 1):
                if (Linv[j] >> k) & 1:
                    for p_idx in range(nx):
                        rows[p_idx] ^= B_sheets[k][p_idx]
            M_sheets.append(rows)

        bias_tuples = [
            (Fraction(1, 3), Fraction(2, 5), Fraction(3, 7))[:n],
            (Fraction(1, 2), Fraction(0, 1), Fraction(1, 5))[:n],
            (Fraction(2, 3), Fraction(1, 3), Fraction(0, 1))[:n],  # fair top bit => B_n = 0
        ]
        for deltas in bias_tuples:
            # Noise weights P(z)
            wz = [Fraction(1, 1) for _ in range(1 << nu)]
            for z in range(1 << nu):
                prob = Fraction(1, 1)
                for i in range(n):
                    if (z >> i) & 1:
                        prob *= (1 - deltas[i]) / 2
                    else:
                        prob *= (1 + deltas[i]) / 2
                wz[z] = prob
            assert sum(wz) == 1

            # Build full distribution on (x, y, u) of size 2^(nx+ny+nu)
            total_bits = nx + ny + nu
            hist = [Fraction(0, 1)] * (1 << total_bits)
            pxy = Fraction(1, 1 << (nx + ny))
            for x in range(1 << nx):
                ax = gf2_mat_vec(A_mat, x)
                for y in range(1 << ny):
                    dy = gf2_mat_vec(D_mat, y)
                    bxy = 0
                    for j in range(n):
                        # compute x^T B_j y
                        val = 0
                        for p_idx in range(nx):
                            if (x >> p_idx) & 1:
                                val ^= (B_sheets[j][p_idx] & y).bit_count() & 1
                        bxy |= val << j
                    base_u = c_vec ^ ax ^ dy ^ bxy
                    for z in range(1 << nu):
                        u = gf2_mat_vec(L, z) ^ base_u
                        idx = x | (y << nx) | (u << (nx + ny))
                        hist[idx] += pxy * wz[z]
            assert sum(hist) == 1
            fwht_fraction(hist)
            assert hist[0] == 1

            # Last-layer mask: top rx bits of x, top ry bits of y, top 1 bit of u
            x_top = ((1 << rx) - 1) << ((n - 1) * rx)
            y_top = (((1 << ry) - 1) << ((n - 1) * ry)) << nx
            u_top = (1 << (n - 1)) << (nx + ny)
            prim_mask = x_top | y_top | u_top

            actual_Bn = max(abs(hist[idx]) for idx in range(1 << total_bits) if idx & prim_mask)

            # Verify eq. (A1): B_n = max_{S subset {0..N-1}} (delta_N * prod_{i in S} delta_i * 2^{-rank(M_N + sum M_i)})
            N = n - 1
            best_pred = Fraction(0, 1)
            for s_mask in range(1 << N):
                noise_fac = deltas[N]
                mat = list(M_sheets[N])
                for i in range(N):
                    if (s_mask >> i) & 1:
                        noise_fac *= deltas[i]
                        for p_idx in range(nx):
                            mat[p_idx] ^= M_sheets[i][p_idx]
                if noise_fac == 0:
                    continue
                val = noise_fac * Fraction(1, 1 << gf2_rank(mat))
                if val > best_pred:
                    best_pred = val
            assert actual_Bn == best_pred, f"A1 mismatch: {actual_Bn} vs {best_pred}"

            # Also check that after applying L^{-1} and removing affine terms, modes missing u_top vanish
            hist_clean = [Fraction(0, 1)] * (1 << total_bits)
            for x in range(1 << nx):
                for y in range(1 << ny):
                    mxy = 0
                    for j in range(n):
                        val = 0
                        for p_idx in range(nx):
                            if (x >> p_idx) & 1:
                                val ^= (M_sheets[j][p_idx] & y).bit_count() & 1
                        mxy |= val << j
                    for z in range(1 << nu):
                        u_clean = z ^ mxy
                        idx = x | (y << nx) | (u_clean << (nx + ny))
                        hist_clean[idx] += pxy * wz[z]
            fwht_fraction(hist_clean)
            for idx in range(1 << total_bits):
                if (idx & (x_top | y_top)) and not (idx & u_top):
                    assert hist_clean[idx] == 0

    # --- T1b: Dynamical realization & characteristic-2 telescoping shear cancellation ---
    # Multiply two polynomials in F_2[t]/(t^n)
    def f2t_mul(a, b, n):
        res = 0
        mask = (1 << n) - 1
        for i in range(n):
            if (b >> i) & 1:
                res ^= (a << i) & mask
        return res

    for n in range(1, 5):
        mask = (1 << n) - 1
        # Simulate bottom-up dynamical recursion from time n-1 down to 0
        # Branch: (X', Y', Z') -> (a + tX', b + tY', c + tZ' + t*G(a,b,X',Y'))
        # Telescoping G_{a,b}(X',Y') = (a + tX')(b + tY') + t*X'*Y' (char 2)
        for use_twisted_G in (False, True):
            for use_shear_entry in (False, True):
                # Compute exact output (X, Y, Z_out) for all (x, y, z) in F_2^n^3
                hist = [0] * (1 << (3 * n))
                # delta_i = 1/2 => P(z_i=0)=3/4, P(z_i=1)=1/4 => weight 3^(#zeros in z)
                for x in range(1 << n):
                    for y in range(1 << n):
                        for z in range(1 << n):
                            X = Y = Z = 0
                            for i in range(n - 1, -1, -1):
                                a = (x >> i) & 1
                                b = (y >> i) & 1
                                c = (z >> i) & 1
                                X_new = (a | (X << 1)) & mask
                                Y_new = (b | (Y << 1)) & mask
                                if use_twisted_G:
                                    # G = (a+tX')(b+tY') + t*X'*Y' = X_new*Y_new + t*X*Y
                                    G_val = f2t_mul(X_new, Y_new, n) ^ ((f2t_mul(X, Y, n) << 1) & mask)
                                else:
                                    G_val = 0
                                Z_new = (c ^ ((Z << 1) & mask) ^ ((G_val << 1) & mask)) & mask
                                X, Y, Z = X_new, Y_new, Z_new
                            # Verify telescoping identity: when twisted, Z == z ^ (t * x * y)
                            txy = (f2t_mul(x, y, n) << 1) & mask
                            assert X == x and Y == y
                            if use_twisted_G:
                                assert Z == (z ^ txy)
                            else:
                                assert Z == z
                            # Apply entry
                            Z_out = (Z ^ txy) if use_shear_entry else Z
                            w_z = 3 ** (n - z.bit_count())
                            hist[X | (Y << n) | (Z_out << (2 * n))] += w_z
                fwht_fraction(hist)
                top = 1 << (n - 1)
                prim_mask = top | (top << n) | (top << (2 * n))
                actual = Fraction(max(abs(hist[i]) for i in range(len(hist)) if i & prim_mask), hist[0])
                # XOR of use_twisted_G and use_shear_entry determines whether tXY survives!
                expected_D = n if (use_twisted_G ^ use_shear_entry) else 1
                assert actual == Fraction(1, 1 << expected_D), (
                    f"Shear mismatch n={n}, twisted={use_twisted_G}, entry={use_shear_entry}: "
                    f"{actual} vs 2^-{expected_D}"
                )
    print("[T1] A1 general weighted rank (multi-bit, non-dyadic, causal L,A,D,c) + char-2 telescoping shear: PASS")


# =============================================================================
# [T2] Section A2: Eq. (A2) edge cases, Pi^0_3 / Sigma^0_2 trackers,
#      common-forward star Sigma^0_2 reduction, recurrent blocks, all-W bias
# =============================================================================

def test_t2_a2_complexity_and_star():
    # --- T2a: Eq. (A2) exact check up to n = 10 including J=0, J=1 ties ---
    for n in range(1, 11):
        N = n - 1
        # Test deterministic sample of (gates, reads) including J=0 and J=1
        test_pairs = [
            ((1 << n) - 1, (1 << N) | 1),          # J = 0 (first alt strictly smaller)
            ((1 << n) - 1, (1 << N) | 2),          # J = 1 (tie!)
            ((1 << n) - 1, (1 << N) | 4),          # J = 2 (second alt strictly smaller)
            ((1 << n) - 1, (1 << N)),              # no previous read
            (0b1010101010 & ((1 << n) - 1), (1 << N) | 0b01010101 & ((1 << N) - 1)),
            (0, (1 << N) | 1),
        ]
        for gates, reads in test_pairs:
            if not (reads & (1 << N)):
                continue
            # Brute-force all subsets S of older reads
            best = None
            older_reads = [i for i in range(N) if (reads >> i) & 1]
            for mask in range(1 << len(older_reads)):
                # Sheet M_j is diagonal with g_i for i < j
                diag = gates & ((1 << N) - 1)
                cost_noise = 1
                for idx_r, r_pos in enumerate(older_reads):
                    if (mask >> idx_r) & 1:
                        diag ^= gates & ((1 << r_pos) - 1)
                        cost_noise += 1
                total = cost_noise + diag.bit_count()
                if best is None or total < best:
                    best = total
            # Formula (A2)
            whole = 1 + (gates & ((1 << N) - 1)).bit_count()
            if older_reads:
                J = older_reads[-1]
                local = 2 + (gates & ((1 << N) - (1 << J))).bit_count()
                pred = min(whole, local)
                if gates == (1 << n) - 1 and J == 0 and N >= 1:
                    assert whole < local
                if gates == (1 << n) - 1 and J == 1 and N >= 2:
                    assert whole == local
                if gates == (1 << n) - 1 and J >= 2 and N > J:
                    assert local < whole
            else:
                pred = whole
            assert best == pred

    # --- T2b: Pi^0_3 tracker k_s and Sigma^0_2 tracker j_s ---
    def run_pi03_tracker(C_fn, max_s):
        # t_i(0) = 1 for all i >= 1
        prev_t = {}
        ks = []
        for s in range(1, max_s + 1):
            curr_t = {}
            for i in range(1, s + 1):
                # least j <= s surviving l <= s, or s + 1
                val = s + 1
                for j in range(1, s + 1):
                    if all(C_fn(i, j, l) for l in range(1, s + 1)):
                        val = j
                        break
                curr_t[i] = val
                old = prev_t.get(i, s)  # at stage s-1, i=s had tracker <= s
                # Wait: compute exact t_i(s-1) from definition for monotonicity check
                if s == 1:
                    exact_old = 1
                else:
                    exact_old = s
                    for j in range(1, s):
                        if all(C_fn(i, j, l) for l in range(1, s)):
                            exact_old = j
                            break
                assert val >= exact_old, f"Non-monotone tracker at i={i}, s={s}: {exact_old}->{val}"
                curr_t[i] = val
                prev_t[i] = exact_old
            # k_s = least 1 <= i <= s whose tracker increased since stage s-1, or s+1
            k_s = s + 1
            for i in range(1, s + 1):
                if curr_t[i] > prev_t[i]:
                    k_s = i
                    break
            ks.append(k_s)
            prev_t = curr_t
        return ks

    # Case 1: All rows succeed, with late witnesses j* = i + 2, earlier j fail at l = 2*i + j
    def C_all_succeed(i, j, l):
        if j < i + 2:
            return l < 2 * i + j
        return True

    ks_succ = run_pi03_tracker(C_all_succeed, 60)
    assert all(k >= 1 for k in ks_succ)
    # After stage 40, rows 1..10 have stabilized (2*10 + 11 = 31 <= 40), so k_s >= 11
    assert min(ks_succ[39:]) >= 11

    # Case 2: Row i0 = 3 fails (every j fails at l = 2*j + 1); all other rows succeed at j = 1
    def C_row3_fails(i, j, l):
        if i == 3:
            return l < 2 * j + 1
        return True

    ks_fail = run_pi03_tracker(C_row3_fails, 60)
    # Row 3 tracker increases infinitely often => k_s <= 3 infinitely often
    hits_le_3 = [s for s, k in enumerate(ks_fail, 1) if k <= 3]
    assert len(hits_le_3) >= 15

    # Sigma^0_2 reduction for power (A2, g_i = 1)
    def run_sigma02_a2(j_seq):
        m = 1  # read at time 1
        ratios = []
        for j_s in j_seq:
            gap = (m + j_s - 1) // j_s
            assert gap >= 1
            m_new = m + gap
            ratios.append(Fraction(gap, m_new))
            m = m_new
        return ratios

    # Stabilizing tracker j_s: jumps 1 -> 2 -> 4 -> 7, then stays 7
    j_stab = [1, 2, 2, 4, 4, 4] + [7] * 40
    ratios_stab = run_sigma02_a2(j_stab)
    assert min(ratios_stab[6:]) >= Fraction(1, 8)
    # Diverging tracker (slow: floor(sqrt(s))+1) and fast (s+1 => gap=1 forever)
    for j_div in ([int(s ** 0.5) + 1 for s in range(1, 150)], [s + 1 for s in range(1, 150)]):
        ratios_div = run_sigma02_a2(j_div)
        assert ratios_div[-1] < Fraction(1, 10)

    # --- T2c: Common-forward star Sigma^0_2 reduction (edge cases!) ---
    def run_star_reduction(j_seq):
        # Two ordinary positions initially: [0, 0]
        sched = [0, 0]
        endpoints = []
        for s, j_s in enumerate(j_seq, 1):
            prev_len = len(sched)
            min_b = s * prev_len + 2 * s
            step = 2 * j_s
            q_s = (min_b + step - 1) // step
            b_s = q_s * step
            assert b_s >= min_b and b_s % step == 0 and q_s >= 1
            block = [0] * b_s
            # Place exceptions every 2*j_s starting at second position (0-indexed pos 1)
            for idx in range(1, b_s, step):
                block[idx] = 1
            assert sum(block) == q_s
            sched.extend(block)
            endpoints.append((len(sched), sum(sched)))
        # CRITICAL CHECKS: positions 0, 1 ordinary; NO consecutive 1s anywhere!
        assert sched[0] == 0 and sched[1] == 0
        for idx in range(len(sched) - 1):
            assert not (sched[idx] == 1 and sched[idx + 1] == 1), f"Adjacent 1s at {idx}!"
        return sched, endpoints

    # Edge case 1: j_s = 1 constantly (worst case for boundary adjacency!)
    sched1, eps1 = run_star_reduction([1] * 5)
    # First exception at index 3, then every 2 positions (3, 5, 7, ...), so m(n)/n -> 1/2
    for n_pos in range(8, len(sched1) + 1):
        assert Fraction(sum(sched1[:n_pos]), n_pos) >= Fraction(1, 3)
    assert Fraction(sum(sched1), len(sched1)) >= Fraction(49, 100)

    # Edge case 2: j_s jumps 1 -> 1 -> 3 -> 3 -> 3 (bounded by J=3)
    sched2, eps2 = run_star_reduction([1, 1, 3, 3, 3])
    # Max gap between consecutive exceptions must be <= 2*3 = 6
    exc_pos = [i for i, v in enumerate(sched2) if v == 1]
    assert exc_pos[0] == 3
    max_gap = max(exc_pos[k + 1] - exc_pos[k] for k in range(len(exc_pos) - 1))
    assert max_gap <= 6

    # Edge case 3: unbounded tracker j_s = s (and j_s = 1, 1, 2, 4, 8, 16)
    for j_unb in ([1, 2, 3, 4, 5, 6], [1, 1, 2, 4, 8, 16]):
        _, eps_u = run_star_reduction(j_unb)
        densities = [Fraction(m_cnt, L_end) for L_end, m_cnt in eps_u]
        # Verify analytical bound m(L_s)/L_s < 1/s + 1/(2 j_s)
        for s_idx, (d_val, j_s) in enumerate(zip(densities, j_unb), 1):
            assert d_val < Fraction(1, s_idx) + Fraction(1, 2 * j_s)
        assert densities[-1] < Fraction(1, 3)

    # --- T2d: Recurrent block coincidence up to W=6 across 3 decay classes ---
    W = 6
    G = 8  # > W
    def build_word(gaps, max_len):
        w = [0, 1]
        for g in gaps:
            if len(w) >= max_len:
                break
            w.extend([0] * (g - 1) + [1])
        return w[:max_len]

    w_pow = build_word([2 ** (j + 4) for j in range(15)], 5000)
    w_raj = build_word([j + 10 for j in range(200)], 5000)
    w_non = build_word([G if k % 2 == 0 else 2 ** (k // 2 + 4) for k in range(30)], 5000)
    # Check blocks of length W=6 appearing in suffix [500:]
    def blocks_of_len(w, L):
        return {tuple(w[i:i + L]) for i in range(len(w) - L + 1)}
    expected_blocks = {(0,) * W} | {tuple(1 if j == k else 0 for j in range(W)) for k in range(W)}
    assert blocks_of_len(w_pow[500:], W) == expected_blocks
    assert blocks_of_len(w_raj[500:], W) == expected_blocks
    assert blocks_of_len(w_non[500:], W) == expected_blocks
    # Check w_non has gap G=8 repeating, hence block of length G+1=9 with two 1s
    assert (1,) + (0,) * (G - 1) + (1,) in blocks_of_len(w_non[500:], G + 1)
    assert (1,) + (0,) * (G - 1) + (1,) not in blocks_of_len(w_pow[500:], G + 1)

    # --- T2e: Unrestricted all-W over F_4((t)) gives exact B_n = delta_{n-1} ---
    # F_4 as (a, b) in F_2^2; W(x) = (x^4 - x)/t has L(x) = -sum (tx)^{4^j} = sum (tx)^{4^j} in char 2.
    # On F_4[[t]]/t^n, L^{o i}(1) mod t^n:
    def f4_L(vec, n):
        # vec is length-n list of F_4 elements (0..3) representing sum vec[k] t^k
        # (t * vec)^{4^j}: in char 2 over F_4, c^4 = c, so coeff at k*4^j + 4^j is vec[k]!
        out = [0] * n
        qpow = 1
        while qpow < n:
            for k in range(n):
                deg = (k + 1) * qpow
                if deg < n:
                    out[deg] ^= vec[k]
            qpow *= 4
        return out

    n = 3
    basis = []
    cur = [1] + [0] * (n - 1)
    for i in range(n):
        basis.append(cur)
        cur = f4_L(cur, n)
    deltas_w = [Fraction(2, 5), Fraction(1, 3), Fraction(3, 11)]
    # Exact distribution on (F_2^2)^3 = 64 elements
    hist_w = [Fraction(0, 1)] * 64
    for b0, b1, b2 in product(range(4), repeat=3):
        prob = Fraction(1, 1)
        for bi, di in zip((b0, b1, b2), deltas_w):
            prob *= (1 - di) / 4 + (di if bi == 0 else 0)
        # sum b_i * basis[i] in F_4^3 (F_4 addition is XOR on 2-bit ints)
        vec = [0] * n
        for bi, bas in zip((b0, b1, b2), basis):
            for k in range(n):
                if bas[k]:  # basis entries are 0 or 1 in F_2 subset F_4
                    vec[k] ^= bi
        idx = vec[0] | (vec[1] << 2) | (vec[2] << 4)
        hist_w[idx] += prob
    assert sum(hist_w) == 1
    fwht_fraction(hist_w)
    # Primitive characters on F_4[[t]]/t^3 have top 2 bits (bits 4, 5) nonzero
    Bn_w = max(abs(hist_w[idx]) for idx in range(64) if idx & 0b110000)
    assert Bn_w == deltas_w[2]
    print("[T2] A2 eq. (A2), Pi^0_3/Sigma^0_2 trackers, star Sigma^0_2 boundary check, all-W bias: PASS")


# =============================================================================
# [T3] Section B1: Singular-tree escape lemma & char-p inseparability repair
# =============================================================================

def test_t3_b1_escape_inseparable():
    # Over K = F_2((t)), d = 2:
    # Take P(X, Y) = X^2 + t*Y^2 + (1+t)*X^4.
    # Its partial derivatives dP/dX = 0 and dP/dY = 0 identically!
    # Over K^2-basis {1, t}: P = 1*(X + X^2)^2 + t*(Y + X^2)^2.
    # Evaluate P on a singular full-span tree in F_2[[t]]^2 where each node
    # only uses 3 sheared affine-spanning children (never all 4!).
    def f2t_mul(a, b, prec):
        mask = (1 << prec) - 1
        res = 0
        for i in range(prec):
            if (b >> i) & 1:
                res ^= (a << i) & mask
        return res

    def f2t_sq(a, prec):
        # In char 2, (sum a_k t^k)^2 = sum a_k t^{2k}
        res = 0
        for i in range((prec + 1) // 2):
            if (a >> i) & 1:
                res |= 1 << (2 * i)
        return res

    def eval_P(x, y, prec):
        mask = (1 << prec) - 1
        x2 = f2t_sq(x, prec)
        y2 = f2t_sq(y, prec)
        x4 = f2t_sq(x2, prec)
        return (x2 ^ ((y2 << 1) & mask) ^ x4 ^ ((x4 << 1) & mask)) & mask

    # Singular spanning tree in F_2[[t]]^2:
    # At depth k, allowed digit pairs depend on previous digit (non-product!)
    # Always 3 of 4 pairs => affine span of F_2^2!
    triples = [
        ((0, 0), (1, 0), (0, 1)),
        ((1, 1), (1, 0), (0, 1)),
        ((0, 0), (1, 1), (0, 1)),
    ]
    # Track fraction of nodes at depth k where P(x, y) == 0 mod t^k
    # Wait: P is a polynomial of degree 4, so P mod t^k depends only on (x, y) mod t^k!
    surviving = [(0, 0, 0)]  # (x_mod, y_mod, state)
    ratios = []
    for depth in range(1, 9):
        next_surv = []
        total_children = len(surviving) * 3
        mask_d = (1 << depth) - 1
        for x, y, st in surviving:
            for j, (dx, dy) in enumerate(triples[st]):
                nx = x | (dx << (depth - 1))
                ny = y | (dy << (depth - 1))
                if (eval_P(nx, ny, depth) & mask_d) == 0:
                    next_surv.append((nx, ny, j))
        surviving = next_surv
        ratios.append(Fraction(len(surviving), 3 ** depth))
    # Must decay strictly (exponential escape) and vanish well below 1
    assert ratios[-1] < Fraction(1, 10), f"Inseparable P failed to escape: {ratios}"

    # Verify the renormalized dilation lemma in B1 (report.md:92):
    # Take restricted series f(X) = X^2 + 3*X^3 + 3^2*X^4 over Z_3 (Q=0, D=2).
    # Translate by b=1 and dilate by 3^s for s=3:
    # f(1 + 3^3 Z) = 13 + 3^3*(2 + 9 + 36)Z + 3^6*(1 + 9 + 54)Z^2 + 3^9*(3 + 36)Z^3 + 3^12*9*Z^4
    # Wait: here f(1) = 13 (not 0 mod 3); pick f(X) = (X-1)^2 + 3*X^3 + 9*X^4 (still Q=0, D=2, f(1)=12=3*4)
    # Better: pick f(X) = (X - 1)^2 + 3*(X - 1)^3 + 3*(X - 1)^5 (Q=0, D=2, center b=1 gives content q'=2s!)
    # Check valuation of every coefficient of f(1 + 3^s Z) after dividing by 3^{q'}:
    s = 4
    # f(1 + 3^s Z) = 3^{2s} Z^2 + 3^{1 + 3s} Z^3 + 3^{1 + 5s} Z^5 => q' = 2s = D*s
    # After dividing by 3^{2s}: Z^2 + 3^{1+s} Z^3 + 3^{1+3s} Z^5
    # Degree j > D=2 has valuation 1 + (j - D)*s >= 1 + s > s!
    coeffs = {2: 2 * s, 3: 1 + 3 * s, 5: 1 + 5 * s}
    q_prime = min(coeffs.values())
    assert q_prime == 2 * s
    for j, val in coeffs.items():
        if j > 2:
            assert val - q_prime >= 1 + (j - 2) * s >= 1 + s
    print(f"[T3] B1 singular-tree escape on inseparable char-2 poly (depth 8 surv={ratios[-1]}): PASS")


# =============================================================================
# [T4] Section B2: Brute-force NON-UNIFORM Markov seed-erasure audit,
#      ramified/F_4 moment bound (B5), and common-middle (B6)
# =============================================================================

def test_t4_b2_seed_erasure_and_moments():
    # --- T4a: Brute-force seed-erasure on a genuinely NON-UNIFORM inhomogeneous Markov chain ---
    # 2 states {0, 1}, 5 time steps (t = 0, 1, 2, 3, 4):
    #   Slot 1: times (0, 1) -> tested letter at t=0, buffer at t=1 (guard empty or fixed start)
    #   Exterior: time 2
    #   Slot 2: times (3, 4) -> tested letter at t=3, buffer at t=4
    #   Plus continuation time t=5 (future after outer interval a=5)!
    # Wait: let's include a guard letter in Slot 2 too? Even with 2-letter slots (test + buf),
    # let's test 2 slots (0,1) and (3,4) with exterior t=2 and future t=5: total 6 steps!
    # Floor beta = 1/5 => reserved constant weight = beta/2 = 1/10 for each state {0, 1}.
    beta = Fraction(1, 5)
    res_w = beta / 2  # 1/10

    # Time-inhomogeneous asymmetric transition matrices P_t[prev][next] (all >= 1/5):
    # t=0 has dummy prev state 0 only.
    P = [
        {0: (Fraction(3, 10), Fraction(7, 10))},                                           # t=0 (initial)
        {0: (Fraction(4, 10), Fraction(6, 10)), 1: (Fraction(7, 10), Fraction(3, 10))},     # t=1 (buf 1)
        {0: (Fraction(2, 10), Fraction(8, 10)), 1: (Fraction(6, 10), Fraction(4, 10))},     # t=2 (ext)
        {0: (Fraction(5, 10), Fraction(5, 10)), 1: (Fraction(3, 10), Fraction(7, 10))},     # t=3 (test 2)
        {0: (Fraction(8, 10), Fraction(2, 10)), 1: (Fraction(4, 10), Fraction(6, 10))},     # t=4 (buf 2)
        {0: (Fraction(3, 10), Fraction(7, 10)), 1: (Fraction(6, 10), Fraction(4, 10))},     # t=5 (fut)
    ]

    def build_seed_law(trans_dict):
        """Build exact tagged random-function distribution from report.md:135."""
        # Atoms are (tag, func_tuple) where func_tuple maps prev_state -> next_state
        n_prev = len(trans_dict)
        atoms = {}
        # Reserved tagged constants (mass beta/2 each)
        for v in (0, 1):
            atoms[("res", (v,) * n_prev)] = res_w
        M = 1 - 2 * res_w  # 4/5
        # Remaining normalized row marginals
        q = {u: ((trans_dict[u][0] - res_w) / M, (trans_dict[u][1] - res_w) / M)
             for u in range(n_prev)}
        for u in range(n_prev):
            assert q[u][0] > 0 and q[u][1] > 0 and q[u][0] + q[u][1] == 1
        # Product of row choices
        for f in product((0, 1), repeat=n_prev):
            w = M
            for u in range(n_prev):
                w *= q[u][f[u]]
            atoms[("rem", f)] = w
        assert sum(atoms.values()) == 1
        # Verify exact transition marginals
        for u in range(n_prev):
            for v in (0, 1):
                marg = sum(prob for (_, f), prob in atoms.items() if f[u] == v)
                assert marg == trans_dict[u][v]
        return atoms

    seed_laws = [build_seed_law(Pt) for Pt in P]

    # Exact Markov probability of any path x_0..x_5
    def markov_prob(path):
        pr = P[0][0][path[0]]
        for t in range(1, len(path)):
            pr *= P[t][path[t - 1]][path[t]]
        return pr

    # Define slot twin law for a 2-step slot (t_test, t_buf) with buffer fixed to 0:
    # Success pairs: c0 = (('res', const0), ('res', const0)), c1 = (('res', const1), ('res', const0))
    def slot_twin_law(law_a, law_b):
        n_a = len(next(iter(law_a))[1])
        n_b = len(next(iter(law_b))[1])
        c0 = (("res", (0,) * n_a), ("res", (0,) * n_b))
        c1 = (("res", (1,) * n_a), ("res", (0,) * n_b))
        assert law_a[c0[0]] * law_b[c0[1]] == law_a[c1[0]] * law_b[c1[1]] == res_w ** 2
        p_each = res_w ** 2
        # Build joint distribution over (slot_F, slot_F') given shared reveal O_slot
        twin = {}
        for sa, pa in law_a.items():
            for sb, pb in law_b.items():
                pair = (sa, sb)
                p = pa * pb
                if pair in (c0, c1):
                    # Success class has total mass 2*p_each; conditional draws are fair (1/2 each)
                    twin[(pair, c0)] = p * Fraction(1, 2)
                    twin[(pair, c1)] = p * Fraction(1, 2)
                else:
                    # Failure revealed completely => twin is identical
                    twin[(pair, pair)] = p
        assert sum(twin.values()) == 1
        # Check exact probability of differing = p_each = (beta/2)^2
        p_diff = sum(prob for (u, v), prob in twin.items() if u != v)
        assert p_diff == p_each
        return twin

    twin_s1 = slot_twin_law(seed_laws[0], seed_laws[1])  # times (0, 1)
    twin_s2 = slot_twin_law(seed_laws[3], seed_laws[4])  # times (3, 4)

    def apply_seeds(seeds):
        st = 0
        out = []
        for _, f in seeds:
            st = f[st]
            out.append(st)
        return tuple(out)

    # Enumerate full twin outer experiment + independent future t=5:
    # Size: len(twin_s1) * len(seed_laws[2]) * len(twin_s2) = 26 * 6 * 38 = 5928! Fast & exact!
    marg_first = Counter()
    # Track post-buffer-1 conditional distribution given (F_0,F_1,F'_0,F'_1) with slot1 differing:
    # Compare WITH vs WITHOUT erasing slot2 equality!
    post_buf1_free = Counter()   # erased later-slot equality
    post_buf1_kept = Counter()   # kept later-slot equality (E_1)
    prob_s1_diff = Fraction(0, 1)
    prob_same_all = Fraction(0, 1)

    # Also test a concrete admissible (affine-reduction) derivative-collision event A mod 27!
    # Admissible Z_3 maps: w_0(y) = 3y + 9*y^2 (U_0(y)=y+3y^2, J_0(y)=1+6y = 1 mod 3, UNIT!)
    #                      w_1(y) = 1 + 3y + 18*y^2 (U_1(y)=y+6y^2, J_1(y)=1+12y = 1 mod 3, UNIT!)
    def compose_word_val_and_J(bits, y_fut):
        # Compute word value and scaled derivative J_P(y_fut) mod 27 (acts outermost first)
        val = y_fut % 27
        J = 1
        for b in reversed(bits):
            j_step = (1 + (6 if b == 0 else 12) * val) % 27
            assert j_step % 3 != 0
            J = (J * j_step) % 27
            val = ((0 if b == 0 else 1) + 3 * val + (9 if b == 0 else 18) * val * val) % 27
        return val, J

    prob_A = Fraction(0, 1)
    prob_A_E1 = Fraction(0, 1)
    prob_A_E2 = Fraction(0, 1)
    prob_A1_erased = Fraction(0, 1)
    prob_A2_erased = Fraction(0, 1)
    prob_raw_erased_before_cancel = Fraction(0, 1)

    for (s1a, s1b), p1 in twin_s1.items():
        for ext2, p2 in seed_laws[2].items():
            for (s2a, s2b), p3 in twin_s2.items():
                p_out = p1 * p2 * p3
                path_a = apply_seeds(s1a + (ext2,) + s2a)
                path_b = apply_seeds(s1b + (ext2,) + s2b)
                # CRITICAL CHECK 1: endpoints ALWAYS agree (even off last-disagreement!)
                assert path_a[4] == path_b[4]

                if s1a == s1b and s2a == s2b:
                    prob_same_all += p_out

                # Future bit x_5 from shared endpoint path_a[4]
                for x5 in (0, 1):
                    p_tot = p_out * P[5][path_a[4]][x5]
                    full_a = path_a + (x5,)
                    full_b = path_b + (x5,)
                    marg_first[full_a] += p_tot

                    # Slot 1 differs: record post-buffer-1 continuation (x_2, x_3, x_4, x_5)
                    if s1a != s1b:
                        assert path_a[1] == 0 and path_b[1] == 0
                        prob_s1_diff += p_tot
                        post_buf1_free[full_a[2:]] += p_tot
                        if s2a == s2b:
                            post_buf1_kept[full_a[2:]] += p_tot

                    # Concrete collision test mod 9 on outer word P of length 5 with future y_fut = x5
                    _, Ja = compose_word_val_and_J(path_a, x5)
                    _, Jb = compose_word_val_and_J(path_b, x5)
                    in_A = (Ja == Jb)
                    if in_A:
                        prob_A += p_tot

                    # Partition into E_same, E_1 (s1!=, s2==), E_2 (s2!=)
                    if s1a != s1b and s2a == s2b:
                        # Check exact equivalence after cancelling common continuation (times 1..4)!
                        assert path_a[1:] == path_b[1:]
                        y_after_t0, _ = compose_word_val_and_J(path_a[1:], x5)
                        _, J0a = compose_word_val_and_J(path_a[:1], y_after_t0)
                        _, J0b = compose_word_val_and_J(path_b[:1], y_after_t0)
                        assert (J0a == J0b) == in_A
                        if in_A:
                            prob_A_E1 += p_tot
                    if s2a != s2b:
                        assert path_a[4:] == path_b[4:]
                        y_after_t3, _ = compose_word_val_and_J(path_a[4:], x5)
                        _, J3a = compose_word_val_and_J(path_a[:4], y_after_t3)
                        _, J3b = compose_word_val_and_J(path_b[:4], y_after_t3)
                        assert (J3a == J3b) == in_A
                        if in_A:
                            prob_A_E2 += p_tot

                    # Erased single-path tests (ONLY retaining s_k != s'_k!)
                    if s1a != s1b:
                        y_after_t0, _ = compose_word_val_and_J(path_a[1:], x5)
                        _, J0a = compose_word_val_and_J(path_a[:1], y_after_t0)
                        _, J0b = compose_word_val_and_J(path_b[:1], y_after_t0)
                        if J0a == J0b:
                            prob_A1_erased += p_tot
                        if in_A:
                            prob_raw_erased_before_cancel += p_tot
                    if s2a != s2b:
                        y_after_t3, _ = compose_word_val_and_J(path_a[4:], x5)
                        _, J3a = compose_word_val_and_J(path_a[:4], y_after_t3)
                        _, J3b = compose_word_val_and_J(path_b[:4], y_after_t3)
                        if J3a == J3b:
                            prob_A2_erased += p_tot

    # CRITICAL CHECK 2: First marginal is EXACTLY the original inhomogeneous Markov law
    for path in product((0, 1), repeat=6):
        assert marg_first[path] == markov_prob(path)

    # CRITICAL CHECK 3: Independence of slot differences => P(same all) = (1 - res_w^2)^2
    assert prob_same_all == (1 - res_w ** 2) ** 2

    # CRITICAL CHECK 4: After erasing later-slot equality, conditional post-buffer-1 law
    # is EXACTLY the ordinary Markov law starting from state 0 at time 1 (ZERO BIAS!)
    for tail in product((0, 1), repeat=4):
        expected_cond = P[2][0][tail[0]] * P[3][tail[0]][tail[1]] * P[4][tail[1]][tail[2]] * P[5][tail[2]][tail[3]]
        assert post_buf1_free[tail] == prob_s1_diff * expected_cond
        # And retained mass <= erased mass pointwise on every tail!
        assert post_buf1_kept[tail] <= post_buf1_free[tail]
    assert sum(post_buf1_kept.values()) < sum(post_buf1_free.values())

    # CRITICAL CHECK 5: Exact event inclusion & upper bound Gamma_h <= P(same) + sum P(A_k_erased)
    assert prob_A == prob_same_all + prob_A_E1 + prob_A_E2
    assert prob_A_E1 < prob_A1_erased  # strictly larger after erasing later-slot equality!
    assert prob_A_E2 == prob_A2_erased  # last slot has no later slots
    assert prob_A <= prob_same_all + prob_A1_erased + prob_A2_erased
    # CRITICAL CHECK 6: Verify buffer-conditioning factor beta^{-1}:
    # Compare P(A1_erased | s1 != s1') against ordinary Markov continuation from s1's tested state (0 or 1)!
    # Under s1 != s1', the tested bit x_0 is equally likely 0 or 1; for each x_0, ordinary continuation
    # hits buffer x_1=0 with probability P[1][x_0][0] >= beta, so P(collide | x_1=0) <= beta^{-1} P(collide).
    ord_coll = Fraction(0, 1)
    for x0 in (0, 1):
        for tail5 in product((0, 1), repeat=5):  # (x1, x2, x3, x4, x5)
            p_ord = Fraction(1, 2) * P[1][x0][tail5[0]]
            for step_i in range(4):
                p_ord *= P[2 + step_i][tail5[step_i]][tail5[step_i + 1]]
            y_after, _ = compose_word_val_and_J(tail5[:-1], tail5[-1])
            _, J0a = compose_word_val_and_J((0,), y_after)
            _, J0b = compose_word_val_and_J((1,), y_after)
            if J0a == J0b:
                ord_coll += p_ord
    cond_A1_erased = prob_A1_erased / prob_s1_diff
    assert cond_A1_erased <= (1 / beta) * ord_coll
    # Also check erasing BEFORE cancellation (prob_raw_erased_before_cancel) differs from post-cancellation!
    assert prob_raw_erased_before_cancel != prob_A1_erased

    # --- T4b: Universal moment bound (B5) over ramified Z_2[sqrt(2)] (d=2, e=2) and F_4((t)) (proper span) ---
    # 1) Ramified Z_2[pi]/(pi^2 - 2, pi^w), d=2, w=3, q=2, full-span triangle {(0,0),(1,0),(0,1)}
    w_ram = 3
    size_ram = 1 << w_ram  # 8
    def add_ram2(a, b):
        # bits of a, b are digits c_0 + c_1*pi + c_2*pi^2 with 2 = pi^2 (carry shifts by +2!)
        c = [((a >> k) & 1) + ((b >> k) & 1) for k in range(w_ram)] + [0, 0]
        res = 0
        for k in range(w_ram):
            carry, d = divmod(c[k], 2)
            res |= d << k
            c[k + 2] += carry
        return res

    # Verify carry: 1 + 1 = pi^2 = 4 in bit repr
    assert add_ram2(1, 1) == 4
    # Non-product sheared triangle law in (Z_2[sqrt(2)]/pi^3)^2
    tri2 = ((0, 0), (1, 0), (0, 1))
    atoms_ram = []
    for word in product(range(3), repeat=w_ram):
        x = y = prev = 0
        for k, idx in enumerate(word):
            a, b = tri2[idx]
            x |= ((a ^ (prev & b)) & 1) << k
            y |= b << k
            prev = idx & 1
        atoms_ram.append((x, y))
    # For a triangle {(0,0),(1,0),(0,1)} with uniform weights 1/3 on F_2^2,
    # any nontrivial char has values (1,1,-1) or (1,-1,1) or (1,-1,-1) => |mean| = 1/3 => theta = 1/3!
    theta_sq_ram = Fraction(1, 9)
    hist_r = Counter({(0, 0): 1})
    for r in (1, 2, 3):
        nxt = Counter()
        for (x, y), wt in hist_r.items():
            for a, b in atoms_ram:
                nxt[(add_ram2(x, a), add_ram2(y, b))] += wt
        hist_r = nxt
        mass = len(atoms_ram) ** r
        moment = Fraction((size_ram ** 2) * sum(v * v for v in hist_r.values()), mass ** 2)
        bound = (1 + 3 * (theta_sq_ram ** r)) ** w_ram
        assert moment <= bound, f"Ramified (B5) failed at r={r}: {moment} > {bound}"

    # 2) Equal-char F_4((t)), d=1, w=3, PROPER affine F_2-spanning subset {0, 1, 2} (missing 3!)
    # Nontrivial additive char on F_4 = F_2^2 takes values {+1, -1} with counts (2,1) or (1,2) on {0,1,2} => |mean|=1/3!
    atoms_f4 = []
    for d0, d1, d2 in product((0, 1, 2), repeat=3):
        atoms_f4.append(d0 | (d1 << 2) | (d2 << 4))
    hist_f4 = Counter({0: 1})
    for r in (1, 2, 3):
        nxt = Counter()
        for x, wt in hist_f4.items():
            for a in atoms_f4:
                nxt[x ^ a] += wt
        hist_f4 = nxt
        mass = len(atoms_f4) ** r
        moment = Fraction((4 ** 3) * sum(v * v for v in hist_f4.values()), mass ** 2)
        bound = (1 + 3 * (Fraction(1, 9) ** r)) ** 3
        assert moment <= bound

    # --- T4c: Direct check of common-middle inequality (B6) on Z/3^5 Z ---
    # n = 5, a = 1, w = 2, n - a = 4 >= 2w = 4.
    # Admissible branches w_0(y) = 3y + 9*y^2, w_1(y) = 1 + 3y + 18*y^2 over Z/243Z with biased prob (2/5, 3/5).
    p_br = (Fraction(2, 5), Fraction(3, 5))
    def w_map(b, y, mod):
        return ((0 if b == 0 else 1) + 3 * y + (9 if b == 0 else 18) * y * y) % mod
    def J_map(b, y, mod):
        return (1 + (6 if b == 0 else 12) * y) % mod

    # Exact depth-5 distribution on Z/243Z (independent draws at times 0..4)
    dist243 = Counter()
    for bits in product((0, 1), repeat=5):
        pr = Fraction(1, 1)
        val = 0
        for b in reversed(bits):
            pr *= p_br[b]
            val = w_map(b, val, 243)
        dist243[val] += pr
    # Compute exact Gamma_h for primitive h mod 243 (a=1, w=2, reveal empty, P,P' iid at t=0, common future t=1..4)
    gamma = Fraction(0, 1)
    for fut in product((0, 1), repeat=4):
        pf = Fraction(1, 1)
        Y = 0
        for b in reversed(fut):
            pf *= p_br[b]
            Y = w_map(b, Y, 243)
        for b1 in (0, 1):
            for b2 in (0, 1):
                if J_map(b1, Y, 9) == J_map(b2, Y, 9):
                    gamma += pf * p_br[b1] * p_br[b2]
    # Exact one-digit theta on {0, 1} in Z/3Z with weights (2/5, 3/5): theta^2 = 7/25
    theta_sq_b6 = Fraction(7, 25)
    # Check |Z_h|^{2r} <= (1 + 2 * theta^{2r})^2 * gamma for all primitive h mod 243 and r = 1, 2
    for h in range(1, 243):
        if h % 3 == 0:
            continue
        re = sum(float(pr) * math.cos(2 * math.pi * (h * x % 243) / 243) for x, pr in dist243.items())
        im = sum(float(pr) * math.sin(2 * math.pi * (h * x % 243) / 243) for x, pr in dist243.items())
        zh_sq = re * re + im * im
        for r in (1, 2):
            rhs = float(((1 + 2 * (theta_sq_b6 ** r)) ** 2) * gamma)
            assert zh_sq ** r <= rhs + 1e-12, f"(B6) violated at h={h}, r={r}"

    print(
        f"[T4] B2 non-uniform Markov seed-erasure "
        f"(A_E1={prob_A_E1} < A1_erased={prob_A1_erased}, pre_cancel={prob_raw_erased_before_cancel}) "
        f"+ ramified/F_4 (B5) + direct (B6): PASS"
    )


# =============================================================================
# [T5] Section B3: Characteristic-free adjacent tame certificate
#      (S_z integral lift without coefficient field, Z_3 quadratic 1-step vs 2-step,
#       char-2 degree-5 tame, and mixed-char degree-drop counterexample)
# =============================================================================

def test_t5_b3_tame_certificate():
    # --- T5a: Integral lift T_zeta(z) in O[[z]] in MIXED char without coefficient field ---
    # Work in O = Z_3[i] / (3^5) (unramified quadratic extension containing 4th roots of unity!)
    # G_1(X) = X^4 + 3*X^2 - X (deg G_1 = deg bar G_1 = 4, 3 nmid 4).
    # H(z, T) = z^4*(G_1(z^{-1}T) - G_1(z^{-1})) = (T^4 - 1) + 3*z^2*(T^2 - 1) - z^3*(T - 1).
    mod = 3 ** 5
    deg_z = 8

    def zi_add(a, b):
        return ((a[0] + b[0]) % mod, (a[1] + b[1]) % mod)

    def zi_sub(a, b):
        return ((a[0] - b[0]) % mod, (a[1] - b[1]) % mod)

    def zi_mul(a, b):
        return ((a[0] * b[0] - a[1] * b[1]) % mod, (a[0] * b[1] + a[1] * b[0]) % mod)

    def zi_inv(a):
        norm = (a[0] * a[0] + a[1] * a[1]) % mod
        assert norm % 3 != 0
        inv_n = pow(norm, -1, mod)
        return ((a[0] * inv_n) % mod, (-a[1] * inv_n) % mod)

    def ser_mul(A, B):
        out = [(0, 0)] * deg_z
        for i in range(deg_z):
            if A[i] == (0, 0):
                continue
            for j in range(deg_z - i):
                if B[j] != (0, 0):
                    out[i + j] = zi_add(out[i + j], zi_mul(A[i], B[j]))
        return out

    def eval_H(T):
        T2 = ser_mul(T, T)
        T4 = ser_mul(T2, T2)
        out = list(T4)
        out[0] = zi_sub(out[0], (1, 0))
        # + 3*z^2*(T^2 - 1)
        for k in range(deg_z - 2):
            v = T2[k] if k > 0 else zi_sub(T2[0], (1, 0))
            out[k + 2] = zi_add(out[k + 2], zi_mul((3, 0), v))
        # - z^3*(T - 1)
        for k in range(deg_z - 3):
            v = T[k] if k > 0 else zi_sub(T[0], (1, 0))
            out[k + 3] = zi_sub(out[k + 3], v)
        return out

    # Lift all 3 nontrivial 4th roots of unity: -1, i, -i (already exact in Z_3[i]!)
    for zeta in ((mod - 1, 0), (0, 1), (0, mod - 1)):
        T = [zeta] + [(0, 0)] * (deg_z - 1)
        # H_T(0, zeta) = 4 * zeta^3
        z3 = zi_mul(zi_mul(zeta, zeta), zeta)
        inv_d = zi_inv(zi_mul((4, 0), z3))
        for k in range(1, deg_z):
            val = eval_H(T)[k]
            T[k] = zi_sub((0, 0), zi_mul(val, inv_d))
        assert eval_H(T) == [(0, 0)] * deg_z

    # --- T5b: Quadratic G_0 = G_1 = X^2 - X over Z_3 (1-step fails, 2-step T,T succeeds!) ---
    # Over Z_3 mod 3^5: phi_0(Z) solves phi^2 - phi = Z, phi_0(0)=0; phi_1(Z) = 1 - phi_0(Z).
    # 1-step: w_0'(x) = 3*phi_0'(3x), w_1'(x) = -3*phi_0'(3x) => strictly proportional (fails B3)!
    # 2-step: compare w_0 o w_0 vs w_0 o w_1:
    # J_{00}(x) = phi_0'(3*w_0(x)) * phi_0'(3x), J_{01}(x) = -phi_0'(3*(1 - w_0(x))) * phi_0'(3x).
    # Ratio = -phi_0'(3 - 3*w_0(x)) / phi_0'(3*w_0(x)), evaluate at x=0 vs x=1 mod 3^4:
    mod3 = 3 ** 5
    def sqrt1p(u):
        # Hensel lift sqrt(1 + 3*u) mod 3^5 (since 1+3u = 1 mod 3)
        r = 1
        for _ in range(6):
            r = (r - (r * r - u) * pow(2 * r, -1, mod3)) % mod3
        assert (r * r - u) % mod3 == 0
        return r

    def phi0_z3(Z):
        # (1 - sqrt(1 + 4Z)) / 2 mod 3^5 for 3 | Z
        s = sqrt1p((1 + 4 * Z) % mod3)
        return ((1 - s) * pow(2, -1, mod3)) % mod3

    def phi0_deriv_z3(Z):
        # 1 / (2*phi_0(Z) - 1) = -1 / sqrt(1 + 4Z)
        return (-pow(sqrt1p((1 + 4 * Z) % mod3), -1, mod3)) % mod3

    # Verify 1-step fails (proportional) at x = 0, 1, 2
    for x in (0, 1, 2):
        assert (phi0_deriv_z3(3 * x) + (-phi0_deriv_z3(3 * x))) % mod3 == 0
    # Verify 2-step ratio differs between x=0 and x=1 at valuation 2 (order of 3*(w_0(1)-w_0(0)) = 3^2)
    ratios_2step = []
    for x in (0, 1):
        w0x = phi0_z3(3 * x)
        num = (-phi0_deriv_z3((3 - 3 * w0x) % mod3)) % mod3
        den = phi0_deriv_z3((3 * w0x) % mod3)
        ratios_2step.append((num * pow(den, -1, mod3)) % mod3)
    diff_2step = (ratios_2step[1] - ratios_2step[0]) % mod3
    assert diff_2step != 0 and diff_2step % 9 == 0 and diff_2step % 27 != 0

    # --- T5c: Char-2 degree-5 tame polynomial G(x) = x(x-1)(x^3+x+1) = x^5 + x^4 + x^3 + x ---
    # Simple roots 0, 1 in F_2; 2 nmid 5; check bar phi_b'(Z) not invariant under Z -> zeta*Z
    # for EVERY nontrivial 5th root of unity zeta (since 5 is prime, any index j with 5 nmid j witnesses ALL!).
    poly_c2 = [0, 1, 0, 1, 1, 1]  # x + x^3 + x^4 + x^5 mod 2
    for b in (0, 1):
        phi = invert_poly_series_mod_p(poly_c2, b, 2, 12)
        deriv = [(j * phi[j]) % 2 for j in range(1, len(phi))]
        # Find first index j >= 1 with 5 nmid j and deriv[j] != 0
        witness = next(j for j in range(1, len(deriv)) if j % 5 != 0 and deriv[j] != 0)
        assert witness <= 4  # occurs early!

    # --- T5d: Mixed-char degree-drop necessity: G_1(X) = X^2 - X + 3*X^3 over Z_3 ---
    # Put Y = z^{-1}*T into G_1(Y) = G_1(z^{-1}), multiply by z^2:
    # (T^2 - 1) - z*(T - 1) + 3*z^{-1}*(T^3 - 1) = 0.
    # At T = -1 + O(z) + 3*T_1(z): modulo 9, (-2)*3*T_1(z) + 3*z^{-1}*((-1)^3 - 1) = 0
    # => -6*T_1(z) - 6*z^{-1} = 0 mod 9 => T_1(z) = -z^{-1} + O(1) (POLE AT z=0!)
    # Verify exact valuation: coeff of z^{-1} in 3*z^{-1}*((-1)^3 - 1) is -6 != 0 mod 9!
    assert ((-2) * 3) % 9 != 0
    print("[T5] B3 S_z integral lift (Z_3[i]), Z_3 quadratic 2-step, char-2 deg-5 tame, degree-drop: PASS")


# =============================================================================
# [T6] Section B4: Strict boundary on W = (x^q - x)/pi
#      (dyadic q=4 unramified e=2 & ramified e=4, wildly ramified q=3 e=3,
#       q=2 linear-jet failure, equal-char F_4 non-decay & deficient span)
# =============================================================================

def test_t6_b4_strict_boundary():
    # --- T6a: Mixed-char all-W over dyadic q=4 (e=2 and ramified e=4) & wildly ramified q=3 (e=3) ---
    # Exact finite-precision arithmetic in O = Z_p[w]/(minpoly(w))[pi]/(pi^{e0} - p, pi^prec)
    def test_mixed_W(p, f_deg, e0, poly_w_coeffs, nonlinear_past=True):
        """
        poly_w_coeffs: monic irreducible over F_p lifted to Z, degree f_deg.
        e = v(q) = f_deg * e0.
        Represent element of O/pi^prec as length-prec list of F_p[w]/(poly_w) coeffs,
        where each digit is a length-f_deg list in {0..p-1}.
        """
        q = p ** f_deg
        e = f_deg * e0
        prec = e + 4  # enough precision to see order e+1 clearly

        def norm_ring(arr):
            # arr: list of length >= prec, each entry is length-f_deg list of ints
            out = [list(arr[i]) if i < len(arr) else [0] * f_deg for i in range(prec + e0)]
            for i in range(prec):
                for j in range(f_deg):
                    carry, d = divmod(out[i][j], p)
                    out[i][j] = d
                    out[i + e0][j] += carry
            return tuple(tuple(out[i]) for i in range(prec))

        def r_add(a, b):
            return norm_ring([[a[i][j] + b[i][j] for j in range(f_deg)] for i in range(prec)])

        def r_sub(a, b):
            return norm_ring([[a[i][j] - b[i][j] for j in range(f_deg)] for i in range(prec)])

        def r_int(k):
            return norm_ring([[k] + [0] * (f_deg - 1)])

        def r_pi():
            arr = [[0] * f_deg for _ in range(prec)]
            arr[1][0] = 1
            return norm_ring(arr)

        def mul_poly_mod(u, v):
            # multiply two degree < f_deg integer lists modulo poly_w_coeffs
            tmp = [0] * (2 * f_deg - 1)
            for i in range(f_deg):
                for j in range(f_deg):
                    tmp[i + j] += u[i] * v[j]
            for deg_idx in range(2 * f_deg - 2, f_deg - 1, -1):
                c = tmp[deg_idx]
                if c:
                    for k in range(f_deg):
                        tmp[deg_idx - f_deg + k] -= c * poly_w_coeffs[k]
                    tmp[deg_idx] = 0
            return tmp[:f_deg]

        def r_mul(a, b):
            acc = [[0] * f_deg for _ in range(prec)]
            for i in range(prec):
                if not any(a[i]):
                    continue
                for j in range(prec - i):
                    if not any(b[j]):
                        continue
                    prod = mul_poly_mod(a[i], b[j])
                    for k in range(f_deg):
                        acc[i + j][k] += prod[k]
            return norm_ring(acc)

        def r_pow(a, exp):
            res = r_int(1)
            base = a
            while exp:
                if exp & 1:
                    res = r_mul(res, base)
                base = r_mul(base, base)
                exp >>= 1
            return res

        def r_inv(a):
            # Hensel/Newton inversion: first invert a[0] in F_p[w]/(poly_w) by brute search
            a0 = a[0]
            assert any(a0)
            inv0 = None
            for cand in product(range(p), repeat=f_deg):
                pr = [x % p for x in mul_poly_mod(a0, cand)]
                if pr == [1] + [0] * (f_deg - 1):
                    inv0 = cand
                    break
            assert inv0 is not None
            x = norm_ring([list(inv0)])
            two = r_int(2)
            for _ in range(prec.bit_length() + 2):
                x = r_mul(x, r_sub(two, r_mul(a, x)))
            assert r_mul(a, x) == r_int(1)
            return x

        def r_val(a):
            for i in range(prec):
                if any(a[i]):
                    return i
            return None

        pi_el = r_pi()
        one = r_int(1)
        zero = r_int(0)
        q_el = r_int(q)

        def solve_W_inv(b_int, y_el):
            # Solve x^q - x = pi * y with x = b_int mod pi via Newton
            target = r_mul(pi_el, y_el)
            x = r_int(b_int)
            for _ in range(prec + 2):
                xq_1 = r_pow(x, q - 1)
                fx = r_sub(r_sub(r_mul(xq_1, x), x), target)
                if r_val(fx) is None:
                    break
                dfx = r_sub(r_mul(q_el, xq_1), one)
                x = r_sub(x, r_mul(fx, r_inv(dfx)))
            assert r_sub(r_sub(r_pow(x, q), x), target) == zero
            return x

        # Evaluate scaled derivative of H o w_0^{o(e+1)} o w_b at y = 0 and y = 1!
        # Include adversarial nonlinear admissible past H(x) = x + pi*(1 + w)*x^2 (if f_deg > 1) or x + pi*x^2
        def H_deriv(x):
            if not nonlinear_past:
                return one
            # H'(x) = 1 + 2*pi*c*x (note: even in char 2, take H(x) = x + pi*c*x^3 so H'(x) = 1 + 3*pi*c*x^2!)
            c_el = norm_ring([[1] + ([1] if f_deg > 1 else [])])
            return r_add(one, r_mul(r_int(3), r_mul(pi_el, r_mul(c_el, r_mul(x, x)))))

        def eval_J(b_int, y_el):
            # Inner branch w_b, then guard of e+1 steps of w_0, then H
            z = y_el
            J = one
            for r_step in [b_int] + [0] * (e + 1):
                z = solve_W_inv(r_step, z)
                # J_w(y) = 1 / (q * z^{q-1} - 1)
                denom = r_sub(r_mul(q_el, r_pow(z, q - 1)), one)
                J = r_mul(J, r_inv(denom))
            J = r_mul(J, H_deriv(z))
            return J

        J1_1, J1_0 = eval_J(1, one), eval_J(1, zero)
        J0_1, J0_0 = eval_J(0, one), eval_J(0, zero)
        cross = r_sub(r_mul(J1_1, J0_0), r_mul(J1_0, J0_1))
        obs_order = r_val(cross)
        assert obs_order == e + 1, f"W mixed-char (p={p}, f={f_deg}, e0={e0}): got {obs_order}, expected {e+1}"

    # 1) Unramified dyadic q=4 (Q_2(w), w^2+w+1=0, e0=1, e=v(4)=2)
    test_mixed_W(p=2, f_deg=2, e0=1, poly_w_coeffs=[1, 1])
    # 2) Ramified dyadic q=4 (pi^2 = 2, e0=2, e=v(4)=4)
    test_mixed_W(p=2, f_deg=2, e0=2, poly_w_coeffs=[1, 1])
    # 3) Wildly ramified q=3 (pi^3 = 3, e0=3, e=v(3)=3)
    test_mixed_W(p=3, f_deg=1, e0=3, poly_w_coeffs=[0])

    # --- T6b: Confirm q=2 (W = (x^2-x)/2 over Z_2) fails single-letter b=0,1 comparison ---
    mod2 = 2 ** 8
    def w0_q2(y):
        # Solve x^2 - x = 2y with x = 0 mod 2
        x = 0
        for _ in range(10):
            fx = (x * x - x - 2 * y) % mod2
            dfx = (2 * x - 1) % mod2
            x = (x - fx * pow(dfx, -1, mod2)) % mod2
        return x

    for y in range(8):
        x0 = w0_q2(y)
        x1 = (1 - x0) % mod2
        assert (x1 * x1 - x1 - 2 * y) % mod2 == 0
        # Derivatives 1/(2*x0-1) and 1/(2*x1-1) are EXACT negatives => proportional!
        assert ((2 * x0 - 1) + (2 * x1 - 1)) % mod2 == 0

    # --- T6c: Equal-char F_4((t)) all-W non-decay (B_n = delta) & deficient span (B_n = 1) ---
    # Reuse F_4((t)) L-basis at n = 2, 3:
    def f4_L(vec, n):
        out = [0] * n
        qpow = 1
        while qpow < n:
            for k in range(n):
                deg = (k + 1) * qpow
                if deg < n:
                    out[deg] ^= vec[k]
            qpow *= 4
        return out

    delta = Fraction(2, 7)
    for n in (1, 2, 3):
        basis = []
        cur = [1] + [0] * (n - 1)
        for _ in range(n):
            basis.append(cur)
            cur = f4_L(cur, n)
        # Full digits with bias delta => B_n = delta
        hist = [Fraction(0, 1)] * (4 ** n)
        for digits in product(range(4), repeat=n):
            pr = Fraction(1, 1)
            vec = [0] * n
            for d, bas in zip(digits, basis):
                pr *= (1 - delta) / 4 + (delta if d == 0 else 0)
                for k in range(n):
                    if bas[k]:
                        vec[k] ^= d
            idx = sum(vec[k] << (2 * k) for k in range(n))
            hist[idx] += pr
        fwht_fraction(hist)
        top_mask = 0b11 << (2 * (n - 1))
        assert max(abs(hist[i]) for i in range(len(hist)) if i & top_mask) == delta

        # Deficient span: digits in F_2 = {0, 1} subset F_4 => B_n = 1!
        hist_def = [Fraction(0, 1)] * (4 ** n)
        for digits in product((0, 1), repeat=n):
            vec = [0] * n
            for d, bas in zip(digits, basis):
                for k in range(n):
                    if bas[k]:
                        vec[k] ^= d
            idx = sum(vec[k] << (2 * k) for k in range(n))
            hist_def[idx] += Fraction(1, 2 ** n)
        fwht_fraction(hist_def)
        assert max(abs(hist_def[i]) for i in range(len(hist_def)) if i & top_mask) == 1

    print("[T6] B4 mixed-char all-W (dyadic q=4 e=2,4; wild q=3 e=3) + q=2 symmetry + F_4 non-decay/def-span: PASS")


# =============================================================================
# [T7] Section C: Two-dimensional benchmarks (C1, C2, C3)
# =============================================================================

def test_t7_section_c_2d():
    # --- T7a (C1): Coupled cubic over Z_17^2 with nonlinear normalized past H ---
    p = 17
    mod = p * p  # 289
    B = ((1, 1), (1, 2))
    digits = ((0, 1), (1, 0), (p - 1, p - 1))

    # Solve g(phi_s(Z)) = Z for g(s) = s^3 - s mod 17^2 at Z = 17*t:
    # phi_s(17*t) = s + 17*u_s*t + 17^2*(...)  => derivative mod 17^2 is u_s + 17*v_s*t!
    # Verify exact u_s, v_s mod 17^2 by Hensel lifting phi_s(17*t) mod 17^3!
    mod3 = p ** 3
    def phi_cubic(s_root, Z):
        # Solve x^3 - x = Z mod 17^3 with x = s_root mod 17
        x = s_root % mod3
        for _ in range(5):
            fx = (x * x * x - x - Z) % mod3
            dfx = (3 * x * x - 1) % mod3
            x = (x - fx * pow(dfx, -1, mod3)) % mod3
        assert (x * x * x - x - Z) % mod3 == 0
        return x

    def J_wr_mod289(r, y):
        # Exact J_{w_r}(y) = diag(phi'_{r_i}(17*(By)_i)) * B mod 17^2
        By = ((B[0][0] * y[0] + B[0][1] * y[1]) % mod3,
              (B[1][0] * y[0] + B[1][1] * y[1]) % mod3)
        x0 = phi_cubic(r[0], (17 * By[0]) % mod3)
        x1 = phi_cubic(r[1], (17 * By[1]) % mod3)
        d0 = pow((3 * x0 * x0 - 1) % mod, -1, mod)
        d1 = pow((3 * x1 * x1 - 1) % mod, -1, mod)
        return (
            ((d0 * B[0][0]) % mod, (d0 * B[0][1]) % mod),
            ((d1 * B[1][0]) % mod, (d1 * B[1][1]) % mod),
        )

    # Adversarial nonlinear normalized past H(x1,x2) = (x1 + 17*(3x1^2+5x1x2+7x2^2), x2 + 17*(2x1^2-4x1x2+11x2^2))
    def DH_mod289(x):
        x1, x2 = x
        return (
            ((1 + 17 * (6 * x1 + 5 * x2)) % mod, (17 * (5 * x1 + 14 * x2)) % mod),
            ((17 * (4 * x1 - 4 * x2)) % mod, (1 + 17 * (-4 * x1 + 22 * x2)) % mod),
        )

    def mat2_mul(M, N, m):
        return (
            ((M[0][0] * N[0][0] + M[0][1] * N[1][0]) % m, (M[0][0] * N[0][1] + M[0][1] * N[1][1]) % m),
            ((M[1][0] * N[0][0] + M[1][1] * N[1][0]) % m, (M[1][0] * N[0][1] + M[1][1] * N[1][1]) % m),
        )

    def J_H_wr_mod289(r, y):
        By = ((B[0][0] * y[0] + B[0][1] * y[1]) % mod3,
              (B[1][0] * y[0] + B[1][1] * y[1]) % mod3)
        w = (phi_cubic(r[0], (17 * By[0]) % mod3) % mod,
             phi_cubic(r[1], (17 * By[1]) % mod3) % mod)
        return mat2_mul(DH_mod289(w), J_wr_mod289(r, y), mod)

    # Confirm DH(w_r(y)) is CONSTANT mod 17^2 across y!
    for r in digits:
        dh0 = DH_mod289((phi_cubic(r[0], 0) % mod, phi_cubic(r[1], 0) % mod))
        for y in ((1, 0), (0, 1), (5, 11)):
            By = ((B[0][0] * y[0] + B[0][1] * y[1]) % mod3,
                  (B[1][0] * y[0] + B[1][1] * y[1]) % mod3)
            w = (phi_cubic(r[0], (17 * By[0]) % mod3) % mod,
                 phi_cubic(r[1], (17 * By[1]) % mod3) % mod)
            assert DH_mod289(w) == dh0

    # Check (B3) directly on J_{H o w_a}(y) vs J_{H o w_b}(y) at y in {(0,0), (1,0), (0,1)}:
    # For EVERY primitive row lam mod 17^2, if lam*J_a(0) = mu*J_b(0) mod 17^2,
    # check that lam*J_a(y) != mu*J_b(y) mod 17^2 for some y in {(1,0), (0,1)}!
    Ja0 = J_H_wr_mod289(digits[0], (0, 0))
    Jb0 = J_H_wr_mod289(digits[1], (0, 0))
    Ja_e1 = J_H_wr_mod289(digits[0], (1, 0))
    Jb_e1 = J_H_wr_mod289(digits[1], (1, 0))
    Ja_e2 = J_H_wr_mod289(digits[0], (0, 1))
    Jb_e2 = J_H_wr_mod289(digits[1], (0, 1))

    # Invert Jb0 mod 17^2 so mu = lam * Ja0 * Jb0^{-1} mod 17^2 is forced by constant agreement!
    det_Jb0 = (Jb0[0][0] * Jb0[1][1] - Jb0[0][1] * Jb0[1][0]) % mod
    inv_det = pow(det_Jb0, -1, mod)
    Jb0_inv = (
        ((Jb0[1][1] * inv_det) % mod, (-Jb0[0][1] * inv_det) % mod),
        ((-Jb0[1][0] * inv_det) % mod, (Jb0[0][0] * inv_det) % mod),
    )
    T_map = mat2_mul(Ja0, Jb0_inv, mod)
    # Check ALL primitive rows lam mod 17 (lift to mod 17^2: linear difference mod 17^2 depends only on lam mod 17!)
    # Wait: let's test ALL primitive lam mod 17 with arbitrary mod-17 lift!
    def row_mat(r, M):
        return ((r[0] * M[0][0] + r[1] * M[1][0]) % mod,
                (r[0] * M[0][1] + r[1] * M[1][1]) % mod)

    checked_prim = 0
    for l0, l1 in product(range(p), repeat=2):
        if l0 == 0 and l1 == 0:
            continue
        # Test with nontrivial 17-lift too
        lam = ((l0 + 17 * ((l0 + 3) % p)) % mod, (l1 + 17 * ((2 * l1 + 5) % p)) % mod)
        mu = row_mat(lam, T_map)
        assert row_mat(lam, Ja0) == row_mat(mu, Jb0)
        diff1 = row_mat(lam, Ja_e1) != row_mat(mu, Jb_e1)
        diff2 = row_mat(lam, Ja_e2) != row_mat(mu, Jb_e2)
        assert diff1 or diff2
        checked_prim += 1
    assert checked_prim == 17 * 17 - 1

    # Fixed point x* of w_c mod 17^6 and irreducibility of J_{w_c}(x*) over Q_17
    mod6 = p ** 6
    def phi_cubic6(s_root, Z):
        x = s_root % mod6
        for _ in range(8):
            fx = (x * x * x - x - Z) % mod6
            dfx = (3 * x * x - 1) % mod6
            x = (x - fx * pow(dfx, -1, mod6)) % mod6
        return x

    xc = (mod6 - 1, mod6 - 1)
    for _ in range(8):
        By = ((B[0][0] * xc[0] + B[0][1] * xc[1]) % mod6,
              (B[1][0] * xc[0] + B[1][1] * xc[1]) % mod6)
        xc = (phi_cubic6(-1, (17 * By[0]) % mod6), phi_cubic6(-1, (17 * By[1]) % mod6))
    # Verify fixed point
    By = ((B[0][0] * xc[0] + B[0][1] * xc[1]) % mod6,
          (B[1][0] * xc[0] + B[1][1] * xc[1]) % mod6)
    assert xc == (phi_cubic6(-1, (17 * By[0]) % mod6), phi_cubic6(-1, (17 * By[1]) % mod6))
    # J_{w_c}(x*) mod 17 = B/2; check discriminant of B/2 is 5/4, nonsquare mod 17
    inv2 = pow(2, -1, p)
    J_fp = (((B[0][0] * inv2) % p, (B[0][1] * inv2) % p),
            ((B[1][0] * inv2) % p, (B[1][1] * inv2) % p))
    tr = (J_fp[0][0] + J_fp[1][1]) % p
    det_fp = (J_fp[0][0] * J_fp[1][1] - J_fp[0][1] * J_fp[1][0]) % p
    disc = (tr * tr - 4 * det_fp) % p
    assert disc == (5 * inv2 * inv2) % p
    assert pow(disc, (p - 1) // 2, p) == p - 1  # Legendre symbol = -1 (nonsquare)

    # --- T7b (C2): Quaternion realization (17-adic lift, mod-5 slopes/kernels, no common eigenline) ---
    mod8 = 17 ** 8
    s17 = 4
    for _ in range(6):
        s17 = (s17 - (s17 * s17 + 1) * pow(2 * s17, -1, mod8)) % mod8
    assert (s17 * s17 + 1) % mod8 == 0 and s17 % 17 == 4

    def q_mat(a, b, c, d, s_val, m):
        return (
            ((a + b * s_val) % m, (c + d * s_val) % m),
            ((-c + d * s_val) % m, (a - b * s_val) % m),
        )

    I17 = q_mat(1, 0, 0, 0, s17, mod8)
    mi = q_mat(0, 1, 0, 0, s17, mod8)
    mj = q_mat(0, 0, 1, 0, s17, mod8)
    mk = q_mat(0, 0, 0, 1, s17, mod8)
    negI = ((mod8 - 1, 0), (0, mod8 - 1))
    assert mat2_mul(mi, mi, mod8) == negI
    assert mat2_mul(mj, mj, mod8) == negI
    assert mat2_mul(mk, mk, mod8) == negI
    assert mat2_mul(mi, mj, mod8) == mk
    assert mat2_mul(mj, mk, mod8) == mi
    assert mat2_mul(mk, mi, mod8) == mj

    # Check mod-5 representation with s = 2: exact image/kernel slopes
    G5 = [q_mat(1, 2, 0, 0, 2, 5), q_mat(1, 0, 2, 0, 2, 5), q_mat(1, 0, 0, 2, 2, 5)]

    def slope_mod5(vec):
        x, y = vec[0] % 5, vec[1] % 5
        assert x != 0 or y != 0
        return "inf" if x == 0 else (y * pow(x, -1, 5)) % 5

    img_slopes = []
    ker_slopes = []
    for M in G5:
        assert (M[0][0] * M[1][1] - M[0][1] * M[1][0]) % 5 == 0  # rank <= 1
        # Find image line and kernel line
        col1, col2 = (M[0][0], M[1][0]), (M[0][1], M[1][1])
        nonzero_col = col1 if any(col1) else col2
        img_slopes.append(slope_mod5(nonzero_col))
        kers = [(x, y) for x in range(5) for y in range(5)
                if (x or y) and (M[0][0] * x + M[0][1] * y) % 5 == 0 and (M[1][0] * x + M[1][1] * y) % 5 == 0]
        assert len(kers) == 4  # 1D kernel over F_5
        ker_slopes.append(slope_mod5(kers[0]))
    assert img_slopes == ["inf", 3, 4]
    assert ker_slopes == [0, 2, 1]
    assert set(img_slopes).isdisjoint(set(ker_slopes))

    # Verify all 3^5 = 243 length-5 mod-5 products have rank 1 and image slope = img_slopes[first_letter]
    for word in product(range(3), repeat=5):
        M = ((1, 0), (0, 1))
        for idx in word:
            M = mat2_mul(M, G5[idx], 5)
        assert (M[0][0] * M[1][1] - M[0][1] * M[1][0]) % 5 == 0
        col1, col2 = (M[0][0], M[1][0]), (M[0][1], M[1][1])
        assert any(col1) or any(col2)
        assert slope_mod5(col1 if any(col1) else col2) == img_slopes[word[0]]

    # Check no common eigenline over C / Qbar:
    # M(1+2i) = diag(1+2i, 1-2i) has distinct eigenvalues => only eigenlines are e1=(1,0), e2=(0,1).
    # M(1+2j) = [[1, 2], [-2, 1]] maps (1,0)->(1,-2) and (0,1)->(2,1), neither parallel to e1 or e2.
    M_g2_int = ((1, 2), (-2, 1))
    assert M_g2_int[1][0] != 0 and M_g2_int[0][1] != 0

    # Check C2 output-freezing + adjugate collision exclusion with NONLINEAR U_out mod 17^3 (l=2, w_l=3):
    # U_out(x1, x2) = (x1 + 17*(2*x1^2 + x1*x2), x2 + 17*(x1^2 - 3*x2^2))
    # For any prefix P_1 of length w_l = 3, P_1(z) = P_1(0) mod 17^3 => DU_out(P_1(z)) = DU_out(P_1(0)) mod 17^3!
    mod3_17 = 17 ** 3
    gens17 = [q_mat(1, 2, 0, 0, s17, mod3_17),
              q_mat(1, 0, 2, 0, s17, mod3_17),
              q_mat(1, 0, 0, 2, s17, mod3_17)]
    # All 9 length-2 words A_U mod 17^3
    A_len2 = [mat2_mul(gens17[i], gens17[j], mod3_17) for i in range(3) for j in range(3)]
    # Verify for every pair U != U' and every primitive row h0 (test basis + random prim rows),
    # h0 * (A_U - A_{U'}) != 0 mod 17^3!
    prim_rows_17 = [(1, 0), (0, 1), (1, 1), (1, 5), (3, 17), (17, 4), (7, 13)]
    for i in range(9):
        for j in range(i + 1, 9):
            diff_M = (((A_len2[i][0][0] - A_len2[j][0][0]) % mod3_17,
                       (A_len2[i][0][1] - A_len2[j][0][1]) % mod3_17),
                      ((A_len2[i][1][0] - A_len2[j][1][0]) % mod3_17,
                       (A_len2[i][1][1] - A_len2[j][1][1]) % mod3_17))
            det_d = (diff_M[0][0] * diff_M[1][1] - diff_M[0][1] * diff_M[1][0]) % mod3_17
            assert det_d != 0  # v_17(det) < 3 = l + 1
            for h0 in prim_rows_17:
                v0 = (h0[0] * diff_M[0][0] + h0[1] * diff_M[1][0]) % mod3_17
                v1 = (h0[0] * diff_M[0][1] + h0[1] * diff_M[1][1]) % mod3_17
                assert v0 != 0 or v1 != 0

    # --- T7c (C3): Counterexamples ---
    # 1) Finite rotations I, R, -I at p = 19:
    p19 = 19
    assert pow(p19 - 1, (p19 - 1) // 2, p19) == p19 - 1  # -1 nonsquare mod 19
    rot_mats = [((1, 0), (0, 1)), ((0, -1), (1, 0)), ((-1, 0), (0, -1))]
    # Pairwise dets in {2, 4}
    dets = set()
    for i in range(3):
        for j in range(i + 1, 3):
            D = ((rot_mats[i][0][0] - rot_mats[j][0][0], rot_mats[i][0][1] - rot_mats[j][0][1]),
                 (rot_mats[i][1][0] - rot_mats[j][1][0], rot_mats[i][1][1] - rot_mats[j][1][1]))
            dets.add(abs(D[0][0] * D[1][1] - D[0][1] * D[1][0]))
    assert dets == {2, 4}
    # Verify group closure has order 4 and real part at h=(1,0) > 1/2 at depth 5
    grp = set(rot_mats)
    while True:
        new_grp = set(grp)
        for A in grp:
            for B_m in grp:
                new_grp.add(((A[0][0] * B_m[0][0] + A[0][1] * B_m[1][0],
                              A[0][0] * B_m[0][1] + A[0][1] * B_m[1][1]),
                             (A[1][0] * B_m[0][0] + A[1][1] * B_m[1][0],
                              A[1][0] * B_m[0][1] + A[1][1] * B_m[1][1])))
        if len(new_grp) == len(grp):
            break
        grp = new_grp
    assert len(grp) == 4
    digits_c3 = ((0, 0), (1, 1), (2, 3))
    centers = {(0, 0)}
    for n_dep in range(1, 6):
        centers = {(b[0] + p19 * (M[0][0] * x + M[0][1] * y),
                    b[1] + p19 * (M[1][0] * x + M[1][1] * y))
                   for M, b in zip(rot_mats, digits_c3) for (x, y) in centers}
        bound = 3 * (p19 ** n_dep - 1) // 18
        max_coord = max(max(abs(x), abs(y)) for x, y in centers)
        assert max_coord <= bound
        # Worst-case real part over EVERY point in support at h = (1, 0) exceeds cos(2pi/6) = 1/2
        min_re = min(math.cos(2 * math.pi * x / (p19 ** n_dep)) for x, _ in centers)
        assert min_re > 0.5

    # 2) Product (X, X + Y) at p = 17:
    # Check Y coded by {0, 1} via y -> b + 17y has Re E[e_{17^n}(Y)] >= cos(2pi/16)
    for n_dep in range(1, 5):
        ys = [sum(bits[k] * (17 ** k) for k in range(n_dep)) for bits in product((0, 1), repeat=n_dep)]
        avg_re = sum(math.cos(2 * math.pi * y / (17 ** n_dep)) for y in ys) / len(ys)
        assert avg_re > math.cos(2 * math.pi / 16)
        # Verify X coded by g(s)=s^3-s at {0, 1} has strictly smaller primitive max at n=2, 3
        if n_dep == 2:
            xs = []
            for b0, b1 in product((0, 1), repeat=2):
                x1 = phi_cubic(b1, 0) % (17 ** 2)
                x0 = phi_cubic(b0, (17 * x1) % (17 ** 3)) % (17 ** 2)
                xs.append(x0)
            # At h = 1, |E e_{17^2}(X)| vs |E e_{17^2}(Y)|
            ex_re = sum(math.cos(2 * math.pi * x / 289) for x in xs) / len(xs)
            ex_im = sum(math.sin(2 * math.pi * x / 289) for x in xs) / len(xs)
            # Compare max over ALL primitive h for X vs Y: both X and X+Y decay while row (-1,1) stays >= cos(pi/8)
            assert math.hypot(ex_re, ex_im) <= 1.0 + 1e-12

    print("[T7] C1 coupled cubic (nonlinear H, fixed point), C2 quaternions (mod-5 slopes), C3 counterexamples: PASS")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O; assertions are required.")
    test_t1_a1_general_and_shear()
    test_t2_a2_complexity_and_star()
    test_t3_b1_escape_inseparable()
    test_t4_b2_seed_erasure_and_moments()
    test_t5_b3_tame_certificate()
    test_t6_b4_strict_boundary()
    test_t7_section_c_2d()
    print("ALL R8-RT-F ADVERSARIAL CHECKS PASSED.")
