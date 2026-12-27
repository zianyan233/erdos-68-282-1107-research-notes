# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent adversarial red-team stress tests for R7-F."""

import cmath
import math
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb


def v_p(n, p, cap=100):
    if n == 0:
        return cap
    k = 0
    while k < cap and n % p == 0:
        k += 1
        n //= p
    return k


# =====================================================================
# TEST 1: Direction A — Exact Coupled Disintegration, Spacing=4, Boundary Pins
# =====================================================================

def test_direction_a_disintegration():
    # Two-branch unequal-width (e in {1,2}) system over Z_3 with nontrivial
    # admissible output U(x) = x + 3 x^2 and time-inhomogeneous Markov transitions.
    # Exact spacing = 4 exterior letters between slots AND 4 at both ends!
    # Wait: to keep exact enumeration fast, use interval length 14:
    # Let slot length L = 1 (single-letter slots with two distinct branches,
    # sufficient to test the exact algebraic disintegration law at spacing=4
    # and 4 letters at each end: 0,1,2,3 | 4 (slot1) | 5,6,7,8 | 9 (slot2) | 10,11,12,13).
    # Wait: 2^14 = 16,384 paths — completely exact brute-force enumeration!
    # Also test a 3-letter alphabet at each step so failures exist (2 prescribed + 1 failure)!
    # With 3 letters at slot positions (4, 9) and 2 letters at exterior positions:
    # total paths = 2^12 * 3^2 = 36,864 — super fast and exercises BOTH success & failure classes!

    n_len = 14
    slots = (4, 9)  # slot1 at 4, slot2 at 9
    # Exterior: [0,1,2,3], [5,6,7,8], [10,11,12,13] — exact spacing 4 everywhere!
    # Pinned: 0 (first), 3 (l1), 5 (r1), 8 (l2), 10 (r2), 13 (last), plus slots (4, 9)
    # Free stretches: (1, 2), (6, 7), (11, 12) — 2 free letters in each stretch!
    free_stretches = ((1, 2), (6, 7), (11, 12))
    pinned_ext = (0, 3, 5, 8, 10, 13)

    def alphabet(pos):
        return (0, 1, 2) if pos in slots else (0, 1)

    # Time-inhomogeneous positive Markov law with denominator 10 (all probs >= 1/10 = beta)
    beta = F(1, 10)

    def init_prob(x0):
        # Test BOTH non-uniform initial law (i0=0) AND past-conditioned law
        return F(3, 10) if x0 == 0 else F(7, 10)

    def trans_prob(pos, src, dst):
        # Transition from pos to pos+1
        nxt = alphabet(pos + 1)
        if len(nxt) == 2:
            # Asymmetric time-varying probabilities in [2/10, 8/10]
            p0 = F(2 + ((3 * pos + 5 * src + 1) % 7), 10)
            return p0 if dst == 0 else 1 - p0
        else:
            # 3 destinations: probs in [1/10, 7/10]
            a = 1 + ((pos + 2 * src) % 3)       # 1,2,3
            b = 2 + ((2 * pos + src) % 3)       # 2,3,4
            c = 10 - a - b                       # 3..7
            return F((a, b, c)[dst], 10)

    # Verify Markov stochasticity and beta floor
    assert init_prob(0) + init_prob(1) == 1
    assert min(init_prob(0), init_prob(1)) >= beta
    for pos in range(n_len - 1):
        for src in alphabet(pos):
            row = [trans_prob(pos, src, dst) for dst in alphabet(pos + 1)]
            assert sum(row) == 1
            assert min(row) >= beta

    def path_prob(path):
        p = init_prob(path[0])
        for i in range(n_len - 1):
            p *= trans_prob(i, path[i], path[i + 1])
        return p

    # Reveal O: exterior letters + for each slot, {0, 1} is success class (code 9), {2} is failure (code 2)
    def reveal_class(x):
        return 9 if x in (0, 1) else 2

    def reveal(path):
        s = list(path)
        for j in slots:
            s[j] = reveal_class(s[j])
        return tuple(s)

    groups = defaultdict(list)
    total_mass = F(0)
    for path in product(*(alphabet(i) for i in range(n_len))):
        pr = path_prob(path)
        total_mass += pr
        groups[reveal(path)].append((path, pr))
    assert total_mass == 1

    # Check exact coupled law Q(P, P') formula & second disintegration
    def slot_kernel(l_val, x_val, r_val, pos):
        return trans_prob(pos - 1, l_val, x_val) * trans_prob(pos, x_val, r_val)

    def w_ext_factor(path):
        # Product of init_prob and transitions NOT touching slots
        val = init_prob(path[0])
        for i in range(n_len - 1):
            if i not in slots and (i + 1) not in slots:
                val *= trans_prob(i, path[i], path[i + 1])
        return val

    # Group coupled pairs by pinned data Pi = (pinned_ext values, slot values of P and P')
    by_pin = defaultdict(lambda: defaultdict(F))
    diag_prob = F(0)
    total_q = F(0)
    # Also check Pr(P = P' | P_ext) <= (1 - rho)^2
    ext_diag = defaultdict(F)
    ext_mass = defaultdict(F)
    rho = beta ** 2  # L = 1, so L + 1 = 2 transitions in K_j

    for rev, items in groups.items():
        g_mass = sum(pr for _, pr in items)
        p_ext = tuple(rev[i] for i in range(n_len) if i not in slots)
        ext_mass[p_ext] += g_mass
        for p, wp in items:
            for q, wq in items:
                q_pair = wp * wq / g_mass
                total_q += q_pair
                if p == q:
                    diag_prob += q_pair
                    ext_diag[p_ext] += q_pair

                # Check exact coupled weight formula from R7-F line 93
                formula = w_ext_factor(p)
                for j in slots:
                    l_v, r_v = p[j - 1], p[j + 1]
                    k_x = slot_kernel(l_v, p[j], r_v, j)
                    k_y = slot_kernel(l_v, q[j], r_v, j)
                    cls = (0, 1) if p[j] in (0, 1) else (2,)
                    denom = sum(slot_kernel(l_v, z, r_v, j) for z in cls)
                    formula *= (k_x * k_y) / denom
                assert q_pair == formula

                # Store under pinned data Pi
                pi_key = (
                    tuple(p[i] for i in pinned_ext),
                    tuple((p[j], q[j]) for j in slots),
                )
                free_key = tuple(tuple(p[i] for i in st) for st in free_stretches)
                by_pin[pi_key][free_key] += q_pair

    assert total_q == 1
    # Check eq. (5) conditionally on EVERY exterior tuple and unconditionally
    for p_ext, em in ext_mass.items():
        assert ext_diag[p_ext] / em <= (1 - rho) ** len(slots)
    assert diag_prob <= (1 - rho) ** len(slots)

    # Now verify that conditional on EVERY pin Pi (especially P != P' and each last differing slot v),
    # the free stretches are EXACTLY independent ordinary Markov bridges with next-letter prob <= 1 - beta^2!
    def exact_bridge_dist(start_pos, left_val, right_val, length):
        # Free positions start_pos, ..., start_pos + length - 1
        # Fixed endpoints at start_pos - 1 (= left_val) and start_pos + length (= right_val)
        dist = {}
        for mid in product((0, 1), repeat=length):
            w = trans_prob(start_pos - 1, left_val, mid[0])
            for k in range(length - 1):
                w *= trans_prob(start_pos + k, mid[k], mid[k + 1])
            w *= trans_prob(start_pos + length - 1, mid[-1], right_val)
            dist[mid] = w
        z = sum(dist.values())
        return {k: v / z for k, v in dist.items()}

    pin_checked = 0
    diff_pin_checked = 0
    max_cond_letter_prob = F(0)
    for pi_key, free_dist in by_pin.items():
        p_ext_vals, slot_pairs = pi_key
        # p_ext_vals corresponds to indices (0, 3, 5, 8, 10, 13)
        b0 = exact_bridge_dist(1, p_ext_vals[0], p_ext_vals[1], 2)
        b1 = exact_bridge_dist(6, p_ext_vals[2], p_ext_vals[3], 2)
        b2 = exact_bridge_dist(11, p_ext_vals[4], p_ext_vals[5], 2)
        z_pin = sum(free_dist.values())
        assert len(free_dist) == 64  # 4 * 4 * 4
        for f0, p0 in b0.items():
            for f1, p1 in b1.items():
                for f2, p2 in b2.items():
                    assert free_dist[(f0, f1, f2)] / z_pin == p0 * p1 * p2
        # Check sequential next-letter dispersion bound <= 1 - beta^2 on every bridge
        for br in (b0, b1, b2):
            for first_bit in (0, 1):
                p_first = br[(first_bit, 0)] + br[(first_bit, 1)]
                max_cond_letter_prob = max(max_cond_letter_prob, p_first)
                assert p_first <= 1 - beta ** 2
                for second_bit in (0, 1):
                    p_second = br[(first_bit, second_bit)] / p_first
                    max_cond_letter_prob = max(max_cond_letter_prob, p_second)
                    assert p_second <= 1 - beta ** 2
        pin_checked += 1
        if any(a != b for a, b in slot_pairs):
            diff_pin_checked += 1

    assert diff_pin_checked > 0
    print(f"[T1] Disintegration PASS: {pin_checked} pins ({diff_pin_checked} off-diag), "
          f"Pr(P=P')={float(diag_prob):.4f} <= {(1-float(rho))**2:.4f}, "
          f"max bridge step prob={float(max_cond_letter_prob):.4f} <= {1-float(beta**2):.4f}")


def test_direction_a_divided_diff_and_replacement():
    # Stress test eq. (3) on adversarial series with R'(0)=0 and in char 3 with R'==0 identically!
    # 1) Over Z_3: R(y) = 1 + 3^2 * (y^3 + 3 y^4 + 9 y^5), q=2, d=3.
    #    For w = 8 > 2, D = ceil((8-2)/3) = 2. Check every residue a mod 3^8 lies in <= 3 balls mod 3^2!
    mod_w = 3 ** 8
    mod_d = 3 ** 2
    by_res = defaultdict(set)
    for y in range(mod_w):
        val = (1 + 9 * (pow(y, 3, mod_w) + 3 * pow(y, 4, mod_w) + 9 * pow(y, 5, mod_w))) % mod_w
        by_res[val].add(y % mod_d)
    assert max(len(s) for s in by_res.values()) <= 3

    # 2) Over F_3[[t]] (char 3, R'(y) === 0 identically!):
    #    R(y) = 1 + t^2 * (y^3 + t y^6), q=2, d=3, w=8 => D=2.
    #    Represent elements of F_3[t]/(t^8) as length-8 tuples over F_3.
    #    y^3 in F_3[t]/(t^8) depends only on y0, y1, y2: (y0 + y1 t + y2 t^2)^3 = y0^3 + y1^3 t^3 + y2^3 t^6!
    by_res3 = defaultdict(set)
    for coeffs in product(range(3), repeat=3):  # y mod t^3 suffices for t^2 y^3 mod t^8
        y0, y1, y2 = coeffs
        # y^3 mod t^6 = y0 + y1 t^3 (since a^3 = a in F_3)
        # y^6 mod t^5 = (y0 + y1 t^3)^2 = y0^2 + 2 y0 y1 t^3
        # t^2 (y^3 + t y^6) mod t^8:
        # t^2: y0, t^3: y0^2, t^5: y1, t^6: 2 y0 y1
        res = (y0 % 3, (y0 * y0) % 3, y1 % 3, (2 * y0 * y1) % 3)
        by_res3[res].add((y0, y1))  # balls of depth D=2
    assert max(len(s) for s in by_res3.values()) <= 3
    print("[T1b] Eq. (3) divided-difference ball bound PASS (Z_3 critical & F_3[[t]] R'==0)")


def test_direction_a_unequal_width_stopping_replacement():
    # Explicitly test replacing V(0) by a deeper future point Y when u = t(P) varies
    # with the free exterior letters and stopping time v' = n - s - u - w + j >= w!
    # Over Z_3: w0(x) = 3x + 9x^2 (e=1), w1(x) = 1 + 9x + 27x^2 (e=2), U(x) = x + 3x^2.
    w = 3
    mod_w = 3 ** w  # 27
    mod_hi = 3 ** 16
    n_cond = 13
    s_past = 0

    def branch_val_deriv(bit, x):
        # Returns (w_bit(x) mod mod_hi, Lambda_{w_bit}(x) mod mod_hi, e_bit)
        if bit == 0:
            val = (3 * x + 9 * x * x) % mod_hi
            lam = (1 + 6 * x) % mod_hi  # w0'(x) / 3
            return val, lam, 1
        else:
            val = (1 + 9 * x + 27 * x * x) % mod_hi
            lam = (1 + 6 * x) % mod_hi  # w1'(x) / 9
            return val, lam, 2

    def eval_word(word, x):
        # Returns (W(x), Lambda_W(x), t(W))
        cur_x = x % mod_hi
        lam = 1
        t_tot = 0
        for bit in reversed(word):
            cur_x, d, e = branch_val_deriv(bit, cur_x)
            lam = (lam * d) % mod_hi
            t_tot += e
        return cur_x, lam, t_tot

    def eval_with_U(word, x):
        wx, lam_w, t_w = eval_word(word, x)
        # U'(y) = 1 + 6y
        lam_u = (1 + 6 * wx) % mod_hi
        return (wx + 3 * wx * wx) % mod_hi, (lam_u * lam_w) % mod_hi, t_w

    # Two distinct prefixes P_le != P'_le with EQUAL precision (t=3: (0,1) vs (1,0))
    # followed by varying common suffix W_common of length 2 (precision u_comm in {2,3,4}),
    # followed by a 6-letter future whose stopped prefix V has first precision v' >= n - u - w.
    p_le, q_le = (0, 1), (1, 0)
    checked = 0
    for w_comm in product((0, 1), repeat=2):
        u_tot = 3 + sum(1 if b == 0 else 2 for b in w_comm)
        thresh = n_cond - s_past - u_tot - w
        assert thresh >= w  # ensures v' >= w
        P_full = p_le + w_comm
        Q_full = q_le + w_comm
        for fut in product((0, 1), repeat=7):
            # Stop V at first precision >= thresh
            prec = 0
            stop_idx = 0
            for idx, b in enumerate(fut):
                prec += 1 if b == 0 else 2
                if prec >= thresh:
                    stop_idx = idx + 1
                    break
            assert prec >= thresh >= w
            V0, _, _ = eval_word(fut[:stop_idx], 0)
            X_fut, _, _ = eval_word(fut, 0)
            assert (X_fut - V0) % mod_w == 0

            # Full collision test at V(0)
            _, lam_P, t_P = eval_with_U(P_full, V0)
            _, lam_Q, t_Q = eval_with_U(Q_full, V0)
            assert t_P == t_Q == u_tot
            coll_V0 = (lam_P - lam_Q) % mod_w == 0

            # Reduced ratio test R(Y) == 1 mod 3^w at Y = W_common(X_fut)
            Y, _, _ = eval_word(w_comm, X_fut)
            _, lam_Ple, _ = eval_with_U(p_le, Y)
            _, lam_Qle, _ = eval_with_U(q_le, Y)
            coll_Y = (lam_Ple * pow(lam_Qle, -1, mod_w) - 1) % mod_w == 0
            assert coll_V0 == coll_Y
            checked += 1
    assert checked == 4 * 128
    print(f"[T1c] Unequal-width V(0)->Y stopping congruence PASS: {checked} full-vs-reduced checks")


# =====================================================================
# TEST 2: Direction B — Carry-Matching (10)-(12), Resonant Numerators,
#         Adversarial 17-adic Past Forcing d=2 in (13)
# =====================================================================

def conv_mod(a, b):
    n = len(a)
    out = [0.0] * n
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                out[(i + j) % n] += u * v
    return out


def mismatch_val(hist, p):
    step = len(hist) // p
    return sum(max(0.0, hist[i] - hist[i - step]) for i in range(len(hist)))


def dft_mod(arr):
    n = len(arr)
    out = []
    for h in range(n):
        s = 0j
        for x, w in enumerate(arr):
            if w:
                s += w * cmath.exp(2j * math.pi * (h * x % n) / n)
        out.append(s)
    return out


def test_direction_b_carries_and_moments():
    # Stress-test (10)-(12) across p=2,3,5 with resonant numerators and unrenormalized sublaws!
    checked = 0
    for p, n in ((2, 4), (3, 3), (5, 2)):
        M = p ** n
        sp = math.sin(math.pi / p)
        # Build several adversarial laws:
        # 1) Resonant arithmetic progression (strong single primitive mode)
        # 2) Markov 2-branch law with unequal weights (beta = 0.2)
        # 3) Concentrated near 0 (positive real projection)
        laws = []
        # Law 1: concentrated on {0, 1, ..., p^(n-1)-1} shifted by 0 vs p^(n-1)
        law1 = [0.0] * M
        for x in range(M):
            law1[x] = 0.8 / (M // p) if x < M // p else 0.2 / (M - M // p)
        laws.append(("resonant-top-digit", law1))

        # Law 2: genuine 2-branch width-1 Markov law on digits {0, 1} with beta=0.2
        law2 = [0.0] * M
        for bits in product((0, 1), repeat=n):
            w = 0.3 if bits[0] == 0 else 0.7
            x = bits[0]
            for j in range(1, n):
                p0 = 0.2 if (bits[j - 1] + j) % 2 == 0 else 0.8
                w *= p0 if bits[j] == 0 else (1.0 - p0)
                x += bits[j] * (p ** j)
            law2[x] += w
        laws.append(("markov-2branch", law2))

        for name, mu in laws:
            assert abs(sum(mu) - 1.0) < 1e-12
            hat_mu = dft_mod(mu)
            B_n = max(abs(hat_mu[h]) for h in range(M) if h % p != 0)

            # Test both unpruned (e=0) and pruned sublaw (delete 30% of mass from selected bins)
            for prune in (False, True):
                if not prune:
                    nu = list(mu)
                    e_budget = 0.0
                else:
                    # Delete every third bin; true error budget = deleted mass (worst-case conditional bound 1)
                    nu = [0.0 if i % 3 == 0 else w for i, w in enumerate(mu)]
                    deleted = [w if i % 3 == 0 else 0.0 for i, w in enumerate(mu)]
                    hat_del = dft_mod(deleted)
                    e_budget = max(abs(hat_del[h]) for h in range(M) if h % p != 0)

                hat_nu = dft_mod(nu)
                b_star = max(abs(hat_nu[h]) for h in range(M) if h % p != 0)
                assert abs(B_n - b_star) <= e_budget + 1e-12

                # Check monotonicity of 2r-moment over ALL modes: sum |hat_nu|^{2r} <= sum |hat_mu|^{2r}
                for r in (1, 2, 3):
                    mom_nu = sum(abs(z) ** (2 * r) for z in hat_nu)
                    mom_mu = sum(abs(z) ** (2 * r) for z in hat_mu)
                    assert mom_nu <= mom_mu + 1e-9

                # Check (11) and exact moment-version (12) for k=1..5
                hist = [1.0] + [0.0] * (M - 1)
                for k in range(1, 6):
                    hist = conv_mod(hist, nu)
                    T_nk = mismatch_val(hist, p)
                    # Check (11)
                    lo_11 = max(0.0, (T_nk * (M ** -0.5)) ** (1.0 / k) - e_budget)
                    hi_11 = e_budget + (T_nk / sp) ** (1.0 / k)
                    assert lo_11 <= B_n + 1e-10
                    assert B_n <= hi_11 + 1e-10
                    # Check (12) using exact moment C_r = (sum |hat_mu|^{2r})^{1/2} for r < k
                    for r in range(1, k):
                        C_r = math.sqrt(sum(abs(z) ** (2 * r) for z in hat_mu))
                        lo_12 = max(0.0, (T_nk / C_r) ** (1.0 / (k - r)) - e_budget)
                        assert lo_12 <= B_n + 1e-10
                    checked += 1

    # Also test R6-F (M) bound directly on a 3-branch unequal-width (E=2) Markov law at p=2, w=4!
    # Branches: w1(x) = 0 + 2x (e=1), w2(x) = 1 + 4x (e=2), w3(x) = 3 + 4x (e=2), beta = 0.25
    p, E, w = 2, 2, 4
    L = 2 * E
    beta = 0.25
    theta = math.sqrt(1.0 - 4.0 * (beta ** 2) * (p ** (-2 * L)))
    # Build exact law modulo 2^4 by stopping at precision >= 4
    law_unequal = [0.0] * (2 ** w)

    def dfs_unequal(val, prec, prob, prev):
        if prec >= w:
            law_unequal[val % (2 ** w)] += prob
            return
        # Transition probabilities >= 0.25
        probs = (0.4, 0.35, 0.25) if prev == 0 else (0.25, 0.3, 0.45)
        branches = ((0, 1), (1, 2), (3, 2))  # (center, width)
        for idx, (c, e) in enumerate(branches):
            dfs_unequal(val + c * (2 ** prec), prec + e, prob * probs[idx], idx % 2)

    dfs_unequal(0, 0, 1.0, 0)
    assert abs(sum(law_unequal) - 1.0) < 1e-12
    hat_u = dft_mod(law_unequal)
    for r in (1, 4, 8, 12):
        lhs = sum(abs(z) ** (2 * r) for z in hat_u)
        rhs = (p ** L) * ((1.0 + (p ** L) * (theta ** (r // L))) ** w)
        assert lhs <= rhs + 1e-9

    print(f"[T2a] Carry-matching (10)-(12) & R6-F (M) PASS: {checked} checks + unequal-width (M)")


def poly_mul_exact(a, b, length):
    out = [F(0)] * length
    for i, u in enumerate(a[:length]):
        if u:
            for j, v in enumerate(b[:length - i]):
                out[i + j] += u * v
    return out


def poly_inv_exact(a, length):
    # Invert formal series with a[0] != 0 over Q
    inv0 = F(1) / a[0]
    res = [inv0] + [F(0)] * (length - 1)
    for k in range(1, length):
        s = sum(a[j] * res[k - j] for j in range(1, min(k + 1, len(a))))
        res[k] = -s * inv0
    return res


def test_direction_b_17adic_adversarial_past():
    # 1) Independently compute Phi(Z) and Phi''/Phi' and P''/P' in EXACT rational arithmetic Q[[Z]]!
    # P(x) = x(x-1)(x-2)(x-3)/(-6) = x - 11/6 x^2 + x^3 - 1/6 x^4
    P_poly = [F(0), F(1), F(-11, 6), F(1), F(-1, 6)]
    P_d = [j * P_poly[j] for j in range(1, len(P_poly))]
    P_dd = [j * P_d[j] for j in range(1, len(P_d))]
    P_logd = poly_mul_exact(P_dd, poly_inv_exact(P_d, 5), 5)
    assert P_logd[0] == F(-11, 3) and P_logd[1] == F(-67, 9)

    # Solve P(Phi(Z)) = P(Z) with Phi(0) = 1 in Q[[Z]] up to Z^6
    N = 7
    Phi = [F(1)] + [F(0)] * (N - 1)
    P_d_at_1 = sum(P_d)  # -1/3
    assert P_d_at_1 == F(-1, 3)
    for k in range(1, N):
        # Evaluate P(Phi) up to Z^k
        val = [F(0)] * (k + 1)
        for c in reversed(P_poly):
            val = poly_mul_exact(val, Phi, k + 1)
            val[0] += c
        rhs_k = P_poly[k] if k < len(P_poly) else F(0)
        Phi[k] = (rhs_k - val[k]) / P_d_at_1
    assert Phi[:5] == [F(1), F(-3), F(10), F(-60), F(460)]

    Phi_d = [j * Phi[j] for j in range(1, N)]
    Phi_dd = [j * Phi_d[j] for j in range(1, N - 1)]
    Phi_logd = poly_mul_exact(Phi_dd, poly_inv_exact(Phi_d, 5), 5)
    assert Phi_logd[:3] == [F(-20, 3), F(680, 9), F(-25280, 27)]

    # 2) Adversarial past A(x) = x + (17*c/2) x^2 (admissible normalized in Z_17[x]!)
    #    Choose c in Z_17 so that the Z^1 coefficient of (F'/F) vanishes modulo 17^5,
    #    forcing equal-orientation run ratios to ACTUALLY realize d = 2 (last maximal index = 2)!
    #    Here F(Z) = A'(Phi(Z)) * Phi'(Z) = (1 + 17*c*Phi(Z)) * Phi'(Z).
    #    F'/F = Phi''/Phi' + 17*c*Phi' / (1 + 17*c*Phi).
    #    Wait: for fixed z_1 = 0 and g = 2, let's choose c mod 17^6 so [Z^1](F'/F) == 0 mod 17^6!
    #    [Z^1](17*c*Phi'/(1+17*c*Phi)) = 17*c * ([Z^1]Phi'*(1+17*c) - [Z^0]Phi' * 17*c*[Z^1]Phi) / (1+17*c)^2.
    #    Just solve for c by Hensel lifting mod 17^5!
    p = 17
    g = 2
    cap = 12
    mod = p ** cap

    def phi_mod(length, m):
        # Solve (-6 P)(u) = (-6 P)(Z) with u(0)=1 mod m
        poly = [0, -6, 11, -6, 1]
        inv_d = pow(sum(j * poly[j] for j in range(1, 5)), -1, m)
        u = [1] + [0] * (length - 1)
        for k in range(1, length):
            val = [0] * (k + 1)
            for coef in reversed(poly):
                nxt = [0] * (k + 1)
                for i, a in enumerate(val):
                    if a:
                        for j, b in enumerate(u[:k + 1 - i]):
                            nxt[i + j] = (nxt[i + j] + a * b) % m
                val = nxt
                val[0] = (val[0] + coef) % m
            rhs = poly[k] if k < 5 else 0
            u[k] = (rhs - val[k]) * inv_d % m
        return u

    phi_m = phi_mod(cap + 1, mod)
    phid_m = [j * phi_m[j] % mod for j in range(1, cap + 1)]

    def mul_m(a, b):
        out = [0] * cap
        for i, x in enumerate(a[:cap]):
            if x:
                for j, y in enumerate(b[:cap - i]):
                    out[i + j] = (out[i + j] + x * y) % mod
        return out

    def subst_run(F_ser, z, sign):
        return [
            sum(coef * comb(i, j) * pow(p * z, i - j, mod) for i, coef in enumerate(F_ser) if i >= j)
            * pow(sign * (p ** (g + 1)), j, mod) % mod
            for j in range(cap)
        ]

    z1_run, z2_run = 0, 3 - 17 * 3  # (b0,b0) vs (b3,b3), both sign +1, v(Delta)=1

    def eval_x1_and_series(c_val):
        # A(x) = x + (17*c_val/2) x^2 (admissible in Z_17[x]), A'(x) = 1 + 17*c_val*x
        Ap = [(17 * c_val * x) % mod for x in phi_m[:cap]]
        Ap[0] = (Ap[0] + 1) % mod
        F_ser = mul_m(Ap, phid_m)
        a_s = subst_run(F_ser, z1_run, +1)
        b_s = subst_run(F_ser, z2_run, +1)
        x1_coeff = (a_s[1] * b_s[0] - a_s[0] * b_s[1]) % mod
        return x1_coeff, F_ser, a_s, b_s

    # Notice v_17(x1_coeff) >= 5 for all c, and d(x1_coeff)/dc has v_17 = 5 (unit * 17^5),
    # so Hensel lifting kills x1_coeff mod 17^10 and forces d_obs == 2!
    c_sol = 0
    for k in range(5, 10):
        step = p ** (k - 5)
        found = False
        for d_digit in range(p):
            cand = c_sol + d_digit * step
            x1_c, _, _, _ = eval_x1_and_series(cand)
            if x1_c % (p ** (k + 1)) == 0:
                c_sol = cand
                found = True
                break
        assert found, f"Failed Hensel lift at step {k}"

    x1_chk, F_adv, a_ser, b_ser = eval_x1_and_series(c_sol)
    assert x1_chk % (p ** 10) == 0

    vals = [v_p((a_ser[l] * b_ser[0] - a_ser[0] * b_ser[l]) % mod, p, cap) for l in range(1, cap)]
    q_obs = min(vals)
    d_obs = len(vals) - vals[::-1].index(q_obs)
    assert d_obs == 2, f"Expected d=2 to be realized, got d={d_obs}, vals={vals[:5]}"
    assert q_obs == 1 + 2 * (g + 1)  # v(Delta)=1, 2*(g+1)=6 => q=7 <= g + 2*(g+1) = 8!

    # 3) Test degenerate opposite-orientation case Delta = 0 (z1 = -z2 = 0, sign1=+1, sign2=-1)
    a_opp = subst_run(F_adv, 0, +1)
    b_opp = subst_run(F_adv, 0, -1)
    vals_opp = [v_p((a_opp[l] * b_opp[0] - a_opp[0] * b_opp[l]) % mod, p, cap) for l in range(1, cap)]
    q_opp = min(vals_opp)
    d_opp = len(vals_opp) - vals_opp[::-1].index(q_opp)
    assert q_opp == g + 1 and d_opp == 1

    print(f"[T2b] 17-adic exact series & adversarial past PASS: realized d={d_obs} (q={q_obs}), "
          f"degenerate opp Delta=0 gives (q={q_opp}, d={d_opp})")


# =====================================================================
# TEST 3: Direction B — Adversarial 17-adic Markov Survival & Backward Records
# =====================================================================

def test_direction_b_markov_records():
    # Test wild time-varying Markov transitions + adversarial separated schedules:
    # 1) Exact matrix recursion vs direct enumeration + exact trigonometric lower bound at n=4 (p=17)
    p = 17
    kappa = math.cos(2 * math.pi * 3 / 16)
    n_small = 10
    beta = F(1, 10)  # extreme asymmetry: transitions in [0.1, 0.9]

    def wild_trans(j, prev, nxt):
        # Wildly oscillating hitting probability: alternates between 0.1 and 0.9 depending on j and prev
        if (j // 2 + prev) % 2 == 0:
            return F(1, 10) if nxt == 1 else F(9, 10)
        else:
            return F(9, 10) if nxt == 1 else F(1, 10)

    # Test several adversarial separated schedules of length 10
    scheds = [
        (0, 0, 1, 0, 1, 0, 1, 0, 1, 0),  # max density
        (0, 0, 1, 0, 0, 0, 1, 0, 0, 1),  # bursty
        (0, 0, 0, 0, 0, 1, 0, 0, 0, 0),  # single isolated exception
    ]
    for exc in scheds:
        alive = [F(3, 10), F(7, 10)]  # non-uniform initial law
        S = [F(1)]
        for j in range(n_small):
            if j == 0:
                S.append(F(1))  # position 0 is never exceptional
                continue
            nxt_alive = [F(0), F(0)]
            for a in (0, 1):
                for b in (0, 1):
                    if b == 1 and exc[j]:
                        continue
                    nxt_alive[b] += alive[a] * wild_trans(j, a, b)
            alive = nxt_alive
            S.append(sum(alive))
            # Check increment bounds
            ratio = S[-1] / S[-2]
            if exc[j]:
                assert beta <= ratio <= 1 - beta
            else:
                assert ratio == 1

        # Brute-force enumerate all 2^10 paths and check survival + exact real part at h=1 (for n=6)
        surv_mass = F(0)
        first_hit = Counter()
        for path in product((0, 1), repeat=n_small):
            prob = F(3, 10) if path[0] == 0 else F(7, 10)
            for j in range(1, n_small):
                prob *= wild_trans(j, path[j - 1], path[j])
            hit_j = next((j for j in range(n_small) if exc[j] and path[j] == 1), n_small)
            first_hit[hit_j] += prob
            if hit_j == n_small:
                surv_mass += prob
        assert surv_mass == S[n_small]
        for j in range(n_small):
            assert first_hit[j] == S[j] - S[j + 1]

    # Exact trigonometric check of no-hit projection Re E[1_surv e_{17^n}(X_0)] >= kappa * S_n at n=6
    n_trig = 6
    mod_trig = p ** n_trig
    exc_trig = (0, 0, 1, 0, 1, 0)
    re_sum = 0.0
    s_mass = 0.0
    for path in product((0, 1), repeat=n_trig):
        if any(exc_trig[j] and path[j] == 1 for j in range(n_trig)):
            continue
        prob = 0.3 if path[0] == 0 else 0.7
        for j in range(1, n_trig):
            prob *= float(wild_trans(j, path[j - 1], path[j]))
        # Compute exact b-code center: b0(y)=17y, b3(y)=3-17y
        y = 0
        for j in reversed(range(n_trig)):
            y = 17 * y if path[j] == 0 else 3 - 17 * y
        assert abs(y) <= 3 * (mod_trig - 1) // 16
        re_sum += prob * math.cos(2 * math.pi * y / mod_trig)
        s_mass += prob
    assert re_sum >= kappa * s_mass - 1e-12

    # 2) Large-N backward-record & eq. (17) stress test up to N = 2500 with adversarial schedules & Markov weights!
    N = 2500
    C_rst, c_rst = 5.0, 0.25
    beta_f = 0.1
    # Choose eta strictly satisfying C*e^c * sum_{h >= -log(1-beta)/eta} e^{-(c-eta)h} <= kappa/2
    eta = 0.001
    h0 = -math.log(1.0 - beta_f) / eta
    tail_bound = C_rst * math.exp(c_rst) * math.exp(-(c_rst - eta) * h0) / (1.0 - math.exp(-(c_rst - eta)))
    assert tail_bound <= kappa / 2.0

    # Adversarial schedules:
    # (a) Erratic bursts on sqrt(n) scale: clusters of 10 separated exceptions near k^2, with wildly varying p_hit
    exc_sched = [0] * N
    # Place clusters near k^2 * 100
    for k in range(1, 6):
        base = k * k * 80
        for t in range(12):
            pos = base + 2 * t
            if 2 <= pos < N:
                exc_sched[pos] = 1
    # Ensure strict separation
    assert all(not (exc_sched[i] and exc_sched[i + 1]) for i in range(N - 1))

    # Compute survival A_l under wildly oscillating Markov law
    alive = [0.3, 0.7]
    S_list = [1.0]
    A_list = [0.0]
    for j in range(N):
        if j == 0:
            S_list.append(1.0)
            A_list.append(0.0)
            continue
        p_hit_0 = 0.1 if (j % 7 < 3) else 0.9
        p_hit_1 = 0.9 if (j % 5 < 2) else 0.1
        t_mat = [[1.0 - p_hit_0, p_hit_0], [1.0 - p_hit_1, p_hit_1]]
        nxt = [0.0, 0.0]
        for a in (0, 1):
            for b in (0, 1):
                if b == 1 and exc_sched[j]:
                    continue
                nxt[b] += alive[a] * t_mat[a][b]
        alive = nxt
        s_val = sum(alive)
        S_list.append(s_val)
        A_list.append(-math.log(s_val))

    # Check ALL minimizing records of A_l - eta * l!
    records = []
    min_val = float("inf")
    for n in range(N + 1):
        val = A_list[n] - eta * n
        if val <= min_val + 1e-15:
            min_val = val
            records.append(n)
            # Check exact R_n / S_n <= kappa / 2 at EVERY record!
            R_n = sum(
                C_rst * (S_list[j] - S_list[j + 1]) * math.exp(-c_rst * (n - j - 1))
                for j in range(n) if exc_sched[j]
            )
            assert R_n / S_list[n] <= kappa / 2.0 + 1e-12
            # Also check n - l_rec <= A_n / eta for every n
    for n in range(1, N + 1):
        l_rec = min(range(n + 1), key=lambda l: A_list[l] - eta * l)
        assert n - l_rec <= A_list[n] / eta + 1e-9

    print(f"[T3] 17-adic Markov survival & backward records PASS: {len(records)} records verified up to N={N}")


# =====================================================================
# TEST 4: Direction C1 — Positive Characteristic F_q((t)) Adversarial Tests
# =====================================================================

# Arithmetic in F_4 = {0, 1, 2 (=w), 3 (=w^2)} with w^2 + w + 1 = 0
F4_ADD = [[i ^ j for j in range(4)] for i in range(4)]
F4_MUL = [
    [0, 0, 0, 0],
    [0, 1, 2, 3],
    [0, 2, 3, 1],
    [0, 3, 1, 2],
]
F4_INV = [0, 1, 3, 2]


def make_bivar_ops(q):
    """Bivariate (t, x) truncated arithmetic over F_q for q in {2, 3, 4}."""
    if q == 4:
        add_s = lambda a, b: F4_ADD[a][b]
        mul_s = lambda a, b: F4_MUL[a][b]
        inv_s = lambda a: F4_INV[a]
        neg_s = lambda a: a
        p = 2
    else:
        add_s = lambda a, b: (a + b) % q
        mul_s = lambda a, b: (a * b) % q
        inv_s = lambda a: pow(a, -1, q)
        neg_s = lambda a: (-a) % q
        p = q

    def add(*polys):
        out = {}
        for poly in polys:
            for k, v in poly.items():
                nv = add_s(out.get(k, 0), v)
                if nv:
                    out[k] = nv
                elif k in out:
                    del out[k]
        return out

    def mul(a, b, cap):
        out = {}
        for (i, j), u in a.items():
            for (r, s), v in b.items():
                if i + r < cap:
                    k = (i + r, j + s)
                    nv = add_s(out.get(k, 0), mul_s(u, v))
                    if nv:
                        out[k] = nv
                    elif k in out:
                        del out[k]
        return out

    def smul(a, s):
        if s == 0:
            return {}
        return {k: mul_s(v, s) for k, v in a.items()}

    def eval_poly_coeffs(poly_t, y, cap):
        # poly_t is list of t-series dicts (each dict maps t_deg -> scalar in F_q)
        acc = {}
        for c_dict in reversed(poly_t):
            acc = add(mul(acc, y, cap), {(ti, 0): v for ti, v in c_dict.items() if ti < cap})
        return acc

    def diff_x(a):
        out = {}
        for (i, j), v in a.items():
            if j % p != 0:
                nv = mul_s(v, j % p) if q != 4 else v  # in F_4, j%2 == 1 => mult by 1
                if nv:
                    out[(i, j - 1)] = nv
        return out

    def scale_t(a, d):
        assert all(i >= d for i, j in a)
        return {(i - d, j): v for (i, j), v in a.items()}

    def inv_series_1var(poly_t, root, cap):
        # Solve G(phi(Z)) = Z with phi(0) = root (mod t), where Z = t*x so phi(t*x) has coeff (i, j) with i >= j!
        # Wait: work directly in bivariate (t, x) with Z = {(1, 1): 1}: solve G(f(t,x)) = t*x!
        # Since G'(root) != 0 mod t, Hensel lift order by order in total t-degree (or Z-degree).
        # Let's lift in t-order k = 0..cap-1!
        # At t^0: f0 = root (constant in x).
        # At t^k: G'(root) * f_k + [t^k] G(f_{<k}) = (x if k==1 else 0).
        g0 = [d.get(0, 0) for d in poly_t]
        gp_root = 0
        rpow = 1
        for deg in range(1, len(g0)):
            if deg % p != 0:
                coef = mul_s(g0[deg], deg % p) if q != 4 else g0[deg]
                gp_root = add_s(gp_root, mul_s(coef, rpow))
            rpow = mul_s(rpow, root)
        assert gp_root != 0, "Root is not simple!"
        inv_gp = inv_s(gp_root)

        f = {(0, 0): root} if root else {}
        for k in range(1, cap):
            val = eval_poly_coeffs(poly_t, f, k + 1)
            # Extract t^k terms
            for j in set(jj for (ii, jj) in val if ii == k) | ({1} if k == 1 else set()):
                cur = val.get((k, j), 0)
                target = 1 if (k == 1 and j == 1) else 0
                diff_val = add_s(target, neg_s(cur))
                if diff_val:
                    f[(k, j)] = mul_s(diff_val, inv_gp)
        # Verify G(f) == t*x mod t^cap
        assert eval_poly_coeffs(poly_t, f, cap) == {(1, 1): 1}
        return f

    def compare_ratios(a, b, cap):
        # Centered order q and last index d of a/b, computed via a*b0 - b*a0
        a0 = {k: v for k, v in a.items() if k[1] == 0}
        b0 = {k: v for k, v in b.items() if k[1] == 0}
        assert a0.get((0, 0), 0) != 0 and b0.get((0, 0), 0) != 0
        c = add(mul(a, b0, cap), smul(mul(b, a0, cap), neg_s(1)))
        if not c:
            return None
        q_ord = min(i for i, j in c)
        d_last = max(j for i, j in c if i == q_ord)
        return q_ord, d_last

    def wild_step(y, digit, cap):
        # a + L(y) where L(y) = -sum_{j>=0} (t*y)^{q^j}
        a = mul({(1, 0): 1}, y, cap)
        terms = [{(0, 0): digit}] if digit else []
        while a:
            terms.append(smul(a, neg_s(1)))
            nxt = {}
            for (i, j), v in a.items():
                if q * i < cap:
                    # In F_q, v^q = v!
                    nxt[(q * i, q * j)] = v
            a = nxt
        z = add(*terms)
        # Verify (z^q - z) == t * y mod t^cap
        zq = {(q * i, q * j): v for (i, j), v in z.items() if q * i < cap}
        assert add(zq, smul(z, neg_s(1))) == mul({(1, 0): 1}, y, cap)
        return z

    def B_quotient(z, g, cap):
        e = 1
        for _ in range(g):
            zq = {(q * i, q * j): v for (i, j), v in z.items() if q * i < cap}
            z = add(zq, smul(mul({((q - 1) * e, 0): 1}, z, cap), neg_s(1)))
            e = q * e + 1
        return z

    return add, mul, smul, eval_poly_coeffs, diff_x, scale_t, inv_series_1var, compare_ratios, wild_step, B_quotient


def test_c1_char2_f4_and_f2():
    # Case A: Char p=2, q=4, d=3, G(x) = x^3 + 1 (G'' === 0 identically!), roots 1, w (=2), w^2 (=3).
    add, mul, smul, ev, dx, sc, inv_s, cmp_r, wild, Bq = make_bivar_ops(4)
    cap = 22
    G_f4 = [{0: 1}, {}, {}, {0: 1}]  # 1 + x^3
    # Verify roots 1, 2, 3 are simple and G'' === 0
    branches_f4 = [inv_s(G_f4, r, cap) for r in (1, 2, 3)]
    # Check derivatives have zero second derivative (only even powers of x in d)
    for b in branches_f4:
        d = sc(dx(b), 1)
        assert not dx(d)
        assert all(j % 2 == 0 for i, j in d)

    # Check T-T (g=0) and T-W-T (g=1) differential separation for G = x^3 + 1 over F_4((t))!
    # Also test with t-perturbation G_pert(x) = 1 + t*x + t*x^2 + (1 + t*2)*x^3 (full degree 3!)
    G_f4_pert = [{0: 1}, {1: 1}, {1: 1}, {0: 1, 1: 2}]
    branches_pert = [inv_s(G_f4_pert, r, cap) for r in (1, 2, 3)]

    def subst_x(f, inner, c_lim):
        # Evaluate f(t, inner(t, x)) where f has (i, j) with i >= j (restricted)
        out = {}
        max_j = max((j for _, j in f), default=0)
        pows = [{(0, 0): 1}]
        for _ in range(max_j):
            pows.append(mul(pows[-1], inner, c_lim))
        for (i, j), v in f.items():
            if i < c_lim:
                term = {(i + ti, tj): F4_MUL[v][tv] for (ti, tj), tv in pows[j].items() if i + ti < c_lim}
                out = add(out, term)
        return out

    # g=0 (T-T) for pure G=x^3+1 and perturbed G_f4_pert
    tt_wits = []
    for br_list in (branches_f4, branches_pert):
        ds = []
        for f_out in br_list:
            for f_in in br_list:
                comp = subst_x(f_out, f_in, cap)
                d = sc(dx(comp), 2)
                ds.append(d)
        wits = [cmp_r(ds[0], a, cap - 2) for a in ds[1:]]
        assert any(wits)
        tt_wits.append(min(w for w in wits if w))
    # Pure G=x^3+1 gave (4, 2) by hand earlier! Verify!
    assert tt_wits[0] == (4, 2)

    # g=1 (T-W-T) for pure G=x^3+1 over F_4((t)) with affine spanning subset {0, 1, 2} of F_4
    cap_g1 = 26
    br_g1 = [inv_s(G_f4, r, cap_g1) for r in (1, 2, 3)]
    ds_g1 = []
    for f_in in br_g1[:2]:
        for dig in (0, 1, 2):  # proper affine spanning subset of F_4
            y = wild(f_in, dig, cap_g1)
            comp = subst_x(br_g1[0], y, cap_g1)
            ds_g1.append(sc(dx(comp), 3))
    wits_g1 = [cmp_r(ds_g1[0], a, cap_g1 - 3) for a in ds_g1[1:]]
    assert any(wits_g1)
    min_g1 = min(w for w in wits_g1 if w)
    # Check descent identity B_1(t*(z + L(x))) = t^5 * x over F_4 (e = 1 + 4 = 5)
    x_var = {(0, 1): 1}
    for dig in (0, 1, 2, 3):
        y = wild(x_var, dig, 22)
        assert Bq(mul({(1, 0): 1}, y, 22), 1, 22) == {(5, 1): 1}

    # Case B: Char p=2, q=2, d=5, G(x) = x(x+1)(x^3+x+1) = x + x^3 + x^4 + x^5 (G'' === 0!)
    # With t-perturbation G(x) = x + t*x^2 + x^3 + x^4 + (1+t)*x^5 (full degree 5!)
    add2, mul2, smul2, ev2, dx2, sc2, inv2, cmp2, wild2, Bq2 = make_bivar_ops(2)
    cap2 = 24
    G_f2 = [{}, {0: 1}, {1: 1}, {0: 1}, {0: 1}, {0: 1, 1: 1}]
    br_f2 = [inv2(G_f2, r, cap2) for r in (0, 1)]

    def subst_x2(f, inner, c_lim):
        out = {}
        max_j = max((j for _, j in f), default=0)
        pows = [{(0, 0): 1}]
        for _ in range(max_j):
            pows.append(mul2(pows[-1], inner, c_lim))
        for (i, j), v in f.items():
            if i < c_lim:
                term = {(i + ti, tj): 1 for (ti, tj), tv in pows[j].items() if i + ti < c_lim}
                out = add2(out, term)
        return out

    f2_wits = []
    for g_gap in (0, 1, 2):
        ds = []
        for f_in in br_f2:
            for digs in product((0, 1), repeat=g_gap):
                y = f_in
                for dig in reversed(digs):
                    y = wild2(y, dig, cap2)
                for f_out in br_f2:
                    comp = subst_x2(f_out, y, cap2)
                    ds.append(sc2(dx2(comp), g_gap + 2))
        wits = [cmp2(ds[0], a, cap2 - g_gap - 2) for a in ds[1:]]
        assert any(wits), f"No witness for F_2 d=5 at gap {g_gap}"
        f2_wits.append(min(w for w in wits if w))

    print(f"[T4a] Char 2 (G''==0) PASS: F_4 d=3 T-T={tt_wits}, T-W-T={min_g1}; F_2 d=5 gaps 0..2={f2_wits}")


def test_c1_pole_order_at_infinity_and_full_degree_necessity():
    # Explicitly verify the lifting recursion Y = sum_{l>=0} t^l y_l in k((1/x))[[t]]!
    # Represent Laurent series in s = 1/x as dict {deg_in_x: coeff_mod_3} truncated to deg_in_x >= -M.
    p = 3
    min_deg = -10

    def ladd(a, b):
        out = dict(a)
        for k, v in b.items():
            nv = (out.get(k, 0) + v) % p
            if nv:
                out[k] = nv
            elif k in out:
                del out[k]
        return out

    def lmul(a, b):
        out = {}
        for i, u in a.items():
            for j, v in b.items():
                if i + j >= min_deg:
                    out[i + j] = (out.get(i + j, 0) + u * v) % p
        return {k: v for k, v in out.items() if v}

    def ldiv(num, den):
        # Divide Laurent series in 1/x (highest x-degree first)
        d_top = max(den)
        inv_top = pow(den[d_top], -1, p)
        rem = dict(num)
        quot = {}
        while rem:
            r_top = max(rem)
            q_deg = r_top - d_top
            if q_deg < min_deg:
                break
            c = rem[r_top] * inv_top % p
            quot[q_deg] = c
            for k, v in den.items():
                if k + q_deg >= min_deg:
                    rem[k + q_deg] = (rem.get(k + q_deg, 0) - c * v) % p
                    if rem[k + q_deg] == 0:
                        del rem[k + q_deg]
        return quot

    def lift_infinity(G_t_coeffs, zeta, max_l):
        # G_t_coeffs[m] is list of poly coeffs of g_m(Z) mod 3
        g0 = G_t_coeffs[0]
        d1 = len(g0) - 1
        # Solve g0(y0) = g0(x) with y0 = zeta*x + O(1)
        x_s = {1: 1}
        # Evaluate g0(x)
        g0_x = {}
        for deg, c in enumerate(g0):
            if c:
                g0_x[deg] = c % p
        y0 = {1: zeta}
        # Hensel lift y0 down to min_deg
        g0_p = [(deg * c) % p for deg, c in enumerate(g0)][1:]

        def eval_poly(poly, s_ser):
            acc = {}
            for c in reversed(poly):
                acc = ladd(lmul(acc, s_ser), {0: c % p} if c % p else {})
            return acc

        for step_deg in range(0, min_deg - 1, -1):
            err = ladd(g0_x, {k: (-v) % p for k, v in eval_poly(g0, y0).items()})
            gp_y0 = eval_poly(g0_p, y0)
            gp_top = max(gp_y0)
            target_deg = step_deg + gp_top
            if target_deg in err:
                c = err[target_deg] * pow(gp_y0[gp_top], -1, p) % p
                y0 = ladd(y0, {step_deg: c})
        # Check g0(y0) == g0(x) at top degrees
        chk = ladd(g0_x, {k: (-v) % p for k, v in eval_poly(g0, y0).items()})
        assert not chk or max(chk) < min_deg + d1

        # Now lift Y = sum_{l=0}^{max_l} t^l y_l solving G(Y) = G(x)
        Y = [y0]
        gp_y0 = eval_poly(g0_p, y0)
        for l in range(1, max_l + 1):
            # Compute [t^l] (G(x) - G(Y_{<l}))
            rhs = {}
            if l < len(G_t_coeffs):
                for deg, c in enumerate(G_t_coeffs[l]):
                    if c % p:
                        rhs[deg] = c % p
            # Expand sum_{m=0}^l t^m g_m(sum_{r=0}^{l-1} t^r y_r) at t^l
            # Use bivariate t-truncated multiplication of Laurent series!
            lhs_l = {}
            for m in range(min(l + 1, len(G_t_coeffs))):
                poly = G_t_coeffs[m]
                need = l - m
                # Compute powers of Y_{<l} truncated to t^{need}
                Y_trunc = Y + [{}] * max(0, need + 1 - len(Y))
                Y_trunc = Y_trunc[:need + 1]
                # Horner evaluation in t-series of Laurent series
                acc_t = [{} for _ in range(need + 1)]
                for c in reversed(poly):
                    # acc_t = acc_t * Y_trunc + c
                    nxt_t = [{} for _ in range(need + 1)]
                    for a_i in range(need + 1):
                        if acc_t[a_i]:
                            for b_i in range(need + 1 - a_i):
                                if Y_trunc[b_i]:
                                    nxt_t[a_i + b_i] = ladd(nxt_t[a_i + b_i], lmul(acc_t[a_i], Y_trunc[b_i]))
                    if c % p:
                        nxt_t[0] = ladd(nxt_t[0], {0: c % p})
                    acc_t = nxt_t
                lhs_l = ladd(lhs_l, acc_t[need])
            num = ladd(rhs, {k: (-v) % p for k, v in lhs_l.items()})
            y_l = ldiv(num, gp_y0)
            Y.append(y_l)
        return [max(y) if y else -999 for y in Y]

    # 1) Full-degree tame polynomial over F_3[[t]] with G'' === 0:
    #    G(x) = (x^4 - 2 x^3 + x) + t (x^4 + x^2 + 1) + t^2 (2 x^4 + x^3 + 2)
    #    d1 = 4, roots of zeta^4 = 1 over F_3 include zeta = -1 = 2 != 1!
    G_full = [
        [0, 1, 0, 1, 1],   # x + x^3 + x^4 (note -2 == 1 mod 3)
        [1, 0, 1, 0, 1],   # 1 + x^2 + x^4
        [2, 0, 0, 1, 2],   # 2 + x^3 + 2 x^4
    ]
    poles_full = lift_infinity(G_full, zeta=2, max_l=4)
    assert all(po <= 1 for po in poles_full), f"Unexpected pole > 1: {poles_full}"

    # 2) Non-full-degree polynomial G(x) = (x^2 - x) + t x^3 (deg G = 3 > deg Gbar = 2!):
    #    Show pole order of y_1 JUMPS TO 2, proving why the full-degree hypothesis is essential!
    G_drop = [
        [0, 2, 1],         # x^2 - x
        [0, 0, 0, 1],      # t * x^3
    ]
    poles_drop = lift_infinity(G_drop, zeta=2, max_l=2)
    assert poles_drop[0] == 1 and poles_drop[1] == 2, f"Expected pole jump to 2, got {poles_drop}"

    print(f"[T4b] Pole orders at infinity PASS: full-degree={poles_full} (all <=1), "
          f"degree-drop counterexample={poles_drop} (y_1 pole=2!)")


def test_c1_multi_tie_and_all_w_and_span_counterexample():
    # 1) Multi-tie adversarial template in char 2 (q=2) with TWO distinct bad valuations!
    #    Let F(Z) = 1 + Z^8 + t^6 Z^6 + t^16 Z^4 over F_2[[t]][[Z]].
    #    Wait: in char 2, (Z+Y)^8 = Z^8 + Y^8 (no Z^2!), (Z+Y)^6 = (Z^2+Y^2)(Z^4+Y^4) = Z^6 + Z^4 Y^2 + Z^2 Y^4 + Y^6!
    #    Let's instead use F(Z) = 1 + Z^6 + t^a Z^4 + t^b Z^3:
    #    (Z+Y)^6 -> Z^2 Y^4; (Z+Y)^4 = Z^4 + Y^4 -> 0; (Z+Y)^3 = Z^3 + Z^2 Y + Z Y^2 + Y^3 -> Z^2 Y!
    #    Want THREE nonzero terms in [Z^2] E_F(Z, Y) to create TWO distinct bad ties!
    #    (Z+Y)^6 has Z^2 Y^4 (coeff 1); (Z+Y)^5 = (Z^4+Y^4)(Z+Y) has 0 Z^2;
    #    (Z+Y)^7 = (Z^4+Y^4)(Z^3+Z^2Y+ZY^2+Y^3) has Z^2 Y^5;
    #    (Z+Y)^3 has Z^2 Y;
    #    (Z+Y)^6 has Z^2 Y^4;
    #    What has Z^2 Y^2? F(Z)F(Y) has Z^2 Y^2 if Z^2 is in F!
    #    Put F(Z) = 1 + Z^6 + t^6 Z^2 + t^10 Z^3!
    #    Then in E_F(Z, Y) = F(Z+Y) + F(Z)F(Y):
    #    - From (Z+Y)^6: Z^2 Y^4 (v=0, slope 4)
    #    - From F(Z)F(Y): t^12 Z^2 Y^2 (v=12, slope 2) + t^16 Z^2 Y^3
    #    - From t^10 (Z+Y)^3: t^10 Z^2 Y (v=10, slope 1)
    #    Check ties among (0 + 4d), (12 + 2d), (10 + 1d) for d >= 1:
    #    Wait: 10+d vs 12+2d ties at d=-2 (not positive). To get TWO positive ties:
    #    Need v_1 > v_2 > v_4 with (v_1 - v_2)/(2-1) > (v_2 - 0)/(4-2)!
    #    Try v_2 = 12 => tie(2,4) at d = 6 (val = 24).
    #    Try v_1 = 20 => tie(1,2) at d = 8 (val = 28)!
    #    Wait: for F(Z)F(Y) to give t^12 Z^2 Y^2 we put t^6 Z^2 in F!
    #    Then [Z^2] E_F = Y^4 + t^12 Y^2 + t^20 Y + t^26 Y^3 (t^26 Y^3 is strictly higher at d>=1 since 26+3d > 20+d!).
    #    At d = 6: 4*6 = 24 == 12 + 2*6 = 24 < 20 + 6 = 26 -> TIE 1 (cancels completely for Delta = t^6)!
    #    At d = 8: 12 + 2*8 = 28 == 20 + 8 = 28 < 4*8 = 32 -> TIE 2 (cancels completely for Delta = t^8)!
    add2, mul2, smul2, ev2, dx2, sc2, inv2, cmp2, wild2, Bq2 = make_bivar_ops(2)
    g, D = 12, 4
    cap = 4 * D * (g + 1) + 4
    x = {(0, 1): 1}
    one = {(0, 0): 1}
    J = add2(x, {(1, 2): 1})  # admissible over F_2[[t]]

    def tmpl(z, perturb=False):
        z2 = mul2(z, z, cap)
        z3 = mul2(z2, z, cap)
        z6 = mul2(z3, z3, cap)
        extra = mul2({(D * g + 1, 0): 1}, z, cap) if perturb else {}
        return add2(one, z6, mul2({(6, 0): 1}, z2, cap), mul2({(20, 0): 1}, z3, cap), extra)

    ties = []
    good_checks = 0
    for d in range(1, g + 1):
        delta = {(d, 0): 1}
        E_d = add2(tmpl(add2(x, delta)), mul2(tmpl(x), tmpl(delta), cap))
        z2_orders = sorted(i for i, j in E_d if j == 2)
        if d in (6, 8):
            # Tie cancellation: the minimum valuation term cancels completely!
            assert not z2_orders or z2_orders[0] > min(4 * d, 12 + 2 * d, 20 + d)
            ties.append(d)
        else:
            assert z2_orders[0] == min(4 * d, 12 + 2 * d, 20 + d) <= 4 * d
            if d >= g // 2 + 1:
                for b_bit in (0, 1):
                    # B0 has valuation g//2 + 1 = 7 > g/2 = 6
                    B0 = {(g // 2 + 1, 0): b_bit} if b_bit else {}
                    Z_arg = add2(B0, mul2({(g + 1, 0): 1}, J, cap))
                    a = tmpl(Z_arg, False)
                    c = tmpl(add2(Z_arg, delta), True)
                    q_obs, d_obs = cmp2(a, c, cap)
                    assert q_obs <= D * g + 3 * D * (g + 1) and d_obs <= 4 * D
                    good_checks += 1
    assert ties == [6, 8]

    # 2) All-W obstruction over F_4((t)): proper spanning subset {0, 1, 2} & biased full list
    #    Check depth n=4 exact triangular basis and exact modulus!
    add4, mul4, smul4, ev4, dx4, sc4, inv4, cmp4, wild4, Bq4 = make_bivar_ops(4)
    n_w = 4
    # Compute L^i(1) mod t^4
    basis_vecs = []
    for i in range(n_w):
        y = {(0, 0): 1}
        for _ in range(i):
            y = wild4(y, 0, n_w)
        vec = [y.get((k, 0), 0) for k in range(n_w)]
        assert vec[:i] == [0] * i and vec[i] == 1  # upper triangular with diagonal 1 in char 2!
        basis_vecs.append(vec)
    # Extract dual functional c_{n-1}: solve sum_i a_i basis_vecs[i] = x -> find a_{n-1} as F_4-linear func of x
    # Invert upper-triangular matrix over F_4: last row of inverse gives c_{n-1}!
    # Actually directly build map vec -> a_{n-1} by enumerating all 4^4 = 256 words
    # Use additive character psi(u) = (-1)^{Tr_{F_4/F_2}(u)} where Tr(0)=0, Tr(1)=0, Tr(2)=1, Tr(3)=1
    tr_f4 = (0, 0, 1, 1)
    # On proper spanning subset {0, 1, 2} with UNIFORM law (1/3 each):
    # E[psi(a)] = (1 + 1 - 1)/3 = +1/3 != 0!
    # Check exact primitive character sum over all 3^4 = 81 words!
    # First find linear functional f_last in F_4^4 such that sum_k f_last[k] * basis_vecs[i][k] == delta_{i, 3}
    f_last = [0] * n_w
    for j in range(n_w - 1, -1, -1):
        target = 1 if j == n_w - 1 else 0
        s = 0
        for k in range(j + 1, n_w):
            s = F4_ADD[s][F4_MUL[f_last[k]][basis_vecs[j][k]]]
        f_last[j] = F4_ADD[target][s]  # since basis_vecs[j][j] == 1
    assert f_last[-1] == 1  # nontrivial on t^{n-1} O => PRIMITIVE!

    # Evaluate character on uniform law over {0, 1, 2}^4
    char_sum = F(0)
    for digs in product((0, 1, 2), repeat=n_w):
        y = {}
        for a in reversed(digs):
            y = wild4(y, a, n_w)
        # Compute inner product f_last . y
        dot = 0
        for k in range(n_w):
            dot = F4_ADD[dot][F4_MUL[f_last[k]][y.get((k, 0), 0)]]
        assert dot == digs[-1]
        char_sum += F(1 if tr_f4[dot] == 0 else -1, 3 ** n_w)
    assert char_sum == F(1, 3)

    # 3) Necessity of affine F_p-span over F_4((t)):
    #    Use T polynomial G(x) = x^5 + x^4 + x^3 + x (defined over F_2 subset F_4, tame d=5, 2 \nmid 5),
    #    selecting ONLY roots {0, 1} (deficient span in F_4!).
    #    Since G and {0,1} are in F_2, EVERY coded point lies in F_2[[t]], so Tr_{F_4/F_2}(coeff_{n-1}) === 0!
    #    Thus primitive character (-1)^{Tr(coeff_{n-1})} has modulus 1 at EVERY shell n!
    G_f2_in_f4 = [{}, {0: 1}, {}, {0: 1}, {0: 1}, {0: 1}]
    br_def = [inv4(G_f2_in_f4, r, 10) for r in (0, 1)]
    for br in br_def:
        assert all(v in (0, 1) for v in br.values())  # strictly inside F_2[[t]]!
        assert all(tr_f4[v] == 0 for v in br.values())  # annihilated by primitive character!

    print(f"[T4c] Multi-tie ({ties}, {good_checks} good checks), All-W F_4 ({char_sum}), "
          f"& deficient-span counterexample PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    test_direction_a_disintegration()
    test_direction_a_divided_diff_and_replacement()
    test_direction_a_unequal_width_stopping_replacement()
    test_direction_b_carries_and_moments()
    test_direction_b_17adic_adversarial_past()
    test_direction_b_markov_records()
    test_c1_char2_f4_and_f2()
    test_c1_pole_order_at_infinity_and_full_degree_necessity()
    test_c1_multi_tie_and_all_w_and_span_counterexample()
    print("ALL RED-TEAM ADVERSARIAL CHECKS PASSED.")
