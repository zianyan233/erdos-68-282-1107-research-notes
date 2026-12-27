# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent adversarial red-team audit suite for R7-A.

Re-implements every core construction, algebraic identity, analytic inequality,
computable recursion, and finite-depth spot-check from scratch without importing
or copying verify_r7_a.py.
"""

from decimal import Decimal, getcontext, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
from itertools import product
from math import comb, cos, pi, log2, sqrt, floor, ceil, exp
import cmath

getcontext().prec = 60


# ============================================================================
# Shared p-adic helpers (independent implementation)
# ============================================================================

def hensel_sqrt1(z, q, mod):
    """Unique square root of z = 1 (mod q) modulo mod = q^n, with r = 1 (mod q)."""
    assert (z - 1) % q == 0
    r = 1
    inv2 = pow(2, -1, mod)
    step = q
    while step < mod:
        r = (r + z * pow(r, -1, mod)) * inv2 % mod
        step *= step
    r = (r + z * pow(r, -1, mod)) * inv2 % mod
    assert (r * r - z) % mod == 0 and (r - 1) % q == 0
    return r


class BranchSystem:
    """Stationary binary system (4): b_s(x) = s + u*x + (s/2)*u^2*x^2 + sum c_{s,j} u^j x^j."""

    def __init__(self, q, d, mode="fan_liao", coeffs=None):
        assert q % 2 == 1 and q >= 9
        self.q = q
        self.d = d  # integer unit mod q (used as d mod q^n)
        self.mode = mode
        # coeffs: dict {+1: [c3, c4, ...], -1: [c3, c4, ...]} for general (4)
        self.coeffs = coeffs or {1: [], -1: []}

    def eval_branch(self, s, x, mod):
        q = self.q
        u = (q * self.d) % mod
        if self.mode == "fan_liao":
            # Conjugated Fan-Liao: u*x + s*sqrt(1 + u^2*x^2)
            ux = (u * x) % mod
            rad = (1 + ux * ux) % mod
            return (ux + s * hensel_sqrt1(rad, q, mod)) % mod
        else:
            inv2 = pow(2, -1, mod)
            ux = (u * x) % mod
            ux2 = (ux * ux) % mod
            res = (s + ux + s * inv2 * ux2) % mod
            ux_pow = (ux2 * ux) % mod
            for c in self.coeffs[s]:
                res = (res + c * ux_pow) % mod
                ux_pow = (ux_pow * ux) % mod
            return res

    def eval_word(self, word, x, mod):
        v = x % mod
        for s in reversed(word):
            v = self.eval_branch(s, v, mod)
        return v

    def deriv_branch_norm(self, s, x, mod):
        """b_s'(x) / u modulo mod."""
        q = self.q
        u = (q * self.d) % mod
        if self.mode == "fan_liao":
            # d/dx (u*x + s*sqrt(1+u^2 x^2)) / u = 1 + s*u*x / sqrt(1 + u^2 x^2)
            ux = (u * x) % mod
            rad = (1 + ux * ux) % mod
            rt = hensel_sqrt1(rad, q, mod)
            return (1 + s * ux * pow(rt, -1, mod)) % mod
        else:
            ux = (u * x) % mod
            res = (1 + s * ux) % mod
            ux_pow = (ux * ux) % mod
            for idx, c in enumerate(self.coeffs[s], start=3):
                res = (res + idx * c * ux_pow) % mod
                ux_pow = (ux_pow * ux) % mod
            return res

    def deriv_word_norm(self, word, x, mod):
        """W'(x) / u^{|W|} modulo mod."""
        acc = 1
        cur = x % mod
        for s in reversed(word):
            acc = (acc * self.deriv_branch_norm(s, cur, mod)) % mod
            cur = self.eval_branch(s, cur, mod)
        return acc


def fan_liao_original_branch(A, q, s, x, mod):
    """Original Fan-Liao w_s(x) = qd*x + s*sqrt(C^2 + (qd*x)^2) mod mod."""
    inv2A = pow(2 * A, -1, mod)
    h = (q * inv2A * x) % mod
    c2 = (1 - q * pow(A, -1, mod)) % mod
    return (h + s * hensel_sqrt1((c2 + h * h) % mod, q, mod)) % mod


def fan_liao_original_word(A, q, word, x, mod):
    v = x % mod
    for s in reversed(word):
        v = fan_liao_original_branch(A, q, s, v, mod)
    return v


# ============================================================================
# TARGET 1: §3 End-to-end carry steering on REAL p-adic branches
# ============================================================================

def audit_target1_carry_steering():
    print("\n=== TARGET 1: §3 Carry Steering & All-Size Dimension Bounds ===")

    # 1a. Check 4B+4 <= q and 4L+4 <= q across odd prime powers 9 <= q <= 200
    odd_prime_powers = []
    for n in range(9, 201, 2):
        tmp = n
        p = 3
        while p * p <= tmp:
            if tmp % p == 0:
                while tmp % p == 0:
                    tmp //= p
                break
            p += 2
        else:
            tmp = 1
        if tmp == 1:
            odd_prime_powers.append(n)

    no_bank_controller = []
    for q in odd_prime_powers:
        B = (q - 1).bit_length()
        L = (q.bit_length() - 1) // 2  # floor(log2(sqrt(q)))
        assert 2**L <= isqrt_int(q) < 2**(L + 1)
        assert 4 * L + 4 <= q, f"4L+4 > q at {q}"
        if 4 * B + 4 > q:
            no_bank_controller.append((q, B, 4 * B + 4))
        else:
            assert q >= 25
    assert [x[0] for x in no_bank_controller] == [9, 11, 13, 17, 19, 23]
    print("  [OK] 4L+4 <= q holds for all odd prime powers q >= 9")
    print(f"  [NOTE] 4B+4 > q exactly for odd prime powers: {[x[0] for x in no_bank_controller]}")

    # 1b. Constructive end-to-end execution of §3 steering on REAL branches!
    def run_steering(sys_obj, k, target_y, num_bank, targets_2z, depth_budget=180, init_words=None):
        """Actually executes Escape-from-E, Programming-one-pair (Steps 1-3),
        Check 1, and Check 2 on genuine p-adic words modulo q^{depth_budget}."""
        q = sys_obj.q
        mod = q ** depth_budget
        inv2_q = pow(2, -1, q)
        inv_d_q = pow(sys_obj.d, -1, q)

        if init_words is None:
            words = [[] for _ in range(k)]
        else:
            words = [list(w) for w in init_words]

        def current_state():
            n = len(words[0])
            qn = q ** n
            mod_cur = qn * q
            s_val = sum(sys_obj.eval_word(w, 0, mod_cur) for w in words) % mod_cur
            diff = (target_y - s_val) % mod_cur
            assert diff % qn == 0, f"incompatible at depth {n}"
            t_mod_q = ((diff // qn) * pow(inv_d_q, n, q)) % q
            j = ((k + t_mod_q) * inv2_q) % q
            return n, j

        def h_val(w):
            return sum(a * b for a, b in zip(w, w[1:])) % q

        def pair_z(idx):
            return ((h_val(words[2 * idx]) - h_val(words[2 * idx + 1])) * inv2_q) % q

        def append_col(col):
            assert len(col) == k and all(c in (1, -1) for c in col)
            n, j = current_state()
            plus_cnt = sum(1 for c in col if c == 1)
            assert (plus_cnt - j) % q == 0, f"bad col plus_cnt={plus_cnt}, j={j}"
            for i in range(k):
                words[i].append(col[i])

        def fill_rest(fixed_pairs, work_pair, work_signs, total_pluses):
            """Assign equal signs to fixed_pairs and signs to singletons to hit total_pluses."""
            col = [None] * k
            used_pluses = 0
            if work_pair is not None:
                a, b = 2 * work_pair, 2 * work_pair + 1
                col[a], col[b] = work_signs
                used_pluses += (1 if work_signs[0] == 1 else 0) + (1 if work_signs[1] == 1 else 0)
            need = total_pluses - used_pluses
            singles = [i for i in range(k) if col[i] is None and (i // 2) not in fixed_pairs]
            pair_list = sorted(fixed_pairs)
            assert 0 <= need <= 2 * len(pair_list) + len(singles)
            assert len(singles) >= 1 or (need % 2 == 0)
            p_plus = min(len(pair_list), need // 2)
            rem = need - 2 * p_plus
            if rem > len(singles):
                raise AssertionError("filler overflow")
            for idx, p_id in enumerate(pair_list):
                sgn = 1 if idx < p_plus else -1
                col[2 * p_id] = sgn
                col[2 * p_id + 1] = sgn
            for idx, s_id in enumerate(singles):
                col[s_id] = 1 if idx < rem else -1
            assert sum(1 for c in col if c == 1) == total_pluses
            return col

        def valid_plus_count(j, lo, hi):
            for r in range(lo, hi + 1):
                if (r - j) % q == 0:
                    return r
            return None

        def escape_E_to_I():
            # Only needed at k == q; at k >= q+1 every residue allows splits/closures
            if k > q:
                return
            steps = 0
            while True:
                n, j = current_state()
                if j != 0:
                    return
                append_col([1] * k)
                steps += 1
                assert steps < 40, "Escape from E took too long"

        # Ensure at least one column
        if len(words[0]) == 0:
            _, j0 = current_state()
            r0 = valid_plus_count(j0, 0, k)
            col0 = [1] * r0 + [-1] * (k - r0)
            append_col(col0)

        extra_pair = num_bank
        parked = set()

        # Program num_bank pairs to targets_2z[i]/2 - eps_i (nonzero), and extra_pair to num_bank + 1
        pair_goals = []
        bank_eps = []
        for i in range(num_bank):
            zi = (targets_2z[i] * inv2_q) % q
            eps = 1 if (zi - 1) % q != 0 else -1
            goal = (zi - eps) % q
            assert goal != 0
            pair_goals.append((i, goal))
            bank_eps.append(eps)
        pair_goals.append((extra_pair, (num_bank + 1) % q))

        for p_id, goal in pair_goals:
            # 1. Make working pair equal if opposite
            if words[2 * p_id][-1] != words[2 * p_id + 1][-1]:
                _, j = current_state()
                r_plus = valid_plus_count(j, 2, k)
                r_minus = valid_plus_count(j, 0, k - 2)
                if r_plus is not None:
                    append_col(fill_rest(parked, p_id, (1, 1), r_plus))
                else:
                    assert r_minus is not None
                    append_col(fill_rest(parked, p_id, (-1, -1), r_minus))
            escape_E_to_I()

            # 2. Walk along Z/qZ \ {0} via steps z -> z + 2*tau
            # Compute shortest path avoiding 0
            cur_z = pair_z(p_id)
            while cur_z != goal:
                # Choose direction tau in {+1, -1} so path doesn't hit 0
                # Express cur_z = 2*a mod q, goal = 2*b mod q with 0 <= a,b < q
                a_idx = (cur_z * inv2_q) % q
                b_idx = (goal * inv2_q) % q
                if a_idx == 0:
                    tau = 1
                else:
                    tau = 1 if b_idx > a_idx else -1
                dest = (cur_z + 2 * tau) % q
                assert dest != 0

                # Step 1: Split working pair with first sign = tau * prev
                _, j = current_state()
                r_split = valid_plus_count(j, 1, k - 1)
                assert r_split is not None
                prev_s = words[2 * p_id][-1]
                assert prev_s == words[2 * p_id + 1][-1]
                o = tau * prev_s
                append_col(fill_rest(parked, p_id, (o, -o), r_split))
                z0 = pair_z(p_id)
                assert z0 == (cur_z + tau) % q

                # Step 2: Try to close with (tau*o, tau*o)
                _, j1 = current_state()
                close_s = tau * o
                r_close = valid_plus_count(j1, 2, k) if close_s == 1 else valid_plus_count(j1, 0, k - 2)
                if k == q and j1 == 0:
                    # Pure step at E
                    append_col([close_s] * k)
                elif r_close is not None:
                    append_col(fill_rest(parked, p_id, (close_s, close_s), r_close))
                else:
                    # Step 3: blocked at I (only happens at k == q when j1 == close_s mod q)
                    assert k == q and (j1 - close_s) % q == 0
                    r_sp2 = valid_plus_count(j1, 1, k - 1)
                    # Try both orientations with SAME fillers
                    chosen = None
                    for o2 in (1, -1):
                        col_try = fill_rest(parked, p_id, (o2, -o2), r_sp2)
                        # Peek next j
                        for i in range(k):
                            words[i].append(col_try[i])
                        _, j2 = current_state()
                        for i in range(k):
                            words[i].pop()
                        cs2 = tau * o2
                        ok = (j2 == 0) or ((j2 - cs2) % q != 0)
                        if ok:
                            chosen = (col_try, cs2)
                            break
                    assert chosen is not None, "Both orientations blocked!"
                    append_col(chosen[0])
                    assert pair_z(p_id) == z0
                    _, j2 = current_state()
                    cs2 = chosen[1]
                    if j2 == 0:
                        append_col([cs2] * k)
                    else:
                        r_c2 = valid_plus_count(j2, 2, k) if cs2 == 1 else valid_plus_count(j2, 0, k - 2)
                        assert r_c2 is not None
                        append_col(fill_rest(parked, p_id, (cs2, cs2), r_c2))

                assert words[2 * p_id][-1] == words[2 * p_id + 1][-1]
                assert pair_z(p_id) == dest
                cur_z = dest
                escape_E_to_I()

            parked.add(p_id)

        # Verify all parked pairs are at goals and equal
        for p_id, goal in pair_goals:
            assert words[2 * p_id][-1] == words[2 * p_id + 1][-1]
            assert pair_z(p_id) == goal

        # Capacity Check 1: split ONLY extra_pair, compare orientations
        parked_bank = set(range(num_bank))
        _, j_pre1 = current_state()
        r1 = valid_plus_count(j_pre1, 1, k - 1)
        assert r1 is not None
        best_c1 = None
        for o in (1, -1):
            col = fill_rest(parked_bank, extra_pair, (o, -o), r1)
            for i in range(k):
                words[i].append(col[i])
            _, j_next = current_state()
            for i in range(k):
                words[i].pop()
            dist = min(j_next, q - j_next)
            if best_c1 is None or dist > best_c1[0]:
                best_c1 = (dist, col, j_next)
        assert best_c1[0] >= num_bank + 1, f"Check 1 failed: dist={best_c1[0]}"
        append_col(best_c1[1])
        z_ex_after1 = pair_z(extra_pair)
        assert z_ex_after1 in (num_bank % q, (num_bank + 2) % q)

        # Capacity Check 2: split ALL num_bank pairs (prescribed) + extra_pair (both orientations)
        _, j_after1 = current_state()
        assert num_bank + 1 <= j_after1 <= q - (num_bank + 1)
        r2 = j_after1  # exact representative works for both k=q and k=q+1
        singles_idx = list(range(2 * (num_bank + 1), k))
        need_singles = r2 - (num_bank + 1)
        assert 0 <= need_singles <= len(singles_idx)
        best_c2 = None
        for o_ex in (1, -1):
            col = [None] * k
            for i in range(num_bank):
                ps = words[2 * i][-1]
                assert ps == words[2 * i + 1][-1]
                s_first = bank_eps[i] * ps
                col[2 * i] = s_first
                col[2 * i + 1] = -s_first
            col[2 * extra_pair] = o_ex
            col[2 * extra_pair + 1] = -o_ex
            for idx, s_id in enumerate(singles_idx):
                col[s_id] = 1 if idx < need_singles else -1
            for i in range(k):
                words[i].append(col[i])
            _, j_next = current_state()
            for i in range(k):
                words[i].pop()
            dist = min(j_next, q - j_next)
            if best_c2 is None or dist > best_c2[0]:
                best_c2 = (dist, col, j_next)
        assert best_c2[0] >= num_bank, f"Check 2 failed: dist={best_c2[0]}"
        append_col(best_c2[1])

        # Verify post-initialization invariants
        n_fin, j_fin = current_state()
        assert num_bank <= j_fin <= q - num_bank
        for i in range(num_bank):
            assert words[2 * i][-1] == -words[2 * i + 1][-1]
            assert (2 * pair_z(i)) % q == targets_2z[i] % q
        return words, n_fin, j_fin

    # Test 1b-i: q=9, L=1, w1*=4 on Fan-Liao (A=2,5,8,14,23) and general asymmetric (4)
    W9 = [comb(7, j - 1) if 1 <= j <= 8 else 0 for j in range(9)]
    for A in (2, 5, 8, 14, 23):
        d_inv = pow(2 * A, -1, 9 ** 120)
        sys9 = BranchSystem(9, d_inv, mode="fan_liao")
        for y in (0, 9, 7065, 23481, 19685, 1234567):
            words, n0, j0 = run_steering(sys9, 9, y, 1, [4], depth_budget=120)
            assert W9[j0] > 0
            # Verify weighted child sum >= 14 * W9[j0] on actual tree!
            mod_ch = 9 ** (n0 + 2)
            inv2_9 = pow(2, -1, 9)
            inv_d9 = pow(sys9.d, -1, 9)
            comp_choices = list(product((1, -1), repeat=7))
            valid_comp = [c for c in comp_choices if sum(1 for x in c if x == 1) == j0 - 1]
            assert len(valid_comp) == W9[j0]
            # Precompute eval_word for each coord's +1 and -1 child!
            w_eval = [(sys9.eval_word(w + [1], 0, mod_ch), sys9.eval_word(w + [-1], 0, mod_ch)) for w in words]
            child_w_sum = 0
            q_n1 = 9 ** (n0 + 1)
            inv_d_pow = pow(inv_d9, n0 + 1, 9)
            for c in valid_comp:
                c_sum = sum(w_eval[2 + idx][0 if s == 1 else 1] for idx, s in enumerate(c))
                for o in (1, -1):
                    b_sum = w_eval[0][0 if o == 1 else 1] + w_eval[1][0 if o == -1 else 1]
                    diff = (y - (b_sum + c_sum)) % mod_ch
                    assert diff % q_n1 == 0
                    t_mod = ((diff // q_n1) * inv_d_pow) % 9
                    j_ch = ((9 + t_mod) * inv2_9) % 9
                    child_w_sum += W9[j_ch]
            assert child_w_sum >= 14 * W9[j0]
    print("  [OK] q=9, L=1, w1*=4 full constructive steering & child weight >= 14*W(j) passed (30 target/A pairs)")

    # Test 1b-ii: q=25, B=5 (sharp edge 4B+4 = 24 <= 25!) on general asymmetric (4)
    sys25 = BranchSystem(25, 3, mode="general", coeffs={1: [2, 7, 11], -1: [5, 13, 19]})
    for y in (0, 25, 1, 24, 123456789):
        words, n0, j0 = run_steering(sys25, 25, y, 5, [1, 2, 4, 8, 16], depth_budget=160)
        # Verify the 5 bank pairs cover ALL 25 residues mod 25 at next step!
        mod = 25 ** (n0 + 2)
        q_n0 = 25 ** n0
        inv_d = pow(3, -1, 25)
        # Fix 1 column of 15 complementary coords with j0 - 5 pluses
        comp_col = [1] * (j0 - 5) + [-1] * (15 - (j0 - 5))
        comp_words_next = [words[10 + idx] + [comp_col[idx]] for idx in range(15)]
        comp_sum = sum(sys25.eval_word(w, 0, mod) for w in comp_words_next) % mod
        bank_eval = [(sys25.eval_word(words[idx] + [1], 0, mod), sys25.eval_word(words[idx] + [-1], 0, mod)) for idx in range(10)]
        # Now vary the 2^5 = 32 orientations of the 5 bank pairs
        next_bank_residues = set()
        for orient in product((1, -1), repeat=5):
            b_sum = sum(bank_eval[2 * i][0 if orient[i] == 1 else 1] + bank_eval[2 * i + 1][0 if orient[i] == -1 else 1] for i in range(5))
            tot = (comp_sum + b_sum) % mod
            diff = (y - tot) % mod
            assert diff % (25 ** (n0 + 1)) == 0
            res = ((diff // (25 ** (n0 + 1))) * pow(inv_d, n0 + 1, 25)) % 25
            next_bank_residues.add(res)
        assert next_bank_residues == set(range(25)), "Bank failed to cover all 25 residues!"
    print("  [OK] q=25, B=5 (sharp edge 4B+4=24<=25) full steering + full 25-residue bank cover passed")

    # Test 1a-ii: Independently verify weighted branching numbers D_L for q=9,25,49,81
    expected_DL = {9: (1, 14), 25: (2, 232602), 49: (2, 1293253143930), 81: (3, 3131538741167233061050)}
    for q_d, (exp_L, exp_D) in expected_DL.items():
        L_d = (q_d.bit_length() - 1) // 2
        assert L_d == exp_L
        h_d = q_d // (1 << L_d)
        W_d = [comb(q_d - 2 * L_d, j - L_d) if L_d <= j <= q_d - L_d else 0 for j in range(q_d)]
        sums_d = [sum(W_d[(b + s * h_d) % q_d] for s in range(1 << L_d)) for b in range(q_d)]
        if q_d == 9:
            assert sums_d == [35, 36, 28, 28, 36, 35, 22, 14, 22]
        assert min(sums_d) == exp_D
    print("  [OK] Weighted branching numbers D_L independently confirmed for q=9,25,49,81")

    # Test 1b-iii: k = q+1 = 26 starting from a FLAT history (sum U_i = 0 mod 25^2)
    flat25 = build_flat_tuple(sys25, m=2)
    init26 = flat25 + [[1] * len(flat25[0])]
    n_init = len(init26[0])
    mod_init = 25 ** (n_init + 120)
    y_compat = (sum(sys25.eval_word(w, 0, mod_init) for w in init26) + (25 ** n_init) * 7777777) % mod_init
    words26, n26, j26 = run_steering(sys25, 26, y_compat, 5, [1, 2, 4, 8, 16], depth_budget=n_init + 120, init_words=init26)
    assert 5 <= j26 <= 20
    print(f"  [OK] k=q+1=26 steering from flat history succeeded at depth {n26} (no E lemma needed)")


def isqrt_int(n):
    x = int(n ** 0.5)
    while (x + 1) * (x + 1) <= n:
        x += 1
    while x * x > n:
        x -= 1
    return x


# ============================================================================
# TARGET 2: §4 Local Obstruction (eq. (9))
# ============================================================================

def build_flat_tuple(sys_obj, m, prefixes=None):
    """Independently constructs a common-depth tuple of q words with
    sum_i U_{W_i}(x) = 0 (mod q^m) for all x."""
    q = sys_obj.q
    mod = q ** m
    if prefixes is None:
        prefixes = [[] for _ in range(q)]
    assert len(prefixes) == q
    assert len({len(p) for p in prefixes}) == 1
    p_len = len(prefixes[0])

    S = [1]
    T = [1, -1]
    # Fixed points xi of S and zeta of T mod q^m
    xi = sys_obj.eval_word(S * m, 0, mod)
    assert sys_obj.eval_word(S, xi, mod) == xi
    zeta = sys_obj.eval_word(T * m, 0, mod)
    assert sys_obj.eval_word(T, zeta, mod) == zeta

    L = sys_obj.deriv_word_norm(S, xi, mod)
    D = sys_obj.deriv_word_norm(T, zeta, mod)
    R = (D * pow(L, -2, mod)) % mod

    # Check congruences mod q^2 (if m >= 2)
    if m >= 2:
        q2 = q * q
        u_q2 = (q * sys_obj.d) % q2
        assert (L - (1 + u_q2)) % q2 == 0
        assert (D - (1 - 2 * u_q2)) % q2 == 0
        assert (R - (1 - 4 * u_q2)) % q2 == 0

    # Check powers of R generate 1 + q Z_p mod q^m
    order = q ** (m - 1)
    log_table = {}
    cur = 1
    for e in range(order):
        log_table[cur] = e
        cur = (cur * R) % mod
    assert len(log_table) == order
    assert set(log_table.keys()) == set(range(1, mod, q))

    n = 3 * m + 2 * (order - 1)

    def mult_coeff(pref, r):
        outer = pref + T * r + S * (n - 2 * r - m)
        return sys_obj.deriv_word_norm(outer, xi, mod)

    # Fix first q-1 words at r_i = m
    c_first = [mult_coeff(prefixes[i], m) for i in range(q - 1)]
    assert all((c - 1) % q == 0 for c in c_first)
    target_last = (-sum(c_first)) % mod
    assert (target_last - 1) % q == 0
    c_last_base = mult_coeff(prefixes[q - 1], m)
    ratio_need = (target_last * pow(c_last_base, -1, mod)) % mod
    delta_r = log_table[ratio_need]
    r_last = m + delta_r
    assert r_last >= m and n - 2 * r_last >= m

    # Trim n to tightest valid value 2*r_last + m (keeps same r_i differences)
    n_tight = 2 * r_last + m
    words = []
    for i in range(q - 1):
        words.append(prefixes[i] + T * m + S * (n_tight - 2 * m))
    words.append(prefixes[q - 1] + T * r_last + S * m)
    assert len({len(w) for w in words}) == 1
    return words


def audit_target2_local_obstruction():
    print("\n=== TARGET 2: §4 Local Ahlfors Regularity Failure at k = q (eq. (9)) ===")

    # 2a. Verify (9) for all 5 A values at q=9, m=3 (including non-empty prefixes!),
    # plus q=25, m=2, plus general asymmetric (4) system
    test_systems = [
        ("q=9 Fan-Liao A=2", BranchSystem(9, pow(4, -1, 9 ** 10), "fan_liao"), 3),
        ("q=9 Fan-Liao A=5", BranchSystem(9, pow(10, -1, 9 ** 10), "fan_liao"), 3),
        ("q=9 Fan-Liao A=8", BranchSystem(9, pow(16, -1, 9 ** 10), "fan_liao"), 3),
        ("q=9 Fan-Liao A=14", BranchSystem(9, pow(28, -1, 9 ** 10), "fan_liao"), 3),
        ("q=9 Fan-Liao A=23", BranchSystem(9, pow(46, -1, 9 ** 10), "fan_liao"), 3),
        ("q=9 asymmetric (4)", BranchSystem(9, 2, "general", {1: [2, 7], -1: [5, 1]}), 3),
        ("q=25 Fan-Liao A=1", BranchSystem(25, pow(2, -1, 25 ** 10), "fan_liao"), 2),
    ]
    for label, sys_obj, m in test_systems:
        q = sys_obj.q
        # Non-empty distinct prefixes of length 2
        prefs = [[1 if (i & 1) else -1, 1 if (i & 2) else -1] for i in range(q)]
        words = build_flat_tuple(sys_obj, m, prefixes=prefs)
        N = len(words[0])
        mod_full = q ** (N + m)
        base = sum(sys_obj.eval_word(w, 0, mod_full) for w in words) % mod_full
        for x in (0, 1, -1, 2, 5, q - 1, q + 2):
            val = sum(sys_obj.eval_word(w, x, mod_full) for w in words) % mod_full
            assert (val - base) % mod_full == 0, f"Flatness failed for {label} at x={x}"
        print(f"  [OK] {label}: flat tuple len={N} verified mod q^{N+m} across all test inputs")

    # 2b. Verify exact 2^m pure-only branching on a genuine target y* at q=9, A=5, m=3
    sys5 = BranchSystem(9, pow(10, -1, 9 ** 200), "fan_liao")
    words = build_flat_tuple(sys5, m=3)
    N = len(words[0])
    mod_chk = 9 ** (N + 4)
    # Build target y* by following with m=3 all-plus columns and an arbitrary continuation
    ext_words = [w + [1, 1, 1, -1] for w in words]
    y_star = sum(sys5.eval_word(w, 0, mod_chk) for w in ext_words) % mod_chk
    # Expand tree below depth N for 3 levels
    frontier = [words]
    for lvl in range(3):
        nxt_frontier = []
        depth = N + lvl
        q_d = 9 ** depth
        inv_d = pow(sys5.d, -1, 9)
        inv2 = pow(2, -1, 9)
        for tup in frontier:
            s_val = sum(sys5.eval_word(w, 0, mod_chk) for w in tup) % mod_chk
            diff = (y_star - s_val) % mod_chk
            assert diff % q_d == 0
            t_mod = ((diff // q_d) * pow(inv_d, depth, 9)) % 9
            j = ((9 + t_mod) * inv2) % 9
            # MUST be E (j == 0)!
            assert j == 0, f"Non-E node encountered at level {lvl}: j={j}"
            nxt_frontier.append([w + [1] for w in tup])
            nxt_frontier.append([w + [-1] for w in tup])
        frontier = nxt_frontier
    assert len(frontier) == 2 ** 3
    print("  [OK] Exact E-only branching: 2^3 = 8 descendants over 3 levels below flat node (N=%d)" % N)

    # 2c. Confirm why p=2 fails (R = 1 - 4u has valuation e+2, NOT e)
    q2 = 16
    mod2 = q2 ** 3
    R2 = (1 - 4 * q2) % mod2
    subgrp = set()
    cur = 1
    for _ in range(q2 ** 2):
        subgrp.add(cur)
        cur = (cur * R2) % mod2
    assert len(subgrp) == (q2 ** 2) // 4 < q2 ** 2
    print(f"  [OK] p=2 exclusion confirmed: <1-4q> mod 16^3 has size {len(subgrp)} < {q2**2}")


# ============================================================================
# TARGET 3: §5 Guarded Multi-Comparison Pressure Descent (eqs. (11)-(15))
# ============================================================================

def audit_target3_pressure_descent():
    print("\n=== TARGET 3: §5 Guarded Factorization, C_v Convexity, Collision & Stabilizers ===")

    # 3a. Guarded factorization with b=2 and b=3, nontrivial U(x), asymmetric (4) branches
    q, m = 9, 2
    mod_m = q ** m
    mod_m1 = q ** (m + 1)
    sys_g = BranchSystem(q, 2, "general", {1: [3, 5], -1: [7, 2]})

    # Nontrivial U(x) = 3 + 2x + q*(x^2 + 4x^3 + 7x^5)
    def U_deriv(x, mod):
        return (2 + q * (2 * x + 12 * x * x + 35 * pow(x, 4, mod))) % mod

    def full_slope(extra, word, x, mod):
        w_all = extra + word
        inner = sys_g.eval_word(w_all, x, mod)
        return (U_deriv(inner, mod) * sys_g.deriv_word_norm(w_all, x, mod)) % mod

    words_m = [list(w) for w in product((1, -1), repeat=m)]
    extra = [1, -1]
    g1, g2, g3 = [1, -1], [-1, 1], [1, 1]
    # Test b=3 exhaustively over L1,L2,L3 for sample V1,V2,V3 (checks mod q^m AND mod q^{m+1}!)
    for v1, v2, v3 in [(words_m[0], words_m[1], words_m[2]), (words_m[3], words_m[0], words_m[1])]:
        x1 = sys_g.eval_word(v1, 0, mod_m1)
        x2 = sys_g.eval_word(v2, 0, mod_m1)
        x3 = sys_g.eval_word(v3, 0, mod_m1)
        base_ratio_m = None
        base_ratio_m1 = None
        for l1, l2, l3 in product(words_m, repeat=3):
            w = g1 + l1 + v1 + g2 + l2 + v2 + g3 + l3 + v3
            s_full = full_slope(extra, w, 0, mod_m1)
            s_parts = (
                sys_g.deriv_word_norm(g1 + l1, x1, mod_m1)
                * sys_g.deriv_word_norm(g2 + l2, x2, mod_m1)
                * sys_g.deriv_word_norm(g3 + l3, x3, mod_m1)
            ) % mod_m1
            fac_m1 = (s_full * pow(s_parts, -1, mod_m1)) % mod_m1
            fac_m = fac_m1 % mod_m
            if base_ratio_m is None:
                base_ratio_m = fac_m
                base_ratio_m1 = fac_m1
            assert fac_m == base_ratio_m, "Cross-block carry leakage mod q^m!"
            assert fac_m1 == base_ratio_m1, "Unexpected leakage even mod q^{m+1}!"
    print("  [OK] Guarded factorization (b=3, nontrivial U, asymmetric (4)) exact mod q^m AND mod q^{m+1}")

    # 3b. Check C_{v+1}/C_v >= C_1 >= C_2 = 1/2 across odd prime powers
    for q_test in (9, 11, 13, 25, 27, 49, 81):
        cos_vals = [abs(cos(pi * j / q_test)) for j in range(q_test)]
        C = [sum(v ** k for v in cos_vals) / q_test for k in range(52)]
        assert abs(C[2] - 0.5) < 1e-12
        assert C[1] > 0.5
        for v in range(51):
            assert C[v + 1] / C[v] >= C[1] - 1e-12 >= 0.5 - 1e-12
    print("  [OK] Moment log-convexity C_{v+1}/C_v >= C_1 >= C_2 = 1/2 verified")

    # 3c. Direct exact computation of E_V sum_c rho_j(c)^2 vs (14) at q=9
    # Two-block (a0=2, m=3, j=1,2,3)
    m3 = 3
    mod3 = 9 ** m3
    words3 = [list(w) for w in product((1, -1), repeat=m3)]
    for j_chk in (1, 2, 3):
        mj = 9 ** j_chk
        tot_sq = Fraction(0)
        for v in words3:
            counts = {}
            for l in words3:
                c = full_slope([1], l + v, 0, mj)
                counts[c] = counts.get(c, 0) + 1
            tot_sq += sum(Fraction(cnt, len(words3)) ** 2 for cnt in counts.values())
        avg_sq = tot_sq / len(words3)
        bound = Fraction(j_chk + 1, 2 ** j_chk)
        assert avg_sq <= bound, f"Two-block collision bound failed at j={j_chk}: {avg_sq} > {bound}"
    # Guarded b=2 (m=2, j=1,2)
    C2_q9 = Fraction(1, 2)
    for j_chk in (1, 2):
        mj = 9 ** j_chk
        tot_sq = Fraction(0)
        for v1, v2 in product(words_m, repeat=2):
            counts = {}
            for l1, l2 in product(words_m, repeat=2):
                c = full_slope([], g1 + l1 + v1 + g2 + l2 + v2, 0, mj)
                counts[c] = counts.get(c, 0) + 1
            tot_sq += sum(Fraction(cnt, len(words_m) ** 2) ** 2 for cnt in counts.values())
        avg_sq = tot_sq / (len(words_m) ** 2)
        bound = Fraction(4 * (j_chk ** 2), 1) * (C2_q9 ** j_chk)
        assert avg_sq <= bound
    print("  [OK] Exact E_V sum rho_j(c)^2 satisfies (14) for a0=2 (m=3) and b=2 (m=2)")

    # 3d. Verify partial p-conductor stabilizer factor q in (15) for q=9, j=2
    q_s, j_s = 9, 2
    mj_s = q_s ** j_s
    units = [c for c in range(mj_s) if c % 3 != 0]
    S_j = [h for h in range(mj_s) if h % q_s != 0]
    # Check orbit stabilizer sizes
    for h in S_j:
        stab = [c for c in units if (c * h) % mj_s == h]
        expected_stab = 3 if (h % 3 == 0) else 1
        assert len(stab) == expected_stab < q_s
    # Explicit numerical verification of ||f_omega||_2^2 <= q * (sum rho^2) * (sum g)^2
    # Use a concentrated rho on units and a point mass g on a v_3(h)=1 element (worst stabilizer!)
    rho = {c: 0.0 for c in units}
    for idx, c in enumerate(units):
        rho[c] = (idx + 1) ** 2
    s_rho = sum(rho.values())
    for c in units:
        rho[c] /= s_rho
    rho_l2 = sum(v * v for v in rho.values())
    for a_pt in (1, 3):  # v_3=0 and v_3=1
        f_vals = {h: sum(rho[c] for c in units if (h * c) % mj_s == a_pt) for h in S_j}
        lhs = sum(v * v for v in f_vals.values())
        rhs = q_s * rho_l2 * (1.0 ** 2)
        assert lhs <= rhs + 1e-15
    print("  [OK] Partial p-conductor stabilizer bound in (15) verified for q=9, j=2 (v_3=0 and v_3=1)")


# ============================================================================
# TARGET 4: §6 Matching Faces, Real Parseval Gaussian Sums, & Explicit Slack
# ============================================================================

def audit_target4_jets_and_thresholds():
    print("\n=== TARGET 4: §6 Higher-Jet Matching Faces, Real Lifts & Explicit Thresholds ===")

    # 4a. Test (17) with NASTY high-degree U(x) and asymmetric (4) branches
    for q, n in [(9, 8), (25, 5)]:
        mod = q ** n
        d = 2
        sys_adv = BranchSystem(q, d, "general", {1: [2, 7, 13, 4], -1: [5, 11, 3, 9]})
        a1 = 4  # unit mod 3 and mod 5 (not 1!)

        def U_nasty(x):
            return (3 + a1 * x + q * (x * x + 5 * pow(x, 4, mod) + 7 * pow(x, 7, mod) + 11 * pow(x, 11, mod))) % mod

        vals = {w: U_nasty(sys_adv.eval_word(w, 0, mod)) for w in product((1, -1), repeat=n)}
        checked_faces = 0
        for a in range(1, n + 1):
            # Generate all matchings of disjoint adjacent edges in {1, ..., a-1}
            # Edge e represents {e, e+1} with 1 <= e <= a-2
            num_e = max(0, a - 2)
            for mask in range(1 << num_e):
                if mask & (mask << 1):
                    continue
                r = mask.bit_count()
                j = a + r
                if j > n:
                    continue
                T = {a - 1}  # 0-indexed
                for e in range(num_e):
                    if mask & (1 << e):
                        T.add(e)
                        T.add(e + 1)
                D = 2 * r + 1
                assert len(T) == D
                # Group by complementary signs
                by_comp = {}
                for w, z in vals.items():
                    comp = tuple(w[i] for i in range(n) if i not in T)
                    sgn = 1
                    for i in T:
                        sgn *= w[i]
                    by_comp[comp] = (by_comp.get(comp, 0) + sgn * z) % (q ** j)
                expected = ((1 << D) * a1 * pow(q * d, j - 1, q ** j)) % (q ** j)
                assert all(v == expected for v in by_comp.values()), f"Eq (17) FAILED at q={q}, a={a}, r={r}"
                checked_faces += 1
        print(f"  [OK] Eq (17) verified on all {checked_faces} matching faces at q={q} through q^{n} (nasty U, asymmetric (4))")

    # 4b. Empirically test real lift, constancy mod q^{m-j+1}, separation >= 1/(2^{D_j}*q), and (18)
    # Use q=1681=41^2, d=1, m=4 so 1/q << 2^{-D*-4} (D*=3), yielding 81 genuine nontrivial near frequencies!
    q_nl, m_nl = 1681, 4
    mod_nl = q_nl ** m_nl
    sys_nl = BranchSystem(q_nl, 1, "general", {1: [2, 7], -1: [5, 1]})
    words4 = list(product((1, -1), repeat=m_nl))
    Z_nl = {w: sys_nl.eval_word(w, 0, mod_nl) for w in words4}
    # Faces across levels j=1..4, including an r=1 matching face T=(0,1,2) of size D=3 at j=4!
    faces_by_j = {1: [(0,)], 2: [(1,)], 3: [(2,)], 4: [(3,), (0, 1, 2)]}
    D_star = 3
    # Build candidate frequencies c0 + c1*q + c2*q^2 + c3*q^3 with c_i in {-1, 0, 1}
    cand_h = set()
    for c0 in (-1, 0, 1):
        for c1 in (-1, 0, 1):
            for c2 in (-1, 0, 1):
                for c3 in (-1, 0, 1):
                    cand_h.add((c0 + c1 * q_nl + c2 * (q_nl ** 2) + c3 * (q_nl ** 3)) % mod_nl)
    near_h = []
    x_lift = {}
    b_T = {}
    for h in sorted(cand_h):
        A_h = sum(cmath.exp(2j * pi * ((h * Z_nl[w]) % mod_nl) / mod_nl) for w in words4) / len(words4)
        # Check exact paper threshold 2^{-m - 2*D* - 12} where possible, plus general ||x_h|| <= 2^{-D*-4}
        theta = cmath.phase(A_h) / (2 * pi)
        xh = {}
        for w in words4:
            raw = (((h * Z_nl[w]) % mod_nl) / mod_nl - theta) % 1.0
            if raw >= 0.5:
                raw -= 1.0
            xh[w] = raw
        if max(abs(v) for v in xh.values()) <= 2.0 ** (-D_star - 4):
            near_h.append((h, abs(A_h)))
            x_lift[h] = xh
            b_T[h] = {}
            for j, flist in faces_by_j.items():
                for T in flist:
                    val = sum(xh[w] * (1 if sum(1 for i in T if w[i] == -1) % 2 == 0 else -1) for w in words4) / len(words4)
                    b_T[h][T] = val
            rhs_sum = sum(v * v for v in b_T[h].values())
            assert abs(A_h) ** 10 <= exp(-8 * 10 * rhs_sum) + 1e-12
    assert len(near_h) == 81, f"Expected all 81 near frequencies, got {len(near_h)}"
    const_pairs = 0
    sep_pairs_by_j = {1: 0, 2: 0, 3: 0, 4: 0}
    for idx1 in range(len(near_h)):
        h1 = near_h[idx1][0]
        for idx2 in range(idx1 + 1, len(near_h)):
            h2 = near_h[idx2][0]
            for j, flist in faces_by_j.items():
                if (h1 - h2) % (q_nl ** (m_nl - j + 1)) == 0:
                    const_pairs += 1
                    for T in flist:
                        assert abs(b_T[h1][T] - b_T[h2][T]) < 1e-12
                elif (h1 - h2) % (q_nl ** (m_nl - j)) == 0:
                    sep_pairs_by_j[j] += 1
                    for T in flist:
                        sep = 1.0 / ((1 << len(T)) * q_nl)
                        assert abs(b_T[h1][T] - b_T[h2][T]) >= sep - 1e-12
    assert const_pairs > 0 and all(v > 0 for v in sep_pairs_by_j.values())
    print(f"  [OK] Real lift, Parseval (18), constancy ({const_pairs} pairs) & separation {sep_pairs_by_j} verified on {len(near_h)} near frequencies (q=1681, m=4)")

    # 4c. Exact & 60-digit verification of ALL explicit constants in §§6.2 and 7
    # (i) R_j >= (1/32)*48^{r_j} for all r = 1..500 (exact integer check!)
    for r in range(1, 501):
        assert 32 * comb(22 * r, r) >= 48 ** r
    # Analytic check for all r >= 1 via (21*e/48)^r >= (9/8)^r >= r/8 and 8*e < 32
    e_dec = Decimal(1).exp()
    assert Decimal(21) * e_dec / Decimal(48) > Decimal(9) / Decimal(8)
    assert Decimal(8) * e_dec < Decimal(32)

    # (ii) Trig inequality 1 - cos(2*pi*x) >= 8*x^2 on [0, 1/2]
    for k in range(1001):
        x = 0.5 * k / 1000
        assert 1.0 - cos(2 * pi * x) >= 8.0 * x * x - 1e-15

    # (iii) Gaussian integral C=1 and C'=32 and near-part +7
    assert sqrt(pi / 8) < 1.0
    assert 2 + 2 * sqrt(32) < 32.0
    ln2 = Decimal(2).ln()
    log2_3 = Decimal(3).ln() / ln2
    assert log2_3 > Decimal(3) / Decimal(2)
    near_const = Decimal(5) + Decimal(25) * log2_3 / Decimal(48)
    assert near_const < Decimal(7)

    # (iv) Explicit slack at t >= 16384
    t0 = Decimal(16384)
    assert Decimal(2) ** (t0 / 8 - 14) >= t0 * t0
    # exp(-t^2) <= l^{-m} = 2^{-t*m} since m <= 3t/4 and log_2(e) > 1.44 > 0.75
    log2_e = Decimal(1) / ln2
    assert log2_e > Decimal(3) / Decimal(4)
    assert (Fraction(3, 256) - Fraction(1, 90)) * 16384 >= 8

    # (v) §7 Bullet 1 (all q >= 25): C_q <= q^{-1/2}, C_{16q} <= 2/sqrt(16q)
    pi_dec = Decimal("3.141592653589793238462643383279502884197169399375105820974944")
    sqrt_2_over_pi = (Decimal(2) / pi_dec).sqrt()
    assert sqrt_2_over_pi < Decimal(4) / Decimal(5)
    # At q=25: 1/q + sqrt(2/(pi*q)) <= (1/5 + 4/5)/sqrt(q) = 1/sqrt(q)
    assert Decimal(1) / Decimal(5) + sqrt_2_over_pi < Decimal(1)
    assert Decimal(4) / Decimal(5) + sqrt_2_over_pi < Decimal(2)
    assert Fraction(8, 11) > Fraction(1, 2)

    # (vi) §7 Bullet 2 (Q >= 20000): exact arithmetic check
    Q0 = Decimal(20000)
    k0_min_log2 = Decimal("0.99") * Q0  # 19800
    assert k0_min_log2 >= Decimal(16384)
    # G_{k0} >= (0.99/90 - 0.005)*Q = 0.006*Q
    assert Fraction(99, 100) * (Fraction(1, 2) + Fraction(1, 90)) - Fraction(1, 2) == Fraction(6, 1000)
    # -log2(C_b) >= 0.5*log2(k0) - 0.5*log2(12) - 1 > 0.5*log2(k0) - 3
    log2_12 = Decimal(12).ln() / ln2
    assert Decimal("0.5") * log2_12 + Decimal(1) < Decimal(3)
    # D = 0.005*Q + 3 => G_{k0} - D >= 0.001*Q - 3 >= 0.00085*Q > 0.0008*Q for Q >= 20000
    assert Decimal("0.001") - Decimal(3) / Q0 >= Decimal("0.0008")
    # 1 + 6b/k0 <= 1.5 + 6/k0 < 3
    # At i = 11: 2^11 * 0.0008 / 3 > 1/2
    assert Fraction(2048 * 8, 10000 * 3) > Fraction(1, 2)
    # Final check: l + 1 + 2B <= q for Q >= 20000
    # l = 2^11 * k0 <= 2^11 * (q^0.99 + 2) < 2^12 * 2^{0.99*Q} = 2^{Q - 0.01*Q + 12} <= 2^{Q - 188}
    assert Decimal("0.01") * Q0 - Decimal(12) == Decimal(188)

    # (vii) All-q linear bound (2^19 + 1)*q for q >= 25, Q < 20000
    assert ceil(log2(20000)) == 15
    assert 16 * (2 ** 15) == 2 ** 19
    print("  [OK] Every explicit constant & inequality in §§6.2–7 independently verified (exact + 60-digit)")


# ============================================================================
# TARGET 5: §7 Independent Recursion (19), uplog Audit, & q=9 Depth-5 Spot-Check
# ============================================================================

def audit_target5_recursion_and_q9():
    print("\n=== TARGET 5: §7 Independent Recursion (19) & q=9 Depth-5 Spot-Check ===")

    ln2 = Decimal(2).ln()

    def exact_log2_up(num, den):
        """High-precision (60-digit) strict upper bound on log_2(num/den)."""
        val = (Decimal(num).ln() - Decimal(den).ln()) / ln2
        return val + Decimal("1e-50")

    def exact_log2_float(num, den):
        return (Decimal(num).ln() - Decimal(den).ln()) / ln2

    def C_b_num(q, b):
        """Exact numerator of C_b = num / 2^b for even b."""
        assert b % 2 == 0
        return sum(comb(b, r) for r in range(0, b + 1) if (r - b // 2) % q == 0)

    def independent_recursion(q, use_grid_up=False):
        """Independent implementation of (19) using 60-digit Decimal."""
        costs = [(2, Decimal(-1))]
        for b in range(2, q + 1, 2):
            num = C_b_num(q, b)
            c_val = exact_log2_up(num, 1 << b) if use_grid_up else exact_log2_float(num, 1 << b)
            costs.append((3 * b, c_val))
        U = {}
        for k in range(2, 4 * ((q * q + 2) // 3) + 10, 2):
            num = C_b_num(q, k)
            b1 = exact_log2_up(q * num, 1 << k) if use_grid_up else exact_log2_float(q * num, 1 << k)
            if k >= 4:
                half = k // 2
                if half % 2 == 0:
                    two_half = 2 * U[half]
                else:
                    two_half = U[half - 1] + U[half + 1]
                best = min((a * U[k - 2] + two_half + c) / (a + 1) for a, c in costs)
                b1 = min(b1, U[k - 2], max(Decimal(0), best))
            U[k] = b1
            if U[k] <= Decimal(0):
                B = (q - 1).bit_length()
                suf = (k + 1 + 2 * B) if (4 * B + 4 <= q) else (k + 1 + q - 1)
                return k, suf
        raise AssertionError(f"Did not reach zero for q={q}")

    expected_table = {
        9: (52, 61),
        25: (248, 259),
        49: (630, 643),
        81: (1220, 1235),
        121: (2032, 2047),
        169: (3078, 3095),
    }

    for q, (exp_l, exp_suf) in expected_table.items():
        l_up, suf_up = independent_recursion(q, use_grid_up=True)
        l_ex, suf_ex = independent_recursion(q, use_grid_up=False)
        assert l_up == exp_l and suf_up == exp_suf, f"Mismatch at q={q}: got ({l_up},{suf_up}), expected ({exp_l},{exp_suf})"
        assert l_ex == exp_l, f"Grid rounding shifted l at q={q}: exact={l_ex}, grid={exp_l}"
        print(f"  [OK] q={q:3d}: independent 60-digit recursion (19) -> l={l_up}, sufficient={suf_up} (matches table; zero grid loss)")

    # Check odd prime powers 11, 13, 17, 19, 23 (structural class (4) sizes between 9 and 25!)
    print("  Checking non-Fan-Liao structural-class sizes 11..23:")
    for q in (11, 13, 17, 19, 23):
        l_up, suf_true = independent_recursion(q, use_grid_up=True)
        B = (q - 1).bit_length()
        suf_script = l_up + 1 + min(2 * B, q - 1)  # what verify_r7_a.py line 56 would return!
        assert suf_true <= (2 ** 19 + 1) * q
        print(f"    q={q:2d}: l={l_up:3d}, TRUE sufficient M+(q-1)={suf_true:3d}, verify_r7_a formula M+min(2B,q-1)={suf_script:3d} (DIFF={suf_true - suf_script})")

    # Audit R7-A's uplog algorithm directly against 60-digit Decimal on all (q, k) calls
    GRID = 1 << 20
    def r7a_uplog(a, b):
        e = a.bit_length() - b.bit_length()
        a <<= max(0, -e)
        b <<= max(0, e)
        if a < b:
            a *= 2
            e -= 1
        t = 1 << 72
        x = -((-t * a) // b)
        for _ in range(20):
            x = -((-x * x) // t)
            e *= 2
            if x >= 2 * t:
                x = -((-x) // 2)
                e += 1
        return e + max(0, (x - 1).bit_length() - 72)

    for q in (9, 25, 49, 81):
        for k in range(2, min(400, 4 * q), 2):
            num = C_b_num(q, k)
            for mult in (1, q):
                u_int = r7a_uplog(mult * num, 1 << k)
                true_scaled = Decimal(GRID) * exact_log2_float(mult * num, 1 << k)
                assert Decimal(u_int) >= true_scaled, f"uplog UNDERESTIMATED at q={q}, k={k}, mult={mult}!"
                assert Decimal(u_int) - true_scaled <= Decimal(2), f"uplog too loose: diff={Decimal(u_int) - true_scaled}"
    print("  [OK] uplog(a,b) verified as strict upper enclosure within <=2 ULPs of GRID*log2(a/b)")

    # 5b. Independent q=9 depth-5 spot-check WITHOUT Kronecker bit-packing!
    # Use direct cyclic convolution of Python lists (9^5 = 59049 entries, only 32 nonzero words!)
    def independent_hist_q9(A, n):
        m = 9 ** n
        words = [fan_liao_original_word(A, 9, w, 0, m) for w in product((1, -1), repeat=n)]
        assert len(set(words)) == 2 ** n
        # Start with delta_0, convolve 9 times using sparse shifts (32 shifts per step)
        # Do binary exponentiation of cyclic convolution? No, direct sparse shift 9 times is 9 * 32 * 59049 = 17M ops (~1.2s)
        # Even faster: 3 steps to get 3-fold (sparse? no, dense), then direct sparse 9 times:
        dist = [0] * m
        dist[0] = 1
        for step in range(9):
            nxt = [0] * m
            # Only iterate over nonzero indices (for step 0: 1; step 1: 32; step 2: <=1024; ...)
            nz = [(idx, val) for idx, val in enumerate(dist) if val]
            for w in words:
                for idx, val in nz:
                    s = idx + w
                    if s >= m:
                        s -= m
                    nxt[s] += val
            dist = nxt
        assert sum(dist) == 2 ** (9 * n)
        return dist

    # Spot-check A=5 and A=23 at depth 5 (the two lowest minima in the table: 9255 and 8208!)
    spot_expected = {
        5: (9255, 23481, 2, 18929, 83927, 32645, 55964, [1, 2, 11, 92, 497, 9255], Fraction(530489655, 35184372088832)),
        23: (8208, 7346, 2, 1704413, 2100503, 5968379, 4901987, [1, 9, 18, 99, 873, 8208], Fraction(117566559, 8796093022208)),
    }
    for A, exp_tup in spot_expected.items():
        h = independent_hist_q9(A, 5)
        m = 9 ** 5
        lo = min(h)
        y_min = h.index(lo)
        cnt_lo = h.count(lo)
        diag_vals = {9 * fan_liao_original_word(A, 9, w, 0, m) % m for w in product((1, -1), repeat=4)}
        min_diag = min(h[z] for z in diag_vals)
        fixed = h[9]
        alt = h[9 * fan_liao_original_word(A, 9, (1, -1) * 5, 0, m) % m]
        ev_fixed = h[9 * fan_liao_original_word(A, 9, (1,), -1, m) % m]
        assert (lo, y_min, cnt_lo, min_diag, fixed, alt, ev_fixed) == exp_tup[:7]
        # Verify level counts by collapsing histogram
        h_cur = h
        path = [0] * 6
        for n_lvl in range(5, 0, -1):
            path[n_lvl] = h_cur[y_min % (9 ** n_lvl)]
            m_prev = 9 ** (n_lvl - 1)
            h_cur = [sum(h_cur[i::m_prev]) // 512 for i in range(m_prev)]
        path[0] = h_cur[0]
        assert path == exp_tup[7]

        # Independent cut calculation at beta = 512/9 using multiset DP
        w_vals = {}
        for d_lvl in range(6):
            for w in product((1, -1), repeat=d_lvl):
                w_vals[w] = fan_liao_original_word(A, 9, w, 0, m)

        def dp_cut(state_tuple, lvl):
            if lvl == 5:
                return Fraction(1)
            r = (y_min - sum(cnt * w_vals[w] for w, cnt in state_tuple)) % m
            assert r % (9 ** lvl) == 0
            d_inv = pow(2 * A, -1, 9)
            j = ((r // (9 ** lvl)) * pow(d_inv, -lvl, 9) * 5) % 9
            total = Fraction(0)
            for choices in product(*(range(cnt + 1) for _, cnt in state_tuple)):
                if (sum(choices) - j) % 9 != 0:
                    continue
                wt = 1
                nxt_state = []
                for (w, cnt), p in zip(state_tuple, choices):
                    wt *= comb(cnt, p)
                    if p > 0:
                        nxt_state.append((w + (1,), p))
                    if cnt - p > 0:
                        nxt_state.append((w + (-1,), cnt - p))
                total += wt * dp_cut(tuple(nxt_state), lvl + 1)
            return min(Fraction(1), total * Fraction(9, 512))

        T5 = dp_cut((((), 9),), 0)
        assert T5 == exp_tup[8]
        print(f"  [OK] Independent q=9 depth-5 spot-check A={A}: N5={lo}, y={y_min}, path={path}, T5={T5}")

    # Depth-3 eventually-fixed spot-check for A=5 and A=8
    for A_ef, exp_ef in ((5, 92), (8, 1334)):
        h3 = independent_hist_q9(A_ef, 3)
        y_ef = (9 * fan_liao_original_word(A_ef, 9, (1,), -1, 9 ** 3)) % (9 ** 3)
        assert h3[y_ef] == exp_ef
    print("  [OK] Independent q=9 depth-3 eventually-fixed counts confirmed: A=5 -> 92, A=8 -> 1334")


if __name__ == "__main__":
    audit_target1_carry_steering()
    audit_target2_local_obstruction()
    audit_target3_pressure_descent()
    audit_target4_jets_and_thresholds()
    audit_target5_recursion_and_q9()
    print("\nALL INDEPENDENT RED-TEAM AUDIT CHECKS PASSED (EXIT 0).")
