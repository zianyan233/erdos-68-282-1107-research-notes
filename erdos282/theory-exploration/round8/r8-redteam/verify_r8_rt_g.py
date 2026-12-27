# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""
Independent Adversarial Red-Team Verifier (R8-RT-G) for Round 8 Track R8-G.
Standard library and exact integer/rational arithmetic only; zero shared code
with verify_r8_g.py; zero floating-point operations.
Run with: python3 -B theory-exploration/round8/r8-redteam/verify_r8_rt_g.py
"""
from collections import defaultdict, deque
from fractions import Fraction
from math import gcd, lcm
import time

if not __debug__:
    raise RuntimeError("Assertions must be enabled (run with python3 -B, without -O).")

# Reference words and constants from R8-G report statements
WORD_W = (
    (1, 3, 1),
    (3, 5, 5),
    (1, 2, 2),
    (1, 1, 1),
    (1, 6, 2),
    (3, 7, 1),
    (7, 37, 37),
)
WORD_V = (
    (2, 7, 1),
    (7, 34, 1),
    (34, 109, 1),
    (109, 261, 9),
    (29, 93, 31),
    (3, 10, 10),
    (1, 6, 2),
    (3, 7, 1),
    (7, 37, 37),
)
WORD_PAU = (
    (1, 2, 1),
    (2, 3, 1),
    (3, 4, 1),
    (4, 5, 1),
    (5, 6, 1),
    (6, 7, 7),
)
HEADS_ODD_O = (8, 11, 16, 13, 16, 11, 8, 13)
WORD_ODD_O = tuple((HEADS_ODD_O[i], HEADS_ODD_O[(i + 1) % 8], 1) for i in range(8))

MOD_Q = 23310
CENTER_Z = 9620
MOD_V = 543632509980
ROOTS_37 = (0, 3, 8, 12, 22, 26, 31, 34)
ROOTS_37_SET = frozenset(ROOTS_37)

EXPECTED_32_MOD_11655 = [
    142, 170, 737, 1150, 1465, 2032, 2627, 2690,
    3005, 3922, 3985, 4300, 4517, 4832, 5525, 5812,
    5840, 6127, 6820, 7135, 7352, 7667, 7730, 8647,
    8962, 9025, 9620, 10187, 10502, 10915, 11482, 11510,
]

EXPECTED_19_NONTERMINATORS = [
    (2, 31, 9, 9620, 9),
    (7, 34, 1, 170, 8),
    (2, 37, 6, 9620, 6),
    (11, 37, 4, 22570, 11),
    (22, 41, 31, 22570, 38),
    (9, 67, 7, 15640, 14),
    (2, 73, 9, 9620, 9),
    (28, 73, 15, 9620, 15),
    (43, 82, 30, 22570, 37),
    (29, 93, 14, 22570, 21),
    (5, 96, 6, 20680, 13),
    (13, 96, 7, 20680, 14),
    (30, 101, 9, 13120, 16),
    (35, 111, 8, 9620, 8),
    (49, 116, 22, 9620, 22),
    (7, 118, 22, 9620, 22),
    (55, 123, 19, 9620, 19),
    (25, 141, 14, 4300, 21),
    (28, 141, 15, 4300, 22),
]


def p_val(n, p):
    assert n != 0
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


def in_entry_E(b):
    return (
        (b % 7 == 2)
        and (b % 9 in (7, 8))
        and (b % 5 in (0, 2))
        and (b % 37 in ROOTS_37_SET)
    )


def poly_sub_z(A, B):
    sz = max(len(A), len(B))
    out = [(A[i] if i < len(A) else 0) - (B[i] if i < len(B) else 0) for i in range(sz)]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_mul_z(A, B):
    out = [0] * (len(A) + len(B) - 1)
    for i, c1 in enumerate(A):
        if c1:
            for j, c2 in enumerate(B):
                out[i + j] += c1 * c2
    return out


def poly_eval_mod(P, x, mod):
    if mod == 1:
        return 0
    acc = 0
    for c in reversed(P):
        acc = (acc * x + c) % mod
    return acc


def simulate_unused_greedy(m0, b0, max_steps, a=5, d=7):
    """Exact full-set unused-label greedy simulation with explicit used set."""
    used = set()
    rows = []
    labels = []
    bit_lengths = []
    m, b = m0, b0
    for _ in range(max_steps):
        if m == 0:
            break
        assert gcd(m, b) == 1 and gcd(b, d) == 1
        ceil_y = (b + m - 1) // m
        N = ceil_y + ((a - ceil_y) % d)
        while N in used:
            N += d
        assert not labels or N > labels[-1]
        used.add(N)
        labels.append(N)
        r = m * N - b
        if r == 0:
            m, b = 0, 1
            bit_lengths.append(0)
            break
        g = gcd(r, (b % r) * (N % r))
        rows.append((m, r, g))
        m = r // g
        b = (b * N) // g
        bit_lengths.append(b.bit_length())
    return tuple(rows), labels, m, b, bit_lengths


def verify_symbolic_chart_zt(word, b_const, b_step, a=5, d=7):
    """
    Independent symbolic polynomial verifier over Z[T].
    Checks exact division by m_i and g_i in Z[T], N_i in a + d Z[T],
    strict coprimality gcd(m_i, B_i(t)) == 1 over Z/m_i Z,
    universal absence of extra fee cancellation gcd(r_i, B_i(t) N_i(t)) == g_i over Z/r_i Z,
    strict positivity of every coefficient of label increments, and return into C.
    """
    B = [b_const, b_step]
    if b_const <= d * word[0][0]:
        return False, "initial start is not strictly fresh"
    Bs = [B]
    Ns = []
    for idx, (m, r, g) in enumerate(word):
        nxt_m = word[idx + 1][0] if idx + 1 < len(word) else 1
        if r != g * nxt_m or not (0 < r < d * m) or gcd(m, r) != 1:
            return False, f"row {idx}: invalid triple {(m, r, g)}"
        shifted = list(B)
        shifted[0] += r
        if any(c % m != 0 for c in shifted):
            return False, f"row {idx}: m={m} does not divide B+r in Z[T]"
        N = [c // m for c in shifted]
        if (N[0] - a) % d != 0 or any(c % d != 0 for c in N[1:]):
            return False, f"row {idx}: N not in {a} + {d} Z[T]"
        for t in range(m):
            if gcd(m, poly_eval_mod(B, t, m)) != 1:
                return False, f"row {idx}: gcd(m, B({t})) != 1"
        prod = poly_mul_z(B, N)
        if any(c % g != 0 for c in prod):
            return False, f"row {idx}: g={g} does not divide B*N in Z[T]"
        for t in range(r):
            bt = poly_eval_mod(B, t, r)
            nt = poly_eval_mod(N, t, r)
            if gcd(r, (bt * nt) % r) != g:
                return False, f"row {idx}: extra fee divisibility at t={t} mod {r}"
        B = [c // g for c in prod]
        Ns.append(N)
        Bs.append(B)

    if len(B) != (1 << len(word)) + 1 or B[-1] <= 0:
        return False, "unexpected final degree"
    if (B[0] - CENTER_Z) % MOD_Q != 0 or any(c % MOD_Q != 0 for c in B[1:]):
        return False, "final B not in CENTER_Z + MOD_Q Z[T]"

    # Strict coefficientwise positivity of freshness and label growth chains
    fresh_diff = poly_sub_z(Bs[0], [d * word[0][0]])
    assert all(c > 0 for c in fresh_diff)
    for i in range(len(Ns) - 1):
        ndiff = poly_sub_z(Ns[i + 1], Ns[i])
        assert len(ndiff) == (1 << (i + 1)) + 1 and all(c > 0 for c in ndiff)
    end_diff = poly_sub_z(Bs[-1], Ns[-1])
    assert len(end_diff) == (1 << len(word)) + 1 and all(c > 0 for c in end_diff)
    ret_idx = [(Bs[-1][0] - CENTER_Z) // MOD_Q] + [c // MOD_Q for c in Bs[-1][1:]]
    assert all(c > 0 for c in ret_idx)
    return True, (Bs, Ns)


def trace_local_centers(a, d, word, p, z0, h0):
    seq = [(z0, h0)]
    z, h = z0, h0
    for m, r, g in word:
        lam = p_val(m * d, p)
        assert h >= lam
        assert (z + r - m * a) % (p ** lam) == 0
        if lam > 0:
            assert z % p != 0
        e = p_val(m * g, p)
        h_next = h + min(h, p_val(2 * z + r, p)) - e
        assert h_next >= 0
        num = z * (z + r)
        assert num % (p ** e) == 0
        u = (m * g) // (p ** e)
        z = ((num // (p ** e)) * pow(u, -1, p ** h_next)) % (p ** h_next) if h_next > 0 else 0
        h = h_next
        seq.append((z, h))
    return seq


def audit_sec1_entry_and_142():
    print("[1/5] Auditing §1 64-class characterization (eq. (2)), tables, Z[T] charts, and 1/142 replay...", flush=True)
    assert MOD_Q == 2 * (3 ** 2) * 5 * 7 * 37
    assert CENTER_Z % 2 == 0 and CENTER_Z % 9 == 8 and CENTER_Z % 5 == 0
    assert CENTER_Z % 7 == 2 and CENTER_Z % 37 == 0

    # Verify F_37 backward inversion sets from §1 L53-54
    cur = {0}
    inv_sets = []
    for i in range(5, -1, -1):
        mi, ri, gi = WORD_W[i]
        Di = mi * gi
        targets = {(Di * y) % 37 for y in cur}
        nxt = {x for x in range(37) if (x * (x + ri)) % 37 in targets}
        inv_sets.append(sorted(nxt))
        cur = nxt
    assert inv_sets == [
        [0, 30],
        [0, 31],
        [0, 36],
        [0, 5, 30, 35],
        [0, 1, 14, 18, 31, 32],
        list(ROOTS_37),
    ]

    # Verify 3-adic and 7-adic table in §1 L56-65
    expected_3_tail = [(7, 2), (2, 1), (4, 2), (20, 4), (17, 4), (1, 3), (53, 4)]
    assert trace_local_centers(5, 7, WORD_W, 3, 7, 2)[1:] == expected_3_tail
    assert trace_local_centers(5, 7, WORD_W, 3, 8, 2)[1:] == expected_3_tail
    assert trace_local_centers(5, 7, WORD_W, 7, 2, 1) == [
        (2, 1), (10, 2), (10, 2), (11, 2), (34, 2), (43, 2), (47, 2), (2, 1)
    ]

    # Verify 32 classes mod 11655, 64 classes mod 23310, and prime-divisor minimality
    classes_64 = [b for b in range(1, MOD_Q + 1) if in_entry_E(b)]
    assert len(classes_64) == 64
    assert classes_64[:32] == EXPECTED_32_MOD_11655
    assert classes_64[32:] == [x + 11655 for x in EXPECTED_32_MOD_11655]
    for p_div in (3, 5, 7, 37):
        shift = 11655 // p_div
        assert any(in_entry_E(b) != in_entry_E(b + shift) for b in classes_64[:32])

    # Exhaustive necessity + sufficiency test across ALL b in {2..6} U {8..23317}
    w_hf = tuple((m, g) for m, _, g in WORD_W)
    matched_w = []
    matched_hf = []
    for b0 in list(range(2, 7)) + list(range(8, 8 + MOD_Q)):
        if b0 % 7 == 0:
            continue
        used = set()
        m, b = 1, b0
        ok_w = True
        ok_hf = True
        for s_idx in range(7):
            if m == 0:
                ok_w = ok_hf = False
                break
            yc = (b + m - 1) // m
            N = yc + ((5 - yc) % 7)
            while N in used:
                N += 7
            used.add(N)
            r = m * N - b
            if r == 0:
                ok_w = ok_hf = False
                break
            g = gcd(r, (b % r) * (N % r))
            if (m, r, g) != WORD_W[s_idx]:
                ok_w = False
            if (m, g) != w_hf[s_idx]:
                ok_hf = False
            if not ok_w and not ok_hf:
                break
            m, b = r // g, (b * N) // g
        if ok_w:
            assert m == 1 and b >= CENTER_Z and b % MOD_Q == CENTER_Z
            matched_w.append(b0)
        if ok_hf:
            matched_hf.append(b0)

    expected_window = [b0 for b0 in range(8, 8 + MOD_Q) if in_entry_E(b0)]
    assert matched_w == expected_window and matched_hf == expected_window

    # Check b = 2 small exception explicitly
    rows_b2, labs_b2, m_b2, _, _ = simulate_unused_greedy(1, 2, 30, 5, 7)
    assert rows_b2[:2] == ((1, 3, 1), (3, 26, 2)) and labs_b2[:2] == [5, 12]
    assert m_b2 == 0 and len(labs_b2) == 27

    # Symbolic Z[T] degree-128 verification across all 64 representatives mod 23310
    for rep in classes_64:
        ok_rep, (Bs_rep, _) = verify_symbolic_chart_zt(WORD_W, rep, MOD_Q)
        assert ok_rep
        rows_r, _, m_r, b_r, _ = simulate_unused_greedy(1, rep, 7, 5, 7)
        assert rows_r == WORD_W and m_r == 1 and b_r == Bs_rep[-1][0]

    # Real 14-step (2 full cycles) greedy replay of 1/142
    rows_142, labs_142, m_142, b_142, bits_142 = simulate_unused_greedy(1, 142, 14, 5, 7)
    assert rows_142 == WORD_W * 2
    assert labs_142[:3] == [145, 6865, 28270072]
    assert bits_142[6] == 761 and bits_142[13] == 97240
    assert m_142 == 1 and b_142 % MOD_Q == CENTER_Z
    print("  -> §1 PASS (all 23,315 tested starts, all 64 Z[T] deg-128 charts, and 1/142 14-step replay verified).", flush=True)


def audit_sec2_chart_2_31():
    print("[2/5] Auditing §2 degree-512 chart 2/(31 + 543632509980 T), modulus minimality, and 25-step replay...", flush=True)
    assert MOD_V == (2 ** 2) * (3 ** 2) * 5 * (7 ** 2) * 17 * 29 * 31 * 37 * 109
    ok_v, (Bs_v, _) = verify_symbolic_chart_zt(WORD_V, 31, MOD_V)
    assert ok_v and len(Bs_v[-1]) == 513

    # Sharpness/minimality of EVERY prime power exponent in MOD_V = 543632509980
    for p_div in (2, 3, 5, 7, 17, 29, 31, 37, 109):
        ok_sub, _ = verify_symbolic_chart_zt(WORD_V, 31, MOD_V // p_div)
        assert not ok_sub, f"MOD_V // {p_div} unexpectedly formed a Z[T] chart!"

    # Real 25-step unused-label greedy replay of 2/31 (V + W + W + W[:2])
    t0 = time.time()
    rows_31, labs_31, m_31, _, bits_31 = simulate_unused_greedy(2, 31, 25, 5, 7)
    assert rows_31 == WORD_V + WORD_W + WORD_W + WORD_W[:2]
    assert labs_31[:3] == [19, 89, 1545]
    assert bits_31[8] == 1152 and bits_31[8] == Bs_v[-1][0].bit_length()
    assert bits_31[15] == 147288 and bits_31[22] == 18852642 and bits_31[24] == 75410564
    assert m_31 == 1
    print(f"  -> §2 2/31 PASS (deg-512 Z[T] chart, sharp 9-prime modulus, 25-step replay to 75,410,564 bits in {time.time()-t0:.2f}s).", flush=True)


def eval_projective_mod(b_fresh, steps_rD, mod_q):
    """
    Independent from-scratch A/J projective modular transport.
    Extracts q-supported factor s_part of D via modular-exponentiation radical saturation
    gcd(D, g0^(D.bit_length()) mod D) when 1 < g0 = gcd(D, q) < D.
    """
    if mod_q == 1:
        return 0
    work_mod = mod_q
    triples = []
    for r_val, div_val in steps_rD:
        if div_val == 1:
            triples.append((r_val, 1, 1))
        else:
            g0 = gcd(div_val, mod_q)
            if g0 == 1:
                triples.append((r_val, 1, div_val))
            elif g0 == div_val:
                work_mod *= div_val
                triples.append((r_val, div_val, 1))
            else:
                s_part = gcd(div_val, pow(g0, div_val.bit_length(), div_val))
                u_part = div_val // s_part
                work_mod *= s_part
                triples.append((r_val, s_part, u_part))

    num_a = b_fresh % work_mod
    den_j = 1
    for r_val, s_part, u_part in triples:
        if s_part == 1:
            num_a = (num_a * (num_a + r_val * den_j)) % work_mod
        else:
            work_mod //= s_part
            prod_val = num_a * (num_a + r_val * den_j)
            assert prod_val % s_part == 0
            num_a = (prod_val // s_part) % work_mod
        den_j = (den_j * den_j * u_part) % work_mod
    return (num_a * pow(den_j, -1, mod_q)) % mod_q


def audit_sec2_5311_denominators():
    print("[3/5] Auditing §2 exhaustive 5,311 admissible fractions (2 <= b < 142, 7 \\nmid b) from scratch...", flush=True)
    t0 = time.time()
    terminators = []
    nonterminators = []
    unit_terminators = []
    max_head_bits = 0

    for b0 in range(2, 142):
        if b0 % 7 == 0:
            continue
        for m0 in range(1, b0):
            if gcd(m0, b0) != 1:
                continue
            used = set()
            max_used = 0
            m, b = m0, b0
            step = 0
            done = False
            while b <= m * max(7, max_used):
                yc = (b + m - 1) // m
                N = yc + ((5 - yc) % 7)
                while N in used:
                    N += 7
                r = m * N - b
                step += 1
                if r == 0:
                    done = True
                    break
                g = gcd(r, b * N)
                m, b = r // g, (b * N) // g
                assert N > max_used
                used.add(N)
                max_used = N

            if done:
                terminators.append((step, m0, b0))
                if m0 == 1:
                    unit_terminators.append((step, b0))
                continue

            b_fresh = b
            exact_b = b  # cross-check modular transport while bit_length <= 2048
            steps_rD = []
            while True:
                assert step < 1000, f"Guard exceeded on {m0}/{b0}"
                if m.bit_length() > max_head_bits:
                    max_head_bits = m.bit_length()
                if m == 1:
                    res_q = eval_projective_mod(b_fresh, steps_rD, MOD_Q)
                    if exact_b is not None:
                        assert res_q == exact_b % MOD_Q
                    if in_entry_E(res_q):
                        first_c = step if res_q == CENTER_Z else step + 7
                        nonterminators.append((m0, b0, step, res_q, first_c))
                        break
                res_7m = eval_projective_mod(b_fresh, steps_rD, 7 * m)
                if exact_b is not None:
                    assert res_7m == exact_b % (7 * m)
                r = (5 * m - res_7m) % (7 * m)
                if r == 0:
                    assert m == 1
                    terminators.append((step + 1, m0, b0))
                    if m0 == 1:
                        unit_terminators.append((step + 1, b0))
                    break
                res_r = eval_projective_mod(b_fresh, steps_rD, r)
                if exact_b is not None:
                    assert res_r == exact_b % r
                g = gcd(r, res_r * res_r)
                if exact_b is not None:
                    if exact_b.bit_length() <= 2048:
                        N_ex = (exact_b + r) // m
                        assert N_ex % 7 == 5 and N_ex > max_used
                        assert gcd(r, exact_b * N_ex) == g
                        exact_b = (exact_b * N_ex) // g
                    else:
                        exact_b = None
                steps_rD.append((r, m * g))
                m = r // g
                step += 1

    assert len(terminators) + len(nonterminators) == 5311
    assert len(terminators) == 5292 and len(nonterminators) == 19
    assert len(unit_terminators) == 120
    assert max(terminators) == (538, 106, 107)
    assert max(unit_terminators) == (30, 83) and unit_terminators[0] == (27, 2)
    assert sum(1 for _, _, b in terminators if b < 31) == 241
    assert sum(1 for _, b, *_ in nonterminators if b < 31) == 0
    assert [row for row in nonterminators if row[1] == 31] == [(2, 31, 9, 9620, 9)]
    assert nonterminators == EXPECTED_19_NONTERMINATORS
    assert max_head_bits == 1293
    print(f"  -> §2 5,311-fraction audit PASS in {time.time()-t0:.2f}s (5292 term, 19 enter C, max_head_bits={max_head_bits}).", flush=True)


def audit_sec3_sec4_pullback_and_conjugacy():
    print("[4/5] Auditing §3 eq. (4), local multiplicities, L2 dilation, no-global-stopping, and §4 conjugacy/Pauzner...", flush=True)

    # 1. Exact local multiplicities formula + Hensel digit lifting vs eq. (4) on m=7 -> C
    def local_mult(m, r, g, y, M, a, d, p):
        s = p_val(g * M, p)
        vd = p_val(d, p)
        L_exp = max(s, vd)
        if L_exp == 0:
            return 1
        closed_count = None
        if s == 0:
            closed_count = 1
        elif m % p == 0:
            assert r % p != 0
            closed_count = 1
        elif p != 2:
            ps = p ** s
            delta = (r * r + 4 * m * g * y) % ps
            if delta == 0:
                closed_count = p ** (s // 2)
            else:
                v = p_val(delta, p)
                if v % 2 == 1:
                    closed_count = 0
                else:
                    t = v // 2
                    u = (delta // (p ** v)) % p
                    is_sq = pow(u, (p - 1) // 2, p) == 1
                    closed_count = (2 * (p ** t)) if is_sq else 0

        if s == 0:
            roots = [0]
        else:
            roots = [z for z in range(p) if (m * z * z - r * z - g * y) % p == 0]
            for i in range(1, s):
                pi = p ** i
                roots = [
                    z + t * pi
                    for z in roots
                    for t in range(p)
                    if (((m * z * z - r * z - g * y) // pi) + (2 * m * z - r) * t) % p == 0
                ]
        if closed_count is not None:
            assert len(roots) == closed_count
        if L_exp > s:
            ps = p ** s
            roots = [z + k * ps for z in roots for k in range(p ** (L_exp - s))]
        if vd > 0:
            pvd = p ** vd
            roots = [z for z in roots if (z - a) % pvd == 0]
        return len(roots)

    counts_7 = {}
    for g in range(1, 49):
        if g % 7 == 0:
            continue
        L = lcm(7, g * MOD_Q)
        tmp = L
        primes = []
        dp = 2
        while dp * dp <= tmp:
            if tmp % dp == 0:
                primes.append(dp)
                while tmp % dp == 0:
                    tmp //= dp
            dp += 1 if dp == 2 else 2
        if tmp > 1:
            primes.append(tmp)
        cnt = 1
        for p in primes:
            cnt *= local_mult(7, g, g, CENTER_Z, MOD_Q, 5, 7, p)
        if cnt:
            counts_7[g] = cnt
    assert counts_7 == {1: 24, 10: 60, 18: 48, 19: 24, 37: 444, 45: 120, 46: 24}

    # Direct forward-backward bijection check of eq. (4) on (a,d)=(5,7), target (3, 2 mod 21), pred m=2
    a_t, d_t, n_t, y_t, M_t, m_t = 5, 7, 3, 2, 21, 2
    pb_classes = []
    span_mod = 1
    for g in range(1, (d_t * m_t - 1) // n_t + 1):
        r = g * n_t
        if gcd(r, m_t) == 1 and gcd(g, d_t) == 1 and gcd(m_t * a_t - r, d_t) == 1:
            L = lcm(d_t, g * M_t)
            span_mod = lcm(span_mod, m_t * L)
            for N in range(L):
                if N % d_t == a_t and (m_t * N * N - r * N - g * y_t) % (g * M_t) == 0:
                    pb_classes.append(((m_t * N - r) % (m_t * L), m_t * L, g))
    for bv in range(d_t * m_t + 1, d_t * m_t + 2 * span_mod + 1):
        if gcd(bv, m_t * d_t) != 1:
            continue
        yc = (bv + m_t - 1) // m_t
        Nf = yc + ((a_t - yc) % d_t)
        rf = m_t * Nf - bv
        gf = gcd(rf, bv * Nf)
        hits = (rf // gf == n_t) and (((bv * Nf) // gf) % M_t == y_t)
        matched = [g for bc, mc, g in pb_classes if bv % mc == bc]
        assert (matched == [gf]) if hits else (matched == [])

    # 2. §3 L2 inheritance via common coefficient denominator Taylor dilation
    def qpoly_mul(p1, p2):
        res = [Fraction(0)] * (len(p1) + len(p2) - 1)
        for i, c1 in enumerate(p1):
            for j, c2 in enumerate(p2):
                res[i + j] += c1 * c2
        return res

    def qpoly_dilate(poly, r0, D):
        res = [Fraction(0)]
        base = [Fraction(r0), Fraction(D)]
        pw = [Fraction(1)]
        for c in poly:
            while len(res) < len(pw):
                res.append(Fraction(0))
            for k, pk in enumerate(pw):
                res[k] += c * pk
            pw = qpoly_mul(pw, base)
        return res

    bq = [Fraction(142), Fraction(11655)]
    qpolys = [bq]
    for m, r, g in WORD_W:
        nq = [(bq[0] + r) / m] + [c / m for c in bq[1:]]
        bq = [c / g for c in qpoly_mul(bq, nq)]
        qpolys.extend([nq, bq])
    uq = [(bq[0] - CENTER_Z) / MOD_Q] + [c / MOD_Q for c in bq[1:]]
    qpolys.append(uq)
    common_D = 1
    for pl in qpolys:
        for c in pl:
            common_D = lcm(common_D, c.denominator)
    assert common_D == 1 << 21
    for r_rep in (0, 1, 5, common_D - 1):
        for pl in qpolys:
            assert all(c.denominator == 1 for c in qpoly_dilate(pl, r_rep, common_D))

    # 3. §3 No Global Stopping over all heads: 4-layer explicit increasing-head predecessor into C
    cur_n, cur_y, cur_M = 1, CENTER_Z, MOD_Q
    chain_heads = [cur_n]
    for _ in range(4):
        N0 = next(x for x in range(5, cur_M, 7) if gcd(x, cur_M) == 1)
        m_res = ((cur_y + cur_n * N0) * pow(N0 * N0, -1, cur_M)) % cur_M
        new_m = m_res
        while new_m <= max(10, max(chain_heads)):
            new_m += cur_M
        assert gcd(new_m, cur_n) == 1 and gcd(new_m * 5 - cur_n, 7) == 1
        N_lift = N0
        while new_m * N_lift - cur_n <= 7 * new_m:
            N_lift += cur_M
        cur_y = new_m * N_lift - cur_n
        cur_M = new_m * cur_M
        cur_n = new_m
        chain_heads.append(new_m)

    ms, bs = cur_n, cur_y
    seen_heads = [ms]
    for _ in range(4):
        assert bs > 7 * ms and not (ms == 1 and bs % MOD_Q == CENTER_Z)
        yc = (bs + ms - 1) // ms
        Nf = yc + ((5 - yc) % 7)
        rf = ms * Nf - bs
        gf = gcd(rf, bs * Nf)
        assert gf == 1
        ms, bs = rf // gf, (bs * Nf) // gf
        seen_heads.append(ms)
    assert seen_heads == list(reversed(chain_heads)) and ms == 1 and bs % MOD_Q == CENTER_Z

    # 4. §4 Common-factor conjugacy & full 6x7 Pauzner A(1, 6) switching table
    pau_rows = [
        (2, [3, 15, 7, 15, 3, 15, 1], [2, 4, 3, 4, 2, 4, 3]),
        (2, [1, 3, 1, 7, 1, 11, 7], [2, 4, 3, 4, 2, 4, 3]),
        (3, [2, 8, 8, 2, 8, 8, 2], [1, 2, 2, 1, 2, 2, 1]),
        (5, [4, 24, 24, 24, 24, 4, 7], [1, 2, 2, 2, 2, 1, 2]),
        (5, [7, 13, 4, 19, 14, 1, 4], [2, 2, 2, 2, 2, 1, 1]),
        (7, [0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1]),
    ]
    for p, c_list, d_list in pau_rows:
        assert trace_local_centers(1, 6, WORD_PAU, p, c_list[0], d_list[0]) == list(zip(c_list, d_list))

    def sim_scaled_ap(num, den, steps, a, d):
        g0 = gcd(num, den)
        m, b = num // g0, den // g0
        h = gcd(a, d)
        assert gcd(b // gcd(b, h), d // h) == 1
        used = set()
        labs = []
        for _ in range(steps):
            yc = (b + m - 1) // m
            N = yc + ((a - yc) % d)
            if N <= 0:
                N += d * ((-N) // d + 1)
            while N in used:
                N += d
            used.add(N)
            labs.append(N)
            nn, dd = m * N - b, b * N
            gg = gcd(nn, dd)
            m, b = nn // gg, dd // gg
        return labs

    b119_3 = sim_scaled_ap(1, 119, 12, 1, 3)
    b119_6 = sim_scaled_ap(1, 119, 12, 1, 6)
    b31_7 = sim_scaled_ap(2, 31, 10, 5, 7)
    assert b119_3 == b119_6
    for h_sc in (1, 2, 3, 4, 5, 6):
        assert sim_scaled_ap(1, 119 * h_sc, 12, h_sc, 3 * h_sc) == [h_sc * x for x in b119_3]
        assert sim_scaled_ap(1, 119 * h_sc, 12, h_sc, 6 * h_sc) == [h_sc * x for x in b119_6]
        assert sim_scaled_ap(2, 31 * h_sc, 10, 5 * h_sc, 7 * h_sc) == [h_sc * x for x in b31_7]

    # Also verify (2, 3) transient blocked head-1 example 19/20
    assert simulate_unused_greedy(19, 20, 10, 2, 3)[1] == [2, 5, 8, 11, 32, 353, 124256]
    print("  -> §3–§4 PASS (eq. (4), local multiplicities, L2 dilation, 4-layer unbounded heads, Pauzner 6x7 table, conjugacy).", flush=True)


def run_independent_outer_graph(a, d, H):
    depth_spec = ((2, 6), (3, 4), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1))
    active_p = [(p, k) for p, k in depth_spec if p <= H or d % p == 0]
    for p, k in active_p:
        assert k >= max(1, p_val(d, p))

    def ok_head(hv):
        return not ((a, d) == (2, 3) and hv == 1)

    trans_memo = {}

    def get_trans(clk, m):
        key = (clk, m)
        if key in trans_memo:
            return trans_memo[key]
        req_gcd = gcd(clk + 1, d)
        out = []
        for n in range(1, H + 1):
            if not ok_head(n) or gcd(n, d) != req_gcd or gcd(m, n) != 1:
                continue
            for g in range(1, (d * m - 1) // n + 1):
                if gcd(g, m) != 1 or gcd(g, d) != 1:
                    continue
                r = g * n
                if gcd(m * a - r, d) != 1 or (clk * (m * a - r) + a * m) % d != 0:
                    continue
                out.append((n, r, g))
        trans_memo[key] = out
        return out

    push_cache = {}

    def push_local(p, k, m, r, g, n, mask):
        key = (p, k, m, r, g, mask)
        if key in push_cache:
            return push_cache[key]
        pk = p ** k
        e = p_val(m * g, p)
        pe = p ** e
        lam = p_val(m * d, p)
        plam = p ** lam
        inv_u = pow((m * g) // pe, -1, pk)
        chk_unit_out = ((n * d) % p == 0)
        res_mask = 0
        for b_low in range(pk):
            if not ((mask >> b_low) & 1):
                continue
            for hi in range(pe):
                bv = b_low + hi * pk
                if lam > 0 and (bv % p == 0 or (bv - (m * a - r)) % plam != 0):
                    continue
                prod = bv * (bv + r)
                if prod % pe != 0:
                    continue
                fb = ((prod // pe) * inv_u) % pk
                if chk_unit_out and fb % p == 0:
                    continue
                res_mask |= (1 << fb)
        push_cache[key] = res_mask
        return res_mask

    full = tuple((1 << (p ** k)) - 1 for p, k in active_p)
    starts = [(1 % d, m, full) for m in range(1, H + 1) if gcd(m, d) == 1 and ok_head(m)]
    visited = set(starts)
    q = deque(starts)
    out_adj = defaultdict(list)
    in_adj = defaultdict(list)
    num_edges = 0

    while q:
        u = q.popleft()
        clk, m, masks = u
        for n, r, g in get_trans(clk, m):
            nmasks = []
            ok = True
            for idx, (p, k) in enumerate(active_p):
                nm = push_local(p, k, m, r, g, n, masks[idx])
                if nm == 0:
                    ok = False
                    break
                nmasks.append(nm)
            if ok:
                v = ((clk + 1) % d, n, tuple(nmasks))
                if v not in visited:
                    visited.add(v)
                    q.append(v)
                triple = (m, r, g)
                out_adj[u].append((v, triple))
                in_adj[v].append((u, triple))
                num_edges += 1

    total_v = len(visited)
    alive = set(visited)
    odeg = {u: len(out_adj[u]) for u in alive}
    sq = deque(u for u in alive if odeg[u] == 0)
    while sq:
        u = sq.popleft()
        alive.remove(u)
        for pred, _ in in_adj[u]:
            if pred in alive:
                odeg[pred] -= 1
                if odeg[pred] == 0:
                    sq.append(pred)
    live_v = len(alive)

    ideg = {u: sum(1 for pred, _ in in_adj[u] if pred in alive) for u in alive}
    rq = deque(u for u in alive if ideg[u] == 0)
    del_order = []
    while rq:
        u = rq.popleft()
        alive.remove(u)
        del_order.append(u)
        for succ, _ in out_adj[u]:
            if succ in alive:
                ideg[succ] -= 1
                if ideg[succ] == 0:
                    rq.append(succ)
    final_v = len(alive)

    # Exact longest path in deleted-source DAG prior to entering final core
    del_set = set(del_order)
    max_dag_steps = 0
    if del_order and alive:
        dp = {}
        for u in reversed(del_order):
            best = 0
            for succ, _ in out_adj[u]:
                if succ in alive:
                    best = max(best, 1)
                elif succ in del_set:
                    best = max(best, 1 + dp[succ])
            dp[u] = best
        max_dag_steps = max(dp.values())

    # If nonempty, verify all length-(L+1) edge blocks match rotations with first row repeated
    if alive:
        ref_word = {(1, 2): WORD_ODD_O, (1, 3): WORD_PAU, (5, 7): WORD_W}[(a, d)]
        L = len(ref_word)
        states = {(u, ()) for u in alive}
        for _ in range(L + 1):
            states = {
                (v, blk + (tr,))
                for u, blk in states
                for v, tr in out_adj[u]
                if v in alive
            }
        blocks = {blk for _, blk in states}
        expected_blocks = {(ref_word * 2)[i:i + L + 1] for i in range(L)}
        assert blocks == expected_blocks

    return total_v, num_edges, live_v, final_v, max_dag_steps


def audit_sec5_sec6_sec7_graphs_blocks_and_odd():
    print("[5/5] Auditing §5 Outer Graphs (all 15 cases), §6 Critical Block Theorem (prime powers), and §7 Odd word O...", flush=True)

    # 1. §5 All 15 Outer Graph cases + 156-row delay bound audit
    graph_table = [
        (1, 2, 16, 2378, 2635, 299, 112),
        (1, 3, 9, 261, 263, 74, 18),
        (2, 3, 18, 1894, 1949, 0, 0),
        (1, 4, 17, 5012, 5173, 0, 0),
        (3, 4, 17, 5499, 5743, 0, 0),
        (1, 5, 10, 661, 696, 0, 0),
        (2, 5, 10, 666, 680, 0, 0),
        (3, 5, 10, 412, 415, 0, 0),
        (4, 5, 10, 421, 417, 0, 0),
        (1, 7, 10, 1651, 1773, 0, 0),
        (2, 7, 10, 820, 853, 0, 0),
        (3, 7, 10, 1017, 1066, 0, 0),
        (4, 7, 10, 1058, 1093, 0, 0),
        (5, 7, 10, 1152, 1209, 270, 133),
        (6, 7, 10, 779, 806, 0, 0),
    ]
    for a, d, H, ev, ee, el, ef in graph_table:
        tv, te, tl, tf, max_dag = run_independent_outer_graph(a, d, H)
        assert (tv, te, tl, tf) == (ev, ee, el, ef)
        assert max_dag <= tl - tf
        if (a, d, H) == (5, 7, 10):
            # 6 + (270 - 133) + 6 + 7 = 156; actual DAG longest path is 12 <= 137 (giving 31 <= 156)
            assert 6 + (tl - tf) + 6 + 7 == 156 and max_dag == 12

    # 2. §6 Critical Block Theorem stress test across prime powers d = p^q in {4, 8, 9, 16}
    def find_passing_block(a, d):
        p = next(pr for pr in (2, 3, 5) if d % pr == 0)
        q = p_val(d, p)
        base_b = (-a) % d
        for k in range(2, 60):
            m, b = 1, base_b + k * d
            rows = []
            ok = True
            for step_i in range(d + 1):
                if m == 0 or b <= d * m or (step_i < d and p_val(m, p) > q):
                    ok = False
                    break
                yc = (b + m - 1) // m
                N = yc + ((a - yc) % d)
                r = m * N - b
                if r == 0:
                    ok = False
                    break
                g = gcd(r, (b % r) * (N % r))
                rows.append((m, r, g))
                m = r // g
                if step_i < d and b.bit_length() > 200000:
                    ok = False
                    break
                b = (b * N) // g
            if ok and len(rows) == d + 1:
                return rows[:d], (rows[d][0] * a - rows[d][1]) % d
        raise AssertionError(f"No real passing block found for ({a}, {d})")

    pass_cnt, fail_cnt = 0, 0
    for p, q, a in [(2, 2, 1), (2, 2, 3), (2, 3, 1), (2, 3, 5), (2, 4, 3), (3, 2, 1), (3, 2, 2)]:
        d = p ** q
        blk, tgt = find_passing_block(a, d)
        for word, target_res in [(blk, tgt), (blk, (tgt + p ** (q - 1)) % d)]:
            z = (word[0][0] * a - word[0][1]) % d
            h = q
            cbt_ok = True
            for idx, (mc, rc, gc) in enumerate(word):
                j = idx + 1
                t_prev = q if j == 1 else min(q, p_val(j - 1, p))
                tj = min(q, p_val(j, p))
                assert h == 2 * q - t_prev and h >= q + tj
                lam = q + tj
                if (z + rc - mc * a) % (p ** lam) != 0 or z % p == 0:
                    cbt_ok = False
                    break
                ei = p_val(mc * gc, p)
                wi = p_val(2 * z + rc, p) if (2 * z + rc) != 0 else 10 ** 9
                assert ei == tj and min(wi, q) == t_prev
                h_nxt = h + min(h, wi) - ei
                u = (mc * gc) // (p ** ei)
                z = (((z * (z + rc)) // (p ** ei)) * pow(u, -1, p ** h_nxt)) % (p ** h_nxt)
                h = h_nxt
            if cbt_ok:
                assert h == q
                if (z - target_res) % d != 0:
                    cbt_ok = False

            tot_e = sum(p_val(mc * gc, p) for mc, _, gc in word)
            total_lifts = p ** (tot_e + 1)
            p_in = p ** (q + tot_e + 1)
            z_base = (word[0][0] * a - word[0][1]) % d
            lift_passes = 0
            for kl in range(total_lifts):
                zb = z_base + kl * d
                cm = p_in
                ok_l = True
                for mc, rc, gc in word:
                    lam = p_val(mc * d, p)
                    if (zb + rc - mc * a) % (p ** lam) != 0 or zb % p == 0:
                        ok_l = False
                        break
                    ei = p_val(mc * gc, p)
                    num = zb * (zb + rc)
                    if num % (p ** ei) != 0:
                        ok_l = False
                        break
                    cm //= (p ** ei)
                    u = (mc * gc) // (p ** ei)
                    zb = ((num // (p ** ei)) * pow(u, -1, cm)) % cm
                if ok_l and (zb - target_res) % d == 0:
                    lift_passes += 1
            assert (lift_passes == total_lifts) if cbt_ok else (lift_passes == 0)
            if cbt_ok:
                pass_cnt += 1
            else:
                fail_cnt += 1
    assert pass_cnt == 7 and fail_cnt == 7

    # 3. §7 Order-2 dyadic boundary (7, 12, 17, 12) at p=2 and p=3
    boundary_word = ((7, 12, 1), (12, 17, 1), (17, 12, 1), (12, 7, 1))
    assert (5 * pow(7, -1, 8)) % 8 == (4 - 17) % 8 == 3
    assert (5 * pow(17, -1, 8)) % 8 == (4 - 7) % 8 == 5
    out_odds_mod64 = set()
    for b2 in range(1, 1 << 10, 2):
        cur, cm = b2, 1 << 10
        for m, r, g in boundary_word:
            lam = p_val(m * 2, 2)
            assert (cur + r - m) % (1 << lam) == 0 and cur % 2 == 1
            e = p_val(m * g, 2)
            cur = (((cur * (cur + r)) >> e) * pow((m * g) >> e, -1, cm >> e)) % (cm >> e)
            cm >>= e
        assert cm == 64 and cur % 2 == 1
        out_odds_mod64.add(cur)
    assert len(out_odds_mod64) == 32  # onto ALL odds!

    for laps, k_pairs in [(1, 2), (2, 4)]:
        M3 = 3 ** (2 * laps + 1)
        surv3 = 0
        for b3 in range(M3):
            cur, cm, ok = b3, M3, True
            for m, r, g in boundary_word * laps:
                lam = p_val(m * 2, 3)
                if lam > 0 and ((cur + r - m) % (3 ** lam) != 0 or cur % 3 == 0):
                    ok = False
                    break
                e = p_val(m * g, 3)
                num = cur * (cur + r)
                if num % (3 ** e) != 0:
                    ok = False
                    break
                cm //= (3 ** e)
                cur = ((num // (3 ** e)) * pow((m * g) // (3 ** e), -1, cm)) % cm
            if ok:
                surv3 += 1
        assert surv3 * (3 ** k_pairs) == (2 ** k_pairs) * M3

    # 4. §7 Forced Odd Word O: local branches, exact (2/13)^k measure, and 16-step CRT realization
    for ph, exp_13 in [(0, [4, 11]), (4, [6, 9])]:
        roots13 = []
        for u in range(13):
            b, drv = u, 1
            for k in range(3):
                m, r, _ = WORD_ODD_O[(ph + k) % 8]
                drv = (drv * (2 * b + r)) % 13
                b = (b * (b + r) * pow(m, -1, 13)) % 13
            _, rl, _ = WORD_ODD_O[(ph + 3) % 8]
            if (b + rl) % 13 == 0:
                assert (drv * (2 * b + rl)) % 13 != 0  # zero critical roots at 13!
                roots13.append(u)
        assert roots13 == exp_13

    for k_blk in (1, 2, 3):
        M13 = 13 ** k_blk
        surv13 = 0
        for b0 in range(M13):
            cur, cm, ok = b0, M13, True
            for m, r, _ in (WORD_ODD_O * 2)[:4 * k_blk]:
                if m == 13:
                    if (cur + r) % 13 != 0 or cur % 13 == 0:
                        ok = False
                        break
                    cur = ((cur * (cur + r)) // 13) % (cm // 13)
                    cm //= 13
                else:
                    cur = (cur * (cur + r) * pow(m, -1, cm)) % cm
            if ok:
                surv13 += 1
        assert surv13 == (2 ** k_blk)  # exact fraction (2/13)^k!

    # Constructive Hensel/Banach periodic fixed point in Z_2 x Z_11 x Z_13 -> 16-step integer prefix
    def compose_qpoly(word):
        coeffs, den = [0, 1], 1
        for m, r, g in word:
            sh = list(coeffs)
            sh[0] += r * den
            coeffs = poly_mul_z(coeffs, sh)
            den = den * den * m * g
        return coeffs, den

    def hensel_pull(word, p, init_res, init_d, out_d, tgt_val, base_out=0):
        coeffs, den = compose_qpoly(word)
        ed = p_val(den, p)
        ud = den // (p ** ed)
        x, cin, cout = init_res, init_d, base_out
        while cout < out_d:
            mev = p ** (cout + 1 + ed)
            inv_u = pow(ud, -1, p ** (cout + 1))
            found = None
            for t in range(p):
                cand = x + t * (p ** cin)
                val = poly_eval_mod(coeffs, cand, mev)
                assert val % (p ** ed) == 0
                ov = ((val // (p ** ed)) * inv_u) % (p ** (cout + 1))
                if (ov - tgt_val) % (p ** (cout + 1)) == 0:
                    found = cand
                    break
            assert found is not None
            x, cin, cout = found, cin + 1, cout + 1
        return x, cin

    def push_padic_ball(word, z, h, p):
        for m, r, g in word:
            e = p_val(m * g, p)
            w = p_val(2 * z + r, p)
            hn = h + min(h, w) - e
            assert hn > 0
            u = (m * g) // (p ** e)
            z = (((z * (z + r)) // (p ** e)) * pow(u, -1, p ** hn)) % (p ** hn)
            h = hn
        return z, h

    z13, d13 = 0, 0
    for _ in range(4):
        z13, d13 = hensel_pull(WORD_ODD_O[4:8], 13, 6, 1, d13, z13, 0)
        z13, d13 = hensel_pull(WORD_ODD_O[0:4], 13, 4, 1, d13, z13, 0)

    rot2 = WORD_ODD_O[2:] + WORD_ODD_O[:2]
    z11_2, d11_2 = 0, 0
    for _ in range(7):
        z11_2, d11_2 = hensel_pull(rot2[4:8], 11, 1, 1, d11_2, z11_2, 0)
        z11_2, d11_2 = hensel_pull(rot2[0:4], 11, 4, 1, d11_2, z11_2, 0)
    z11, d11 = push_padic_ball(WORD_ODD_O[2:8], z11_2, d11_2, 11)

    pairs2 = [
        (WORD_ODD_O[1:3], 7, 4),
        (WORD_ODD_O[3:5], 7, 4),
        (WORD_ODD_O[5:7], 1, 3),
        ((WORD_ODD_O[7], WORD_ODD_O[0]), 1, 3),
    ]
    z2_1, d2_1 = 1, 1
    for _ in range(5):
        for sw, br, kin in reversed(pairs2):
            z2_1, d2_1 = hensel_pull(sw, 2, br, kin, d2_1, z2_1, 1)
    z2, d2 = push_padic_ball(WORD_ODD_O[1:8], z2_1, d2_1, 2)

    b_crt, mod_crt = 0, 1
    for rv, mv in [(z2, 1 << d2), (z11, 11 ** d11), (z13, 13 ** d13)]:
        k = ((rv - b_crt) * pow(mod_crt, -1, mv)) % mv
        b_crt += mod_crt * k
        mod_crt *= mv
    if b_crt <= 16:
        b_crt += mod_crt

    mc, bc = 8, b_crt
    obs_rows = []
    for _ in range(16):
        assert gcd(mc, bc) == 1 and bc % 2 == 1 and bc > 2 * mc
        yc = (bc + mc - 1) // mc
        N = yc if yc % 2 == 1 else yc + 1
        r = mc * N - bc
        g = gcd(r, (bc % r) * (N % r))
        obs_rows.append((mc, r, g))
        mc, bc = r // g, (bc * N) // g
    assert tuple(obs_rows) == WORD_ODD_O * 2
    print(f"  -> §5–§7 PASS (all 15 Outer Graphs, 14 prime-power CBT blocks, (7,12,17,12) boundary, O 16-step CRT witness).", flush=True)


if __name__ == "__main__":
    t_start = time.time()
    audit_sec1_entry_and_142()
    audit_sec2_chart_2_31()
    audit_sec2_5311_denominators()
    audit_sec3_sec4_pullback_and_conjugacy()
    audit_sec5_sec6_sec7_graphs_blocks_and_odd()
    print(f"[EXACT COMPUTATION] R8-RT-G INDEPENDENT AUDIT PASS ({time.time() - t_start:.2f}s)", flush=True)
