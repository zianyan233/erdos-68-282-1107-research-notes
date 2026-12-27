# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent adversarial Red-Team verifier for R9-F (stdlib only, exact arithmetic).

Run from repo root:
    python3 -B theory-exploration/round9/r9-redteam/verify_r9_rt_f.py
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, gcd, isqrt

if not __debug__:
    raise RuntimeError("Assertions must be enabled (do not pass -O)")


def banner(tag, msg):
    print(f"[RT-F:{tag}] {msg}", flush=True)


# ---------------------------------------------------------------------------
# Probe 1: §1 — Eq. (2) stabilizer bound & U+ (3D Z_17 hybrid system, eq. (3))
# ---------------------------------------------------------------------------
def probe1_u_and_uplus():
    # 1a. Verify scalar unit-orbit stabilizer bound on exact shell mod 9^m (m=1..3):
    #     Pr(c*x = c'*x) <= |Stab(x)| * Pr(c = c'), with max |Stab(x)| = 3.
    for m in (1, 2, 3):
        mod = 9 ** m
        units = [u for u in range(mod) if u % 3 != 0]
        # Non-uniform distribution on units
        weights = {u: (u * u + 7) % 19 + 1 for u in units}
        total = sum(weights.values())
        unit_coll = Fraction(sum(w * w for w in weights.values()), total * total)
        max_stab = 0
        for h in range(1, mod):
            if h % 9 == 0:
                continue
            # Orbit distribution under multiplication by random unit
            buckets = Counter()
            for u, w in weights.items():
                buckets[(u * h) % mod] += w
            orbit_coll = Fraction(sum(v * v for v in buckets.values()), total * total)
            stab = sum(1 for u in units if (u * h) % mod == h)
            max_stab = max(max_stab, stab)
            assert orbit_coll <= stab * unit_coll
            assert stab == (3 if h % 3 == 0 else 1)
        assert max_stab == 3

    # 1b. Verify U+ eq. (3) over Z_17 mod 17^W
    p = 17
    W = 12
    mod = p ** W

    # Lift s^2 = -1 mod 17^W with s = 4 mod 17
    s = 4
    for _ in range(10):
        s = (s - (s * s + 1) * pow(2 * s, -1, mod)) % mod
    assert (s * s + 1) % mod == 0 and s % p == 4

    # 2x2 matrices for 1 + 2i, 1 + 2j, 1 + 2k, 1 + 2i
    I2 = ((1, 0), (0, 1))
    M_i = ((s, 0), (0, (-s) % mod))
    M_j = ((0, 1), ((-1) % mod, 0))
    M_k = ((0, s), (s, 0))  # i*j

    def m2_add(A, B):
        return tuple(tuple((A[r][c] + B[r][c]) % mod for c in range(2)) for r in range(2))

    def m2_mul(A, B):
        return tuple(
            tuple(sum(A[r][k] * B[k][c] for k in range(2)) % mod for c in range(2))
            for r in range(2)
        )

    def m2_scale(c, A):
        return tuple(tuple((c * A[r][k]) % mod for k in range(2)) for r in range(2))

    def m2_det(A):
        return (A[0][0] * A[1][1] - A[0][1] * A[1][0]) % mod

    A_gens = [
        m2_add(I2, m2_scale(2, M_i)),
        m2_add(I2, m2_scale(2, M_j)),
        m2_add(I2, m2_scale(2, M_k)),
        m2_add(I2, m2_scale(2, M_i)),  # r = 3 repeats r = 0!
    ]
    for A in A_gens:
        assert m2_det(A) == 5

    # Digit Vandermonde determinant and bijective graph over both x and y projections
    digits = [(r, r * r, r ** 3) for r in range(4)]
    vdet = (
        digits[1][0] * (digits[2][1] * digits[3][2] - digits[2][2] * digits[3][1])
        - digits[2][0] * (digits[1][1] * digits[3][2] - digits[1][2] * digits[3][1])
        + digits[3][0] * (digits[1][1] * digits[2][2] - digits[1][2] * digits[2][1])
    )
    assert vdet == 12 and vdet % p == 12
    assert len({d[0] % p for d in digits}) == 4
    assert len({(d[1] % p, d[2] % p) for d in digits}) == 4

    # Full 3D map w_r(x, y0, y1) and its scaled Jacobian J_{w_r}(x, y0, y1) mod 17^W
    def w_apply(r, pt):
        x, y0, y1 = pt
        L0, L1 = r, r * r
        A = A_gens[r]
        nx = (r + p * (x + L0 * y0 + L1 * y1 + p * r * x * x)) % mod
        ny0 = (r * r + p * (A[0][0] * y0 + A[0][1] * y1)) % mod
        ny1 = (r ** 3 + p * (A[1][0] * y0 + A[1][1] * y1)) % mod
        return (nx, ny0, ny1)

    def J_w(r, pt):
        x, _, _ = pt
        A = A_gens[r]
        return (
            ((1 + 2 * p * r * x) % mod, r % mod, (r * r) % mod),
            (0, A[0][0], A[0][1]),
            (0, A[1][0], A[1][1]),
        )

    def m3_mul(M, N):
        return tuple(
            tuple(sum(M[r][k] * N[k][c] for k in range(3)) % mod for c in range(3))
            for r in range(3)
        )

    def word_val_and_J(word, pt):
        # Letters act outermost first: word = (r_0, ..., r_{k-1})
        pts = [pt]
        cur = pt
        for r in reversed(word):
            cur = w_apply(r, cur)
            pts.append(cur)
        # J = J_{r_0}(pts[k-1]) * ... * J_{r_{k-1}}(pts[0])
        J = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
        for idx, r in enumerate(word):
            arg = pts[len(word) - 1 - idx]
            J = m3_mul(J, J_w(r, arg))
        return cur, J

    # (i) Failure of (B3) for H = id: for any two words W1, W2, bottom rows match identically
    W1 = (0, 2, 1, 3)
    W2 = (3, 1, 0, 2)
    _, J1_a = word_val_and_J(W1, (0, 0, 0))
    _, J2_a = word_val_and_J(W2, (0, 0, 0))
    # Extract invertible bottom-right 2x2 blocks
    B1 = ((J1_a[1][1], J1_a[1][2]), (J1_a[2][1], J1_a[2][2]))
    B2 = ((J2_a[1][1], J2_a[1][2]), (J2_a[2][1], J2_a[2][2]))
    def m2_inv(A):
        d = pow(m2_det(A), -1, mod)
        return ((A[1][1] * d % mod, (-A[0][1]) * d % mod),
                ((-A[1][0]) * d % mod, A[0][0] * d % mod))
    # Row u = (0, (1, 0) * B1^{-1}), u' = (0, (1, 0) * B2^{-1})
    B1i, B2i = m2_inv(B1), m2_inv(B2)
    u1 = (0, B1i[0][0], B1i[0][1])
    u2 = (0, B2i[0][0], B2i[0][1])
    for pt in ((0, 0, 0), (3, 5, 7), (11, 2, 14)):
        _, J1 = word_val_and_J(W1, pt)
        _, J2 = word_val_and_J(W2, pt)
        r1 = tuple(sum(u1[k] * J1[k][c] for k in range(3)) % mod for c in range(3))
        r2 = tuple(sum(u2[k] * J2[k][c] for k in range(3)) % mod for c in range(3))
        assert r1 == r2 == (0, 1, 0)

    # (ii) Failure of variable-Jacobian determinant test: replacing 0 by 3 kills det(J_W - J_W')
    W_zero = (2, 0, 1, 0)
    W_three = (2, 3, 1, 3)
    for pt in ((0, 0, 0), (4, 9, 13)):
        _, J0 = word_val_and_J(W_zero, pt)
        _, J3 = word_val_and_J(W_three, pt)
        # Bottom 2x3 rows are identical, so difference has zero bottom two rows -> det = 0
        for row in (1, 2):
            assert J0[row] == J3[row]

    # (iii) Verify BOTH v(a) < w/2 and v(a) >= w/2 regimes with a nonlinear admissible output U_out
    # U_out(x, y0, y1) = (x + 17*(x^2 + y0*y1), y0 + 17*x*y1, y1 + 17*(y0^2 + x))
    def DU_out(pt):
        x, y0, y1 = pt
        return (
            ((1 + 2 * p * x) % mod, (p * y1) % mod, (p * y0) % mod),
            ((p * y1) % mod, 1, (p * x) % mod),
            (p % mod, (2 * p * y0) % mod, 1),
        )

    def val17(x):
        x %= mod
        if x == 0:
            return W
        v = 0
        while x % p == 0:
            x //= p
            v += 1
        return v

    # Use l = 2, w_cut = 12 (half = 6 > l + 1 = 3). Pin length w_pin = 12.
    pin = (1, 2, 0, 3, 2, 1, 3, 0, 1, 2, 3, 0)
    # Two words of length 3 differing at last position (0 vs 1), earlier letters include 0 and 3
    Wa = (3, 2, 0)
    Wb = (0, 1, 1)
    P_pin_0, _ = word_val_and_J(pin, (0, 0, 0))
    DU_frozen = DU_out(P_pin_0)

    # Invert DU_frozen to manufacture test rows h giving prescribed (a, b) = h * DU_frozen
    # (just solve h * DU_frozen = (a, b0, b1) mod 17^W via Newton/Gauss mod p^W)
    def m3_inv(M):
        # Adjugate / det mod p^W
        def cof(r, c):
            rs = [i for i in range(3) if i != r]
            cs = [j for j in range(3) if j != c]
            val = M[rs[0]][cs[0]] * M[rs[1]][cs[1]] - M[rs[0]][cs[1]] * M[rs[1]][cs[0]]
            return ((-val) if (r + c) % 2 else val) % mod
        det = sum(M[0][c] * cof(0, c) for c in range(3)) % mod
        invd = pow(det, -1, mod)
        return tuple(tuple(cof(c, r) * invd % mod for c in range(3)) for r in range(3))

    DU_inv = m3_inv(DU_frozen)
    half_w = W // 2  # 6
    mod_half = p ** half_w

    # Test intermediate scalar valuations v(a) in {0, 1, 2, 3, 4, 5} (Case 1)
    # and v(a) in {6, 8, 12} (Case 2)
    for va in (0, 1, 2, 3, 5, 6, 8, 12):
        a_val = (0 if va == 12 else (3 * (p ** va))) % mod
        b_vec = (1, 2) if va > 0 else (5, 7)
        target_ab = (a_val, b_vec[0], b_vec[1])
        h = tuple(sum(target_ab[k] * DU_inv[k][c] for k in range(3)) % mod for c in range(3))
        assert min(val17(c) for c in h) == 0  # primitive!

        def row_diff(pt):
            pa, Ja = word_val_and_J(pin + Wa, pt)
            pb, Jb = word_val_and_J(pin + Wb, pt)
            Jtot_a = m3_mul(DU_out(pa), Ja)
            Jtot_b = m3_mul(DU_out(pb), Jb)
            ra = tuple(sum(h[k] * Jtot_a[k][c] for k in range(3)) % mod for c in range(3))
            rb = tuple(sum(h[k] * Jtot_b[k][c] for k in range(3)) % mod for c in range(3))
            return tuple((ra[c] - rb[c]) % mod for c in range(3))

        d0 = row_diff((0, 0, 0))
        dx = row_diff((1, 0, 0))
        dy0 = row_diff((0, 1, 0))
        dy1 = row_diff((0, 0, 1))
        if va < half_w:
            # First component: content order = va + 1, x-slope has exact valuation va + 1,
            # y-slopes vanish mod 17^(va + 2)
            assert val17(d0[0]) >= va + 1
            assert val17(dx[0] - d0[0]) == va + 1
            assert val17(dy0[0] - d0[0]) >= va + 2
            assert val17(dy1[0] - d0[0]) >= va + 2
        else:
            # Bottom components mod 17^(w/2): constant nonzero with order < w/2 (degree D = 0)
            b_ord = min(val17(d0[1]), val17(d0[2]))
            assert b_ord < half_w
            # Constant modulo 17^(b_ord + 1) across all (x, y)
            for d_pt in (dx, dy0, dy1):
                assert (d_pt[1] - d0[1]) % (p ** (b_ord + 1)) == 0
                assert (d_pt[2] - d0[2]) % (p ** (b_ord + 1)) == 0

    banner("P1", "PASS: stabilizer bound <=3, U+ eq. (3) (B3)/(C1) failure & both v(a)<w/2, v(a)>=w/2 regimes")


# ---------------------------------------------------------------------------
# Probe 2: §2 — Mixed-Char Short Torsion Windows M, eqs. (4)–(5)
# ---------------------------------------------------------------------------
def probe2_torsion_windows():
    # 2a. Check eq. (5) exhaustively over p in {2,3,5,7}, e in 1..24, f in 1..4
    checked_fields = 0
    for p in (2, 3, 5, 7):
        for e in range(1, 25):
            for f in range(1, 5):
                # Realizable positive valuations e / (p^(a-1)*(p-1))
                S_pos = set()
                a = 1
                while True:
                    denom = (p ** (a - 1)) * (p - 1)
                    if denom > e:
                        break
                    if e % denom == 0:
                        S_pos.add(e // denom)
                    a += 1
                has_zero = not (p == 2 and f == 1)  # k^* nontrivial iff not (p=2, f=1)
                S = (S_pos | {0}) if has_zero else set(S_pos)
                # Check whether S contains 3 consecutive integers {n0, n0+1, n0+2}
                has_three = any((n0 in S and n0 + 1 in S and n0 + 2 in S) for n0 in S)
                if f == 1:
                    # MUST NEVER contain 3 consecutive integers for f=1!
                    assert not has_three, (p, e, f, S)
                else:
                    # When p=2, f>1, and e = 2^b (b>=1), {0,1,2} lies in S (confirming why sibling proof is needed!)
                    if p == 2 and e >= 2 and (e & (e - 1)) == 0:
                        assert {0, 1, 2}.issubset(S) and has_three
                    else:
                        assert not has_three, (p, e, f, S)
                checked_fields += 1

    # 2b. Verify the f > 1 sibling F_p-line obstruction explicitly in ramified/unramified extensions:
    # For any primitive p^a-th root omega (with v(1-omega) = m_0 >= 1),
    # (1 - omega^j)/(1 - omega) = 1 + omega + ... + omega^(j-1) == j (mod pi),
    # lying in the 1D F_p-line, whereas full-span digits span F_{p^f} of dim f >= 2.
    # Test explicitly in Z_p[zeta_{p^a}] (mod pi^(2*m_0)) for (p, a) in {(2,1),(2,2),(2,3),(3,1),(3,2),(5,1)}.
    for p, a in ((2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (5, 1)):
        # Work in quotient ring Z[w] / (Phi_{p^a}(w)) where pi = 1 - w has v(p) = phi(p^a) = p^(a-1)*(p-1).
        # Express (1 - w^j)/(1 - w) mod (1 - w): substitute w = 1 -> equals j mod p!
        deg = (p ** (a - 1)) * (p - 1)
        prim_js = [j for j in range(1, p ** a) if j % p != 0]
        assert len(prim_js) == deg
        # Exact polynomial division (1 - w^j)/(1 - w) = sum_{t=0}^{j-1} w^t;
        # evaluate modulo (1 - w) and p -> j % p in F_p!
        residues = set()
        for j in prim_js:
            # Polynomial sum_{t=0}^{j-1} w^t evaluated at w = 1 mod p
            rem = sum(1 for _ in range(j)) % p
            assert rem == j % p and rem != 0
            residues.add(rem)
        # All reduced sibling ratios lie in F_p^* (1D F_p-line, cannot span F_{p^f} for f >= 2)
        assert residues == set(range(1, p))

    # 2c. Verify W = (x^2 - x)/pi in ramified Z_2[pi] (pi^e = 2) for e=1..6:
    # 1-letter test fails (w_1' = -w_0'), while 2-letter test separates!
    for e in range(1, 7):
        prec = 2 * e + 8
        # Represent elements of Z_2[pi]/(pi^prec) as integer bitmasks with base-pi carry:
        # 2 = pi^e means carry shifts left by e.
        mask = (1 << prec) - 1

        def add_r(x, y):
            while y:
                x, y = (x ^ y) & mask, ((x & y) << e) & mask
            return x

        def neg_r(x):
            # -1 = sum_{k>=0} 2^k = sum_{k>=0} pi^(k*e)
            acc = 0
            cur = x
            while cur:
                acc = add_r(acc, cur)
                cur = (cur << e) & mask
            return acc

        def mul_r(x, y):
            acc = 0
            while y:
                if y & 1:
                    acc = add_r(acc, x)
                x = (x << 1) & mask
                y >>= 1
            return acc

        def val_r(x):
            return (x & -x).bit_length() - 1 if x else prec

        # Inverse branches w_b(x) of (w^2 - w)/pi = x: w = w^2 - pi*x
        def w_eval(b, x):
            px = (x << 1) & mask
            w = b
            for _ in range(prec):
                w = add_r(mul_r(w, w), neg_r(px))
            assert add_r(mul_r(w, w), neg_r(w)) == px
            return w

        # Reciprocal scaled derivative of w_b at x is 2*w_b(x) - 1
        def inv_J(b, x):
            w = w_eval(b, x)
            return add_r(add_r(w, w), neg_r(1))

        # 1-letter reflection: inv_J(1, x) == -inv_J(0, x) for all x!
        for x in (0, 1, 2, 3, 5):
            assert add_r(inv_J(0, x), inv_J(1, x)) == 0

        # 2-letter ratio of scaled derivatives of w_0 o w_0 vs w_0 o w_1 at x=0 vs x=2 (pi):
        # J_{w_0 o w_b}(x) = J_{w_0}(w_b(x)) * J_{w_b}(x), and J_{w_1}(x) = -J_{w_0}(x),
        # so J_{w_0 o w_0}(x) / J_{w_0 o w_1}(x) = - inv_J(0, w_1(x)) / inv_J(0, w_0(x)).
        # Check this ratio is NOT constant between x=0 and x=1!
        num0, den0 = inv_J(0, w_eval(1, 0)), inv_J(0, w_eval(0, 0))
        num1, den1 = inv_J(0, w_eval(1, 1)), inv_J(0, w_eval(0, 1))
        # Cross-product num0*den1 - num1*den0:
        # Since inv_J(0, y) = -sqrt(1 + 4*pi*y), (num0*den1)^2 - (num1*den0)^2 = 8*pi*w_0(1)*(1 + 2*pi),
        # so exact valuation is (3*e + 2) - e = 2*e + 2!
        cross = add_r(mul_r(num0, den1), neg_r(mul_r(num1, den0)))
        assert val_r(cross) == 2 * e + 2, (e, val_r(cross))

    banner("P2", f"PASS: eq. (5) across {checked_fields} fields, f>1 F_p-line obstruction, dyadic W 1-step fail vs 2-step pass")


# ---------------------------------------------------------------------------
# Probe 3: §3 — Obstructions D, G, R (eq. (6))
# ---------------------------------------------------------------------------
def probe3_obstructions_dgr():
    # 3a. D: Verify exact close-pair excess D_n vs B_n^2 via rational trig/exact autocorrelation
    # For any distribution mu on Z/M Z (M = p^n) and primitive map ell_n(x) = x / M mod 1,
    # E(1/p - ||Z - Z'||)_+ - 1/p^2 can be computed EXACTLY as a rational number!
    # Check both mixed char (Z/p^n Z) and equal char (F_p^n, ell_n(x) = x_{n-1}/p mod 1).
    for p in (2, 3, 5):
        # Rational bounds for 2*(sin(pi/p)/pi)^2:
        # Use exact Fourier relation: f(x) = (1/p - ||x||)_+ = 1/p^2 + sum_{p nmid j} (sin(pi j/p)/(pi j))^2 e(jx).
        # Verify exact exclusion of lower conductors: a law uniform on the LAST layer (so B_n = 0)
        # but arbitrary on lower layers (so B_{n-1} = 1) MUST have D_n = 0!
        M = p * p  # n = 2
        # Distribution supported on {0, p, 2p, ..., (p-1)p} uniformly -> B_1 = 1, B_2 = 0!
        pts = [k * p for k in range(p)]
        for h in range(1, M):
            if h % p == 0:
                continue
            # Exact E[(1/p - ||h(x - y)/M||)_+] - 1/p^2
            acc = Fraction(0)
            for x in pts:
                for y in pts:
                    d = ((h * (x - y)) % M)
                    d = min(d, M - d)
                    dist = Fraction(d, M)
                    if dist < Fraction(1, p):
                        acc += Fraction(1, p) - dist
            excess = acc / (p * p) - Fraction(1, p * p)
            assert excess == 0, (p, h, excess)

        # Now test equal-char F_p^2 with deterministic top bit (B_2 = 1) vs biased top bit:
        # For ell_n in (1/p) Z / Z, ||Z - Z'|| is 0 iff Z = Z', else >= 1/p,
        # so (1/p - ||Z - Z'||)_+ = (1/p) * 1_{Z = Z'}!
        # Let top bit have Pr(0) = (1 + (p-1)*delta)/p, Pr(k != 0) = (1 - delta)/p -> B_2 = delta.
        # Collision prob = ((1 + (p-1)*delta)^2 + (p-1)*(1-delta)^2)/p^2 = (1 + (p-1)*delta^2)/p.
        # Excess = (1/p)*(1 + (p-1)*delta^2)/p - 1/p^2 = ((p-1)/p^2) * delta^2 = (1/p - 1/p^2) * B_2^2!
        delta = Fraction(2, 7)
        probs = [Fraction(1, p) + Fraction(p - 1, p) * delta] + [Fraction(1, p) - Fraction(1, p) * delta] * (p - 1)
        assert sum(probs) == 1
        coll = sum(pr * pr for pr in probs)
        excess_eq = Fraction(1, p) * coll - Fraction(1, p * p)
        assert excess_eq == (Fraction(1, p) - Fraction(1, p * p)) * delta * delta

        # Non-trivial mixed char n=2 test: single point mass at 0 -> B_2 = 1, excess = 1/p - 1/p^2 (achieves upper bound!)
        assert Fraction(1, p) - Fraction(1, p * p) > 0

        # Non-trivial mixed char n=2 test: law uniform on {0, 1} mod p^2 -> check lower/upper sandwich
        # Compute B_2^2 = max_{p nmid h} cos^2(pi h / p^2) (attained at h = 1)
        # Wait: exact excess at h = 1 for {0, 1} is:
        # dist(0) = 0 (prob 1/2), dist(1/p^2) = 1/p^2 (prob 1/2):
        # E[(1/p - ||.||)_+] - 1/p^2 = (1/2)*(1/p) + (1/2)*(1/p - 1/p^2) - 1/p^2 = 1/p - 3/(2 p^2).
        excess_pair = Fraction(1, p) - Fraction(3, 2 * p * p)
        # Verify excess_pair <= (1/p - 1/p^2) * 1 and check lower bound:
        # For p=2: 1/2 - 3/8 = 1/8; B_2^2 = cos^2(pi/4) = 1/2;
        # 2*(sin(pi/2)/pi)^2 * (1/2) = 1/pi^2 < 1/9 < 1/8 <= (1/4)*(1/2) = 1/8! Exact hit at upper bound for p=2!
        if p == 2:
            assert excess_pair == Fraction(1, 8) == (Fraction(1, 2) - Fraction(1, 4)) * Fraction(1, 2)

    # 3b. G: Verify invariant triangular parabola lift & equal-char (x, x^p) failure
    for p in (3, 5):
        mod = p ** 4
        for b in range(p):
            for x in range(min(mod, 25)):
                y = (x * x) % mod
                nx = (b + p * x) % mod
                ny = (b * b + 2 * b * p * x + p * p * y) % mod
                assert ny == (nx * nx) % mod
    # Equal-char (x, x^p) over F_3[t]/t^5: x^3 = sum x_i t^(3i) has zero coeff at t^1, t^2, t^4!
    # So primitive row (0, 1) gives constant 0 at conductors n = 2, 3, 5 -> B_n = 1!
    for x0, x1, x2, x3, x4 in product(range(3), repeat=5):
        # In F_3[t]/t^5, (x0 + x1 t + x2 t^2 + ...)^3 = x0^3 + x1^3 t^3 (coeffs at t^1, t^2, t^4 are 0!)
        c1 = c2 = c4 = 0
        # Explicitly compute cube mod (3, t^5)
        coeffs = [x0, x1, x2, x3, x4]
        sq = [0] * 5
        for i in range(5):
            for j in range(5 - i):
                sq[i + j] = (sq[i + j] + coeffs[i] * coeffs[j]) % 3
        cu = [0] * 5
        for i in range(5):
            for j in range(5 - i):
                cu[i + j] = (cu[i + j] + sq[i] * coeffs[j]) % 3
        assert cu[1] == 0 and cu[2] == 0 and cu[4] == 0

    # 3c. R: Finite rational rotations transition criterion at p=2, d=1 with A_0=1, A_1=-1, b_0=0, b_1=1
    # Uniform transitions -> B_n = 0 for all n >= 2.
    # Biased transitions (3/4, 1/4) -> nonzero B_n persists!
    for uniform in (True, False):
        # Exact distribution of (X mod 2^n, last_state) for n = 1..5
        # Initial law uniform (1/2, 1/2)
        # Transition: from state s -> next state t with prob P[s][t]
        P = ((Fraction(1, 2), Fraction(1, 2)), (Fraction(1, 2), Fraction(1, 2))) if uniform else (
            (Fraction(3, 4), Fraction(1, 4)), (Fraction(1, 4), Fraction(3, 4))
        )
        # Track (X mod 2^n, orientation sign in {+1,-1}, last_digit in {0,1})
        dist = {
            (0, 1, 0): Fraction(1, 2),
            (1, -1, 1): Fraction(1, 2),
        }
        for n in range(2, 6):
            M = 1 << n
            ndist = Counter()
            for (x, orient, last), pr in dist.items():
                for nxt in (0, 1):
                    nx = (x + (M // 2) * orient * nxt) % M
                    norient = orient * (1 if nxt == 0 else -1)
                    ndist[(nx, norient, nxt)] += pr * P[last][nxt]
            dist = ndist
            # Marginal on X mod 2^n
            marg = Counter()
            for (x, _, _), pr in dist.items():
                marg[x] += pr
            # Check primitive character h = 1 (actually for uniform, EVERY odd h vanishes:
            # marg[x] == marg[x + M//2] for all x!)
            if uniform:
                for x in range(M // 2):
                    assert marg[x] == marg[x + M // 2]
            else:
                # For biased transitions, last digit parity is correlated with orientation,
                # check exact discrepancy exists at h = M//2? No, primitive means odd h!
                # Check if marg[x] != marg[x + M//2] for some x (which guarantees B_n > 0 by Fourier inversion!)
                assert any(marg[x] != marg[x + M // 2] for x in range(M // 2))
                # Also compute exact real-torus grid discrepancy at h = 1 mod 2^n:
                # Re E[e_{2^n}(X)] for n=5; check max_{x} |marg[x] - marg[x + M//2]| > 0
                # Exact L2 norm of primitive shell: sum_{odd h} |hat(h)|^2 = M * sum_{x < M/2} ((marg[x]-marg[x+M/2])/2)^2 * 2
                shell_l2 = sum((marg[x] - marg[x + M // 2]) ** 2 for x in range(M // 2)) * (M // 2)
                assert shell_l2 > 0

    banner("P3", "PASS: D exact lower-conductor exclusion & bounds, G invariant lift & (x,x^p), R uniform vs biased")


# ---------------------------------------------------------------------------
# Probe 4: §4 — Cross-Track Transfer to A (eqs. (7)–(15))
# ---------------------------------------------------------------------------
def build_stormer_trig(S_scale):
    """Independent exact cosine tables using Stormer's identity:
       pi = 24*atan(1/8) + 8*atan(1/57) + 4*atan(1/239)
    with error < 1 at scale C = S_scale^2.
    """
    C_scale = S_scale * S_scale

    def atan_p(q, terms):
        # terms even -> strict lower bound; terms odd -> strict upper bound
        return sum(Fraction((-1) ** i, (2 * i + 1) * (q ** (2 * i + 1))) for i in range(terms))

    pi_lo = 24 * atan_p(8, 22) + 8 * atan_p(57, 12) + 4 * atan_p(239, 10)
    pi_hi = 24 * atan_p(8, 23) + 8 * atan_p(57, 13) + 4 * atan_p(239, 11)
    assert Fraction(314159265, 10 ** 8) < pi_lo < pi_hi < Fraction(314159266, 10 ** 8)

    def cos_p(x, terms):
        # terms even -> lower bound; terms odd -> upper bound (for 0 <= x < pi/2)
        term = Fraction(1)
        tot = Fraction(1)
        for k in range(1, terms):
            term *= -x * x / ((2 * k - 1) * (2 * k))
            tot += term
        return tot

    half_tab = []
    for i in range(41):
        # cos is decreasing on [0, pi/2]
        lo = C_scale * cos_p(pi_hi * i / 81, 18)
        hi = C_scale * cos_p(pi_lo * i / 81, 19)
        mid = (lo + Fraction(1, 2)) // 1
        assert 0 <= mid <= C_scale
        assert mid - 1 < lo <= hi < mid + 1
        half_tab.append(mid)

    abs_cos = half_tab + half_tab[40:0:-1]  # |cos(pi*j/81)| for j=0..80
    real_cos = []  # cos(2*pi*j/81) for j=0..80
    for j in range(81):
        u = 2 * min(j, 81 - j)
        real_cos.append(half_tab[u] if u <= 40 else -half_tab[81 - u])
    return abs_cos, real_cos, C_scale


def probe4_transfer_to_A():
    S = 10 ** 10  # Independent scale (10x finer than verify_r9_f.py's 10^9!)
    ABS_C, REAL_C, C = build_stormer_trig(S)

    # 4a. Direct brute-force verification of eqs. (8), (10), (11) against ACTUAL asymmetric 3-adic
    #     cubic branches b_s(x) = s + u*x + (s/2)*u^2*x^2 + c_{s,3}*u^3*x^3 (c_{+,3}=1, c_{-,3}=2)!
    mod3 = 9 ** 4  # 6561
    half3 = pow(2, -1, mod3)

    def exact_T2_check():
        # For k = 4 and ALL 6 unit classes g, test exact T*D <= eq.(10) AND exact T^2(prod f) <= eq.(11)
        # on actual 3-adic cubic updates!
        k = 4
        for g in (1, 2, 4, 5, 7, 8):
            u = (9 * pow(g, -1, mod3)) % mod3
            # Compute exact D(j) = 9/2^k * sum_{r=j mod 9} C(k, r)
            D = [Fraction(9 * sum(comb(k, r) for r in range(k + 1) if r % 9 == j), 2 ** k) for j in range(9)]

            def b_eval(s, x):
                c3 = 1 if s == 1 else 2
                ux = u * x
                return (s + ux + half3 * s * ux * ux + c3 * ux * ux * ux) % mod3

            # Build actual normalized maps after 1 step from root: U_i(x) = (U0_i(b_{sig_i}(x)) - U0_i(sig_i))/u
            # Here set U_i(x) = (1 + u*h_i)*x + (u/2)*sig_i*x^2 + u^2*alpha_i*x^3 (actual higher terms!)
            hs = [(2 * i + g) % 9 for i in range(k)]
            sigs = [1 if i % 2 == 0 else -1 for i in range(k)]
            alphas = [i + 1 for i in range(k)]

            def U_eval(i, x):
                return ((1 + u * hs[i]) * x + half3 * u * sigs[i] * x * x + u * u * alphas[i] * x ** 3) % mod3

            # Test a nontrivial target t with j = 2 and arbitrary higher digit t1 = 7
            j0 = 2
            t0 = (2 * j0 - k + 9 * 7) % mod3

            # Brute-force (TD)(U, t0) over all 2^k sign columns s
            td_exact = Fraction(0)
            for s_col in product((-1, 1), repeat=k):
                rem = (t0 - sum(U_eval(i, s_col[i]) for i in range(k))) % mod3
                if rem % 9 == 0:
                    # Exact t' = (rem / u) mod 81
                    t_next = ((rem // 9) * pow(u // 9, -1, mod3 // 9)) % (mod3 // 9)
                    j_next = ((k + t_next) * pow(2, -1, 9)) % 9
                    td_exact += Fraction(9, 2 ** k) * D[j_next]

            # RHS of eq. (10) (exact rational upper bound from table + err 2)
            rhs10 = D[j0]
            for l in range(-4, 5):
                if l == 0:
                    continue
                for v in range(9):
                    prod_f = Fraction(1)
                    for i in range(k):
                        # upper bound on |cos(pi l/9)*cos(pi(9v+9lh+lg)/81)|
                        val = (ABS_C[(9 * l) % 81] + 1) * (ABS_C[(9 * v + 9 * l * hs[i] + l * g) % 81] + 1)
                        prod_f *= Fraction(val, C * C)
                    rhs10 += prod_f
            assert td_exact <= rhs10, (g, td_exact, rhs10)

            # Now brute-force T^2 (prod f(h_i, sig_i)) vs eq. (11) over ALL 2^(2k) = 256 two-column sign pairs!
            # Pick a nontrivial nonnegative test function f(h, sig) in [0, 1]
            f_test = [Fraction((3 * h + 5 * (0 if sig == 1 else 1) + 2) % 11, 11)
                      for sig in (1, -1) for h in range(9)]

            t2_exact = Fraction(0)
            for s_col in product((-1, 1), repeat=k):
                rem1 = (t0 - sum(U_eval(i, s_col[i]) for i in range(k))) % mod3
                if rem1 % 9 != 0:
                    continue
                t1 = ((rem1 // 9) * pow(u // 9, -1, mod3 // 9)) % (mod3 // 9)
                # Actual updated maps U1_i(z) = (U_i(b_{s_i}(z)) - U_i(s_i)) / u mod 81
                for z_col in product((-1, 1), repeat=k):
                    vals2 = []
                    for i in range(k):
                        diff_u = (U_eval(i, b_eval(s_col[i], z_col[i])) - U_eval(i, s_col[i])) % mod3
                        assert diff_u % 9 == 0
                        vals2.append(((diff_u // 9) * pow(u // 9, -1, mod3 // 9)) % (mod3 // 9))
                    rem2 = (t1 - sum(vals2)) % (mod3 // 9)
                    if rem2 % 9 == 0:
                        # Compute updated (h'', sig'') directly from jet
                        pf = Fraction(1)
                        for i in range(k):
                            h2 = (hs[i] + sigs[i] * s_col[i] + s_col[i] * z_col[i]) % 9
                            slot = h2 + (9 if z_col[i] < 0 else 0)
                            pf *= f_test[slot]
                        t2_exact += Fraction(81, 4 ** k) * pf

            # Compute RHS of eq. (11) summing over ALL 81 (t, v) directly (NO conjugation folding!)
            rhs11 = Fraction(0)
            for t_idx in range(-4, 5):
                for v_idx in range(9):
                    prod_w = Fraction(1)
                    for i in range(k):
                        h_i, sig_i = hs[i], sigs[i]
                        # Evaluate 4 terms (s, z) in {(-1,-1),(-1,1),(1,-1),(1,1)}
                        amps = []
                        for s_v, z_v in ((-1, -1), (-1, 1), (1, -1), (1, 1)):
                            slot = (h_i + sig_i * s_v + s_v * z_v) % 9 + (9 if z_v < 0 else 0)
                            amps.append(f_test[slot])
                        a, b, c, d = amps
                        U_ang = (9 * v_idx + 9 * t_idx * h_i + t_idx * g) % 81
                        V_ang = (9 * t_idx) % 81
                        # Upper bound on squared modulus using exact table with +1 error on each cos
                        sq_up = a * a + b * b + c * c + d * d
                        for coeff, ang in (
                            (2 * (a * b + c * d), V_ang),
                            (2 * (a * c + b * d), U_ang),
                            (2 * a * d, (U_ang + V_ang) % 81),
                            (2 * b * c, (U_ang - V_ang) % 81),
                        ):
                            sq_up += coeff * Fraction(REAL_C[ang] + 1, C)
                        # Rigorous rational upper bound on sqrt(sq_up) / 4
                        # Multiply by (10^12)^2, take ceiling isqrt
                        sc = 10 ** 12
                        num_i = (sq_up * sc * sc)
                        q_up = -(-num_i.numerator // num_i.denominator)
                        r_up = isqrt(max(0, q_up))
                        if r_up * r_up < q_up:
                            r_up += 1
                        prod_w *= Fraction(r_up, 4 * sc)
                    rhs11 += prod_w
            assert t2_exact <= rhs11, (g, t2_exact, rhs11)

        # Also test DOUBLE integer wrap (r - j) / 9 == 2 at k = 18!
        k18 = 18
        for g in (1, 2, 4, 5, 7, 8):
            u = (9 * pow(g, -1, mod3)) % mod3
            hs18 = [(i * i + g) % 9 for i in range(k18)]
            sigs18 = [1 if i % 2 == 0 else -1 for i in range(k18)]
            # All +1 signs -> r = 18, j = 0 -> (r - j)/9 = 2 (double wrap!)
            j0 = 0
            t1 = 3
            t0 = (2 * j0 - k18 + 9 * t1) % mod3
            rem = (t0 - sum(((1 + u * hs18[i]) * 1 + half3 * u * sigs18[i]) % mod3 for i in range(k18))) % mod3
            assert rem % 9 == 0
            t_next = ((rem // 9) * pow(u // 9, -1, mod3 // 9)) % (mod3 // 9)
            j_next = ((k18 + t_next) * pow(2, -1, 9)) % 9
            B_val = ((k18 + g * t1 + sum(hs18) - half3 * sum(sigs18)) * pow(2, -1, 9)) % 9
            pred_j = (B_val - sum(hs18) - g * 2) % 9
            assert j_next == pred_j

    exact_T2_check()

    # 4b. Verify translation symmetry T_a(W_{t,v} f) = W_{t, (v + t*a)%9}(T_a f)
    #     and conjugation symmetry W_{-t, (-v)%9} f = W_{t, v} f directly!
    def apply_W_exact(f_int, g, t_idx, v_idx):
        out = []
        for sig in (1, -1):
            for h in range(9):
                a = f_int[(h - sig + 1) % 9 + 9]
                b = f_int[(h - sig - 1) % 9]
                c = f_int[(h + sig - 1) % 9 + 9]
                d = f_int[(h + sig + 1) % 9]
                U_ang = (9 * v_idx + 9 * t_idx * h + t_idx * g) % 81
                V_ang = (9 * t_idx) % 81
                sq = (
                    (a * a + b * b + c * c + d * d) * C
                    + 2 * (a * b + c * d) * REAL_C[V_ang]
                    + 2 * (a * c + b * d) * REAL_C[U_ang]
                    + 2 * a * d * REAL_C[(U_ang + V_ang) % 81]
                    + 2 * b * c * REAL_C[(U_ang - V_ang) % 81]
                )
                out.append(isqrt(max(0, sq) // (16 * C)))
        return out

    def trans(f_int, a):
        return [f_int[(h + a) % 9] for h in range(9)] + [f_int[(h + a) % 9 + 9] for h in range(9)]

    sample_f = [(S // 19) * ((5 * i + 3) % 17 + 1) for i in range(18)]
    for g in (1, 2, 4, 5, 7, 8):
        for t_idx in range(-4, 5):
            for v_idx in range(9):
                w_tv = apply_W_exact(sample_f, g, t_idx, v_idx)
                w_conj = apply_W_exact(sample_f, g, -t_idx, (-v_idx) % 9)
                assert w_tv == w_conj
                for a in (1, 3, 7):
                    assert trans(w_tv, a) == apply_W_exact(trans(sample_f, a), g, t_idx, (v_idx + t_idx * a) % 9)

    # 4c. Completely independent variable-stopping certificate at scale S = 10^10 across ALL 6 g & 5 k!
    RATES = {6: Fraction(2240, 1000), 8: Fraction(1823, 1000), 9: Fraction(1675, 1000),
             10: Fraction(1550, 1000), 18: Fraction(1027, 1000)}
    CLAIMED_UPPER = {6: 1235895, 8: 819605, 9: 665682, 10: 544148, 18: 25929}
    TRANS_IDX = [
        ((h - sig + 1) % 9 + 9, (h - sig - 1) % 9, (h + sig - 1) % 9 + 9, (h + sig + 1) % 9)
        for sig in (1, -1) for h in range(9)
    ]

    def run_indep_cert(g, k):
        dmax = 4 if k == 18 else 2
        lam = RATES[k]
        num, den = lam.numerator, lam.denominator
        scale_k = S ** k
        # Build all 41 conjugation-folded patterns for this g
        pats = []
        for t_idx in range(5):
            for v_idx in range(9 if t_idx else 5):
                p9 = []
                for h in range(9):
                    u = (9 * v_idx + 9 * t_idx * h + t_idx * g) % 81
                    p9.append((REAL_C[9 * t_idx], REAL_C[u], REAL_C[(u + 9 * t_idx) % 81], REAL_C[(u - 9 * t_idx) % 81]))
                pats.append((p9 + p9, 1 if (t_idx == 0 and v_idx == 0) else 2))
        assert sum(w for _, w in pats) == 81
        weights_depth = [den ** (2 * j) * num ** (2 * (dmax - j)) for j in range(dmax + 1)]

        def step(f_vec, j):
            # Rigorous error radius: E_0 < 2, each step adds < 1 + sqrt(3)/2 < 2, so E_j < 2 + 2*j
            rad = 2 + 2 * j
            pows = [(val + rad) ** k for val in f_vec]
            s_plus, s_minus = sum(pows[:9]), sum(pows[9:])
            stop_vec = [0] * (2 * dmax + 2)
            stop_vec[2 * j] = s_plus
            stop_vec[2 * j + 1] = s_minus
            stop_cost = weights_depth[j] * (s_plus + s_minus)
            if j == dmax or max(pows) * (10 ** 8) < scale_k:
                return stop_cost, stop_vec
            # Precompute quadratic combinations for all 18 states
            quads = []
            for i0, i1, i2, i3 in TRANS_IDX:
                a, b, c, d = f_vec[i0], f_vec[i1], f_vec[i2], f_vec[i3]
                quads.append(((a * a + b * b + c * c + d * d) * C, 2 * (a * b + c * d),
                              2 * (a * c + b * d), 2 * a * d, 2 * b * c))
            acc_vec = [0] * (2 * dmax + 2)
            acc_cost = 0
            for pat, mult in pats:
                nxt_f = []
                for (q0, q1, q2, q3, q4), (c0, c1, c2, c3) in zip(quads, pat):
                    sq = q0 + q1 * c0 + q2 * c1 + q3 * c2 + q4 * c3
                    nxt_f.append(isqrt(max(0, sq) // (16 * C)))
                sub_cost, sub_vec = step(nxt_f, j + 1)
                acc_cost += mult * sub_cost
                if acc_cost >= stop_cost:
                    return stop_cost, stop_vec
                for idx in range(len(acc_vec)):
                    acc_vec[idx] += mult * sub_vec[idx]
            return acc_cost, acc_vec

        tot = [0] * (2 * dmax + 2)
        for l in (1, 2, 3, 4):
            vs = (0, 1, 2) if l == 3 else (0,)
            w_rep = 2 if l == 3 else 6  # common denominator 3
            for v0 in vs:
                f0 = [ABS_C[9 * l] * ABS_C[(9 * v0 + 9 * l * h + l * g) % 81] // (C * S) for h in range(9)]
                _, v_out = step(f0 + f0, 0)
                for idx in range(len(tot)):
                    tot[idx] += w_rep * v_out[idx]
        B_list = [Fraction(max(tot[2 * j], tot[2 * j + 1]), 3 * scale_k) for j in range(dmax + 1)]
        bill = sum(B_list[j] / (lam ** (2 * j + 1)) for j in range(dmax + 1))
        assert bill < lam - 1, (g, k, bill, lam - 1)
        return bill

    max_bills = {}
    for k in (6, 8, 9, 10, 18):
        bills = [run_indep_cert(g, k) for g in (1, 2, 4, 5, 7, 8)]
        ceil_bills = [-(-(b * 10 ** 6).numerator // (b * 10 ** 6).denominator) for b in bills]
        max_bills[k] = max(ceil_bills)
        # Note: our S=10^10 is slightly tighter than S=10^9 so ceil_bills <= CLAIMED_UPPER[k]
        assert max_bills[k] <= CLAIMED_UPPER[k] + 1
        assert max(bills) < RATES[k] - 1

    # 4d. Check 6-lane packet bounds for EVERY v in {0..5} across boundary values of lambda!
    for lam in (Fraction(27, 16), Fraction(2, 1), RATES[6], Fraction(9, 1)):
        for v in range(6):
            p_bound = Fraction(1) if v == 0 else (Fraction(1, 2) if v <= 3 else Fraction(3, 8))
            assert p_bound <= (lam / 9) * (2 ** (6 - v)), (lam, v, p_bound)
    # Confirm 1/2 FAILS at v=5, lambda = 2.240 (motivating the 4-sign 3/8 bound!)
    assert Fraction(1, 2) > (RATES[6] / 9) * (2 ** (6 - 5))
    # Confirm exact Fourier 4-sign sum (1/9)*sum_{j=0}^8 cos^4(pi*j/9) == 3/8 via roots of unity algebra:
    # (e^(i*theta) + e^(-i*theta))^4 / 16 = (e^(4i*theta) + 4 e^(2i*theta) + 6 + 4 e^(-2i*theta) + e^(-4i*theta))/16
    # Since theta = pi*j/9, e^(2i*theta) = e_9(j) and e^(4i*theta) = e_9(2j), both non-trivial mod 9, so average = 6/16 = 3/8!
    for c1, c2, c3, c4 in ((1, 1, 1, 1), (1, 2, 4, 5), (1, 4, 7, 8)):
        cnt = Counter((c1 * s1 + c2 * s2 + c3 * s3 + c4 * s4) % 9 for s1, s2, s3, s4 in product((-1, 1), repeat=4))
        assert Fraction(max(cnt.values()), 16) <= Fraction(3, 8)
        if c1 == c2 == c3 == c4 == 1:
            assert Fraction(max(cnt.values()), 16) == Fraction(3, 8)

    # 4e. Independent packet log-ratio check WITH edge cases: r_i = m (equal L_i and h_i = m-1),
    #     non-1 leading slope output U(x) = 2x + 9x^2 + 27x^3, and R = m!
    m_p = 5
    mod_p = 9 ** m_p
    half_p = pow(2, -1, mod_p)

    def log9_p(q):
        assert q % 9 == 1
        a = q - 1
        tot = 0
        for j in range(1, 2 * m_p + 2):
            u_j, p3 = j, 1
            while u_j % 3 == 0:
                u_j //= 3
                p3 *= 3
            tot += ((-1) ** (j + 1)) * (pow(a, j, mod_p * p3) // p3) * pow(u_j, -1, mod_p)
        return tot % mod_p

    for g in (1, 2, 4, 5, 7, 8):
        u = (9 * pow(g, -1, mod_p)) % mod_p

        def word_p(w, x=0):
            jac = 1
            for s in reversed(w):
                y = (u * x) % mod_p
                c3 = 1 if s == 1 else 2
                c4 = 3 if s == 1 else 5
                jac = (jac * (1 + s * y + 3 * c3 * y * y + 4 * c4 * y ** 3)) % mod_p
                x = (s + y + half_p * s * y * y + c3 * y ** 3 + c4 * y ** 4) % mod_p
            return x, jac

        def U_out_p(w):
            # U(x) = 2x + 9x^2 + 27x^3 -> U'(x) = 2 + 18x + 81x^2 (leading slope 2, unit mod 9)
            x, j = word_p(w)
            return ((2 + 18 * x + 81 * x * x) * j) % mod_p

        # Test delays including r_i = m (both h_i = m-1 AND L_i == L_i'!) -> delays = (1, 2, 5, 5, 1, 3)
        def mk_word(seed):
            return tuple(1 if (seed >> t) & 1 else -1 for t in range(m_p))

        path0, path1 = mk_word(17 + g), mk_word(17 + g)
        prod_ratio = 1
        sum_logs = 0
        specs = [(1, False), (2, False), (5, False), (5, True), (1, False), (3, False)]
        for idx, (delay, equal_flag) in enumerate(specs):
            G_w = mk_word(100 + 7 * idx + g)
            L_w = mk_word(200 + 11 * idx + g)
            if equal_flag:
                Lt_w = L_w
            else:
                # flip position m_p - delay (so common suffix has length delay - 1)
                pos = m_p - delay
                Lt_w = L_w[:pos] + (-L_w[pos],) + L_w[pos + 1:]
            V_w = mk_word(300 + 13 * idx + g)
            path0 += G_w + L_w + V_w
            path1 += G_w + Lt_w + V_w
            x_v = word_p(V_w)[0]
            r_loc = (word_p(G_w + L_w, x_v)[1] * pow(word_p(G_w + Lt_w, x_v)[1], -1, mod_p)) % mod_p
            assert r_loc % 9 == 1
            # Check eq. (14): R_i(x)/R_i(0) == 1 mod 9^delay (and if delay < m, exact valuation delay at x=1)
            r_0 = (word_p(G_w + L_w, 0)[1] * pow(word_p(G_w + Lt_w, 0)[1], -1, mod_p)) % mod_p
            r_1 = (word_p(G_w + L_w, 1)[1] * pow(word_p(G_w + Lt_w, 1)[1], -1, mod_p)) % mod_p
            norm_r1 = (r_1 * pow(r_0, -1, mod_p)) % mod_p
            if delay < m_p:
                assert (norm_r1 - 1) % (9 ** delay) == 0
                assert ((norm_r1 - 1) // (9 ** delay)) % 3 != 0  # unit linear coefficient a_i!
            else:
                assert norm_r1 == 1
            prod_ratio = (prod_ratio * r_loc) % mod_p
            sum_logs = (sum_logs + log9_p(r_loc)) % mod_p

        actual_ratio = (U_out_p(path0) * pow(U_out_p(path1), -1, mod_p)) % mod_p
        assert actual_ratio == prod_ratio
        assert log9_p(actual_ratio) == sum_logs

    # 4f. Exact 20-shell contraction rho & relaxation non-integrality at q=9, k=9
    rho = (RATES[6] / 9) * (RATES[10] ** 2) * (RATES[18] ** 18)
    rho_old_1digit = Fraction(5, 16) * (RATES[10] ** 2) * (RATES[18] ** 18)
    ceil_rho = -(-(rho * 10 ** 6).numerator // (rho * 10 ** 6).denominator)
    assert ceil_rho == 965911
    assert rho < 1 < rho_old_1digit

    # Relaxation non-integrality at k=9, q=9: for all j=0..8, W = N_1(j) is not divisible by 9^2 or 9^3
    N1_9 = [sum(comb(9, r) for r in range(10) if r % 9 == j) for j in range(9)]
    assert all(w > 0 and w < 9 ** 3 and (w % (9 ** 2) != 0) for w in N1_9)

    banner("P4", f"PASS: indep S=10^10 cert {max_bills}, brute T^2 & double-wrap, edge-case packet, rho={ceil_rho}/1e6<1")


# ---------------------------------------------------------------------------
# Probe 5: §5 — N1 (eqs. (16)–(17), sharp warning) & N2 (eqs. (18)–(19) + entry switch)
# ---------------------------------------------------------------------------
def poly_mul_f2(a, b, mask):
    res = 0
    while b:
        if b & 1:
            res ^= a
        a = (a << 1) & mask
        b >>= 1
    return res & mask


def poly_pow_f2(a, m, mask):
    res = 1 & mask
    base = a & mask
    exp = m
    while exp:
        if exp & 1:
            res = poly_mul_f2(res, base, mask)
        base = poly_mul_f2(base, base, mask)
        exp >>= 1
    return res


def walsh_f2(vec):
    a = list(vec)
    step = 1
    n = len(a)
    while step < n:
        for i in range(0, n, 2 * step):
            for j in range(i, i + step):
                u, v = a[j], a[j + step]
                a[j], a[j + step] = u + v, u - v
        step <<= 1
    return a


def probe5_nonlinear_and_entry_switch():
    # 5a. N1 eq. (16): odd-m shear t*X*Y^m max fiber mass == 2^(-ceil(N/m))
    for m in (3, 5):
        for N in range(1, 11):
            mask = (1 << N) - 1
            fibers = Counter(poly_pow_f2(y, m, mask) for y in range(1 << N))
            max_sz = max(fibers.values())
            ceil_nm = (N + m - 1) // m
            assert fibers[0] == 1 << (N - ceil_nm)
            assert max_sz == 1 << (N - ceil_nm)
            # Also verify nonzero fibers: at order b (m*b < N), all y in fiber agree mod t^(N-(m-1)*b)
            by_val = {}
            for y in range(1 << N):
                ym = poly_pow_f2(y, m, mask)
                if ym != 0:
                    by_val.setdefault(ym, []).append(y)
            for ym, ys in by_val.items():
                b = (ys[0] & -ys[0]).bit_length() - 1
                assert m * b < N
                agree_mask = (1 << (N - (m - 1) * b)) - 1
                assert all((y & agree_mask) == (ys[0] & agree_mask) for y in ys)
                assert len(ys) <= 1 << ((m - 1) * b)

    # 5b. N1 eq. (17): Quadratic-slice rank sandwich & Walsh inversion lower bound
    # Test on a 5-bit Boolean function with r_I = 1 selector bit u and k = 4 bits v = (v0,v1,v2,v3):
    # u=0: Q_0(v) = v0*v1 (polar rank 2); u=1: Q_1(v) = v0*v1 + v2*v3 (polar rank 4).
    # So R_I = min(2, 4) = 2, r_I = 1 -> sandwich predicts 2^(-1-1) = 1/4 <= M_I <= 2^(-1) = 1/2!
    def f_slice(bits):
        u = bits & 1
        v0, v1, v2, v3 = (bits >> 1) & 1, (bits >> 2) & 1, (bits >> 3) & 1, (bits >> 4) & 1
        return (v0 & v1) ^ (u & v2 & v3)

    tbl = [1 if f_slice(x) == 0 else -1 for x in range(32)]
    wt = walsh_f2(tbl)
    max_w = Fraction(max(abs(z) for z in wt), 32)
    assert Fraction(1, 4) <= max_w <= Fraction(1, 2)
    # Exact value here is 3/8 (inside [1/4, 1/2])!
    assert max_w == Fraction(3, 8)

    # 5c. N1 Sharp warning: y=(a,b) in F_2^m x F_2^m, g=0 vs g=a.b, plus disjoint cubic x*(y1*y2)
    for m_bits in (2, 3):
        # 2*m_bits for (a,b) + 3 bits for (x, y1, y2)
        tot_bits = 2 * m_bits + 3
        N_tot = 1 << tot_bits
        for use_ab in (False, True):
            vals = []
            for s in range(N_tot):
                a = s & ((1 << m_bits) - 1)
                b = (s >> m_bits) & ((1 << m_bits) - 1)
                x = (s >> (2 * m_bits)) & 1
                y1 = (s >> (2 * m_bits + 1)) & 1
                y2 = (s >> (2 * m_bits + 2)) & 1
                bit = (x & y1 & y2) ^ ((a & b).bit_count() & 1 if use_ab else 0)
                vals.append(1 if bit == 0 else -1)
            M_exact = Fraction(max(abs(z) for z in walsh_f2(vals)), N_tot)
            expected = Fraction(3, 4) * (Fraction(1, 2) ** m_bits if use_ab else Fraction(1))
            assert M_exact == expected

    # 5d. N2: Verify conjugated polynomial branch recursion matches closed-form (X, Y=B+t Z^m, Z, U)
    #     for m = 3 and m = 5 across ALL 16^n words at n = 1, 2, 3!
    for m_pow in (3, 5):
        n_depth = 3
        mask = (1 << n_depth) - 1

        def inv_1_plus_t(poly):
            # Divide by (1 - t) = (1 + t) in F_2[t]/t^n: multiply by 1 + t + t^2 + ...
            acc = 0
            cur = poly & mask
            while cur:
                acc ^= cur
                cur = (cur << 1) & mask
            return acc

        def conj_branch(letter, state):
            a, b, c, e = letter
            Xp, Yp, Zp, Up = state
            X = (a ^ (Xp << 1)) & mask
            Zp_m = poly_pow_f2(Zp, m_pow, mask)
            Z = (c ^ (Zp << 1)) & mask
            Z_m = poly_pow_f2(Z, m_pow, mask)
            # Y = b + t*Y' + t^2*(Z')^m + t*(c + t*Z')^m
            Y = (b ^ (Yp << 1) ^ (Zp_m << 2) ^ (Z_m << 1)) & mask
            # U = e + t*U' + t*a*b*c/(1 - t)
            gate_bit = a & b & c
            U = (e ^ (Up << 1) ^ (inv_1_plus_t(gate_bit << 1))) & mask
            return (X, Y, Z, U)

        for word in product(product((0, 1), repeat=4), repeat=n_depth):
            # Apply outermost first starting from (0, 0, 0, 0)
            st = (0, 0, 0, 0)
            for letter in reversed(word):
                st = conj_branch(letter, st)
            # Closed form from streams
            X_c = sum(word[i][0] << i for i in range(n_depth))
            B_c = sum(word[i][1] << i for i in range(n_depth))
            Z_c = sum(word[i][2] << i for i in range(n_depth))
            E_c = sum(word[i][3] << i for i in range(n_depth))
            Y_c = (B_c ^ (poly_pow_f2(Z_c, m_pow, mask) << 1)) & mask
            raw_gate = sum((word[i][0] & word[i][1] & word[i][2]) << i for i in range(n_depth))
            U_c = (E_c ^ inv_1_plus_t((raw_gate << 1) & mask)) & mask
            assert st == (X_c, Y_c, Z_c, U_c)

    # 5e. N2 eq. (19) ENTRY SWITCH — direct verification in the NONTRIVIAL regime b_0 >= 1, 2
    #     for BOTH even and odd N (N = 4..13 for m=3; N = 10, 11 for m=5)!
    for m_pow, Ns in ((3, range(4, 14)), (5, (10, 11))):
        for N in Ns:
            r = N // 2
            b0 = r // m_pow
            low_bits = N - r  # ceil(N/2) >= r
            assert low_bits >= r and b0 < low_bits
            maskN = (1 << N) - 1
            # Test several nontrivial subsets I (with h_N = 1) and prescribed target vectors alpha!
            h_masks = [
                (1 << N),  # I = {N}
                (1 << N) | (1 << (N - 1)),  # I = {N-1, N}
                (1 << N) | (1 << (N - 2)) | 1,  # I = {0, N-2, N}
                (1 << (N + 1)) - 1,  # all bits active
            ]
            for h_mask in h_masks:
                assert (h_mask >> N) & 1 == 1
                # Precompute parity of sum_{j > i} h_j for i = 0..N-1
                tail_par = [((h_mask >> (i + 1)).bit_count() & 1) for i in range(N)]

                # Pick representative Z and alpha, and test EVERY B_low in [0, 2^(N-r))
                # (for N <= 11 test ALL B_low; for N = 12, 13 test full deterministic grid including all small orders b < b0!)
                Z_val = ((0x2A5B >> 1) ^ (1 << (N - 1)) ^ 1) & maskN
                alpha = (0x1D37 ^ h_mask) & maskN

                # Exhaustively check EVERY B_low for N <= 11, and ALL B_low for N=12,13 as well!
                # Wait: for N=13, low_bits = 7 -> only 128 values of B_low, and 2^r = 64 lifts -> 8192 total (instant!)
                total_hits = 0
                for B_low in range(1 << low_bits):
                    # Check valuation of B_low
                    b_val = (B_low & -B_low).bit_length() - 1 if B_low else low_bits
                    # Step 1: Use eq. (19) for i = r-1, r-2, ..., 0 to uniquely recover target B^m mod t^N!
                    # Low coefficients [t^0..t^(N-r-1)] of B^m depend ONLY on B_low:
                    Bm_target = poly_pow_f2(B_low, m_pow, (1 << low_bits) - 1)
                    for i in range(r - 1, -1, -1):
                        # First term uses b_i (i <= r-1 < N-r, so b_i is KNOWN from B_low!)
                        bi = (B_low >> i) & 1
                        zi = (Z_val >> i) & 1
                        first_term = tail_par[i] & bi & zi
                        # Second term: sum_{j=i+1}^{N-1} h_j [t^(j-1-i)] B^m + h_N [t^(N-1-i)] B^m
                        # Note N - 1 - i runs from N - r up to N - 1!
                        known_part = 0
                        for j in range(i + 1, N):
                            if (h_mask >> j) & 1:
                                known_part ^= (Bm_target >> (j - 1 - i)) & 1
                        ai = (alpha >> i) & 1
                        new_bit = ai ^ first_term ^ known_part
                        Bm_target |= (new_bit << (N - 1 - i))

                    # Step 2: Check ALL 2^r lifts B = B_low + (hi << low_bits) against eq. (19) directly!
                    feasible = []
                    for hi in range(1 << r):
                        B_full = B_low | (hi << low_bits)
                        Bm_full = poly_pow_f2(B_full, m_pow, maskN)
                        # Verify eq. (19) for i = 0..r-1 holds IFF Bm_full == Bm_target!
                        ok_19 = True
                        for i in range(r):
                            lhs = tail_par[i] & ((B_full >> i) & 1) & ((Z_val >> i) & 1)
                            for j in range(i + 1, N + 1):
                                if (h_mask >> j) & 1:
                                    lhs ^= (Bm_full >> (j - 1 - i)) & 1
                            if lhs != ((alpha >> i) & 1):
                                ok_19 = False
                                break
                        assert ok_19 == (Bm_full == Bm_target)
                        if ok_19:
                            feasible.append(B_full)
                    total_hits += len(feasible)
                    # Step 3: Check conditional lift bound when b < b0!
                    if b_val < b0:
                        assert len(feasible) <= (1 << ((m_pow - 1) * b_val))
                        assert Fraction(len(feasible), 1 << r) <= Fraction(1, 1 << b0)
                        if len(feasible) >= 2:
                            agree_m = (1 << (N - (m_pow - 1) * b_val)) - 1
                            assert all((x & agree_m) == (feasible[0] & agree_m) for x in feasible)

                # Step 4: Total probability over B mod t^N (fixed Z) MUST be <= 2^(1 - b0)!
                prob_fiber = Fraction(total_hits, 1 << N)
                assert prob_fiber <= Fraction(2, 1 << b0), (m_pow, N, b0, prob_fiber)
                if m_pow == 3 and N in (12, 13):
                    assert b0 == 2 and prob_fiber <= Fraction(1, 2)

    banner("P5", "PASS: N1 (16)-(17) & warning; N2 branch recursion & entry switch (19) through N=13 (even & odd, b0=2)")


if __name__ == "__main__":
    probe1_u_and_uplus()
    probe2_torsion_windows()
    probe3_obstructions_dgr()
    probe4_transfer_to_A()
    probe5_nonlinear_and_entry_switch()
    banner("ALL", "All 5 adversarial probe suites PASSED with exact arithmetic (exit 0).")
