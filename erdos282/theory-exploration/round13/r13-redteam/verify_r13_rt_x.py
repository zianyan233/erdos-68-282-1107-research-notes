# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independent Red-Team verifier (R13-RT-X) for R13-X.

Standard library only; exact integer and Fraction arithmetic throughout
(no floating-point proof claims). Built independently from scratch.
"""

from collections import Counter
from fractions import Fraction
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("verify_r13_rt_x.py must run with assertions enabled")


# ---------------------------------------------------------------------------
# Independent exact arithmetic primitives
# ---------------------------------------------------------------------------

def is_perfect_square(n: int) -> bool:
    return n >= 0 and isqrt(n) ** 2 == n


def v_p(n: int, p: int) -> int:
    assert n != 0 and p >= 2
    n = abs(n)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def v_p_frac(q: Fraction, p: int) -> int:
    assert q != 0
    return v_p(q.numerator, p) - v_p(q.denominator, p)


def prime_factors(n: int) -> list[int]:
    assert n > 0
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out.append(n)
    return out


def is_squarefree(n: int) -> bool:
    if n <= 0:
        return False
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1 if d == 2 else 2
    return True


def ceil_div_sqrt(M: int, V: int) -> int:
    """Exact ceil(M / sqrt(V)) = least integer n >= 1 with n^2 * V >= M^2."""
    assert M > 0 and V > 0
    # Need n^2 >= M^2 / V, i.e. n^2 > (M^2 - 1) // V
    n = isqrt((M * M - 1) // V) + 1
    assert (n - 1) ** 2 * V < M * M <= n * n * V
    return n


def cleared_step(M: int, V: int, check_frac: bool = False) -> dict:
    """One exact cleared LCM greedy step from state (M, V) with R = V/M^2."""
    assert M > 0 and V > 0 and M * M > 49 * V
    n = ceil_div_sqrt(M, V)
    assert n >= 8
    g = gcd(M, n)
    t = n // g
    s = M // g
    M_next = M * t
    U = t * t * V - s * s
    assert gcd(t, s) == 1 and gcd(t, U) == 1
    assert M_next == g * s * t
    assert (U == 0) == (n * n * V == M * M)
    if U > 0:
        assert n <= M
        assert M * M < n * n * V
        assert (n - 1) ** 2 * V < M * M
        assert g * g * U < (2 * n - 1) * V
        assert n ** 3 * U < 4 * M_next * M_next
        if check_frac:
            R = Fraction(V, M * M)
            R_next = R - Fraction(1, n * n)
            assert Fraction(1, n * n) < R < Fraction(1, (n - 1) ** 2)
            assert R_next == Fraction(U, M_next * M_next)
    return {
        "M": M, "V": V, "n": n, "g": g, "t": t, "s": s,
        "M_next": M_next, "U": U,
    }


def run_orbit(D: int, V0: int, steps: int, check_frac_bits: int = 400) -> list[dict]:
    out = []
    M, V = D, V0
    for _ in range(steps):
        st = cleared_step(M, V, check_frac=(M.bit_length() < check_frac_bits))
        out.append(st)
        if st["U"] == 0:
            break
        M, V = st["M_next"], st["U"]
    return out


def exact_gap(st: dict) -> Fraction:
    """Rational H = g * sqrt(U / V) when [V] = [U] and U > 0."""
    V, U = st["V"], st["U"]
    assert U > 0 and is_perfect_square(V * U)
    return Fraction(st["g"] * isqrt(V * U), V)


def exact_C(st0: dict, st1: dict) -> Fraction:
    H = exact_gap(st0)
    n, m = st0["n"], st1["n"]
    return 2 * m - Fraction(2 * n * n, 1) / H + H


def exact_trace(st: dict) -> Fraction:
    return Fraction(2, 1) + Fraction(4 * st["s"] * st["s"], st["U"])


def chebyshev_trace(z: Fraction, k: int) -> Fraction:
    """Compute w^k + w^{-k} given z = w + w^{-1}."""
    assert k >= 0
    if k == 0:
        return Fraction(2, 1)
    a, b = Fraction(2, 1), z
    for _ in range(1, k):
        a, b = b, z * b - a
    return b


# ---------------------------------------------------------------------------
# Probe 1: §4.1-4.2 local divisor, moving same-class pigeonhole, fixed-menu
# ---------------------------------------------------------------------------

def probe1_local_divisor_and_margins():
    # 1a. Verify eqs. (3)-(5) across an independent scan of cells, including
    # prime-by-prime valuation checks at p=2 and ramified primes dividing V, U, Z.
    checked_triples = 0
    ramified_checks = 0
    for M in range(8, 220):
        V_max = min(80, (M * M - 1) // 49)
        for V in range(1, V_max + 1):
            st0 = cleared_step(M, V, check_frac=True)
            if st0["U"] == 0:
                continue
            st1 = cleared_step(st0["M_next"], st0["U"], check_frac=True)
            if st1["U"] == 0:
                continue
            checked_triples += 1
            n, m = st0["n"], st1["n"]
            g, s, t, U = st0["g"], st0["s"], st0["t"], st0["U"]
            g1, s1, Z = st1["g"], st1["s"], st1["U"]

            # Eq. (3): g < sqrt(2nV), s' > sqrt(m/2)*(1 - 1/m), J = gcd(st, s') >= s'/g
            assert g * g < 2 * n * V
            # Exact squared inequality for s' >= sqrt(m/2)*(1 - 1/m):
            # 2 * m * s'^2 >= (m - 1)^2
            assert 2 * m * s1 * s1 > (m - 1) ** 2
            J = gcd(s * t, s1)
            assert s1 % J == 0 and g % (s1 // J) == 0 and J * g >= s1

            # Eq. (4) rational identities:
            # (X - 1)^2 / X = (u + u^-1)^2 - 4 = 16 V (st)^2 / U^2
            # (Y - 1)^2 / Y = (u' + u'^-1) - 2 = 4 (s')^2 / Z
            tr0 = exact_trace(st0)
            tr1 = exact_trace(st1)
            qX = Fraction(16 * V * (s * t) ** 2, U * U)
            qY = Fraction(4 * s1 * s1, Z)
            assert tr0 * tr0 - 4 == qX
            assert tr1 - 2 == qY

            # Prime-by-prime check of eq. (5) valuation bounds (including p=2 and ramified primes):
            # For every prime p dividing J * U * Z * V * 2:
            #   max(0, min(v_p(qX)/2, v_p(qY)/2)) >= v_p(J) - v_p(U) - v_p(Z)/2
            # Use exact half-integers (multiply by 2):
            primes = set(prime_factors(2 * J * U * Z * V))
            for p in primes:
                ax = v_p_frac(qX, p)
                ay = v_p_frac(qY, p)
                # Whenever ax > 0, X is a unit and 2*v^*(X-1) = ax; else contribution >= 0
                lhs_twice = max(0, min(ax, ay))
                rhs_twice = 2 * v_p(J, p) - 2 * v_p(U, p) - v_p(Z, p)
                assert lhs_twice >= rhs_twice
                # Trace pole check: max(0, -v_p(tr0)) <= v_p(U) and max(0, -v_p(tr1)) <= v_p(Z)
                assert max(0, -v_p_frac(tr0, p)) <= v_p(U, p)
                assert max(0, -v_p_frac(tr1, p)) <= v_p(Z, p)
                if p != 2 and ((v_p(V, p) % 2) != (v_p(U, p) % 2)):
                    ramified_checks += 1

    # 1b. §4.1 moving same-class pigeonhole check:
    # For any ratio theta = min(alpha, nu)/max(alpha, nu) in (1/5, 1],
    # 64-interval pigeonhole on {k*theta} for k=0..64 gives 1 <= p, q <= 64 with |p*theta - q| < 1/64.
    test_thetas = [
        Fraction(1, 5) + Fraction(1, 10000),
        Fraction(1, 5) + Fraction(1, 10**9),
        Fraction(1, 1),
        Fraction(63, 64),
        Fraction(1, 3),
        Fraction(3, 7),
        Fraction(355, 113) / 4,
        Fraction(141421356, 200000000),
        Fraction(22360679, 100000000),
    ]
    for den in range(2, 130):
        for num in range(den // 5 + 1, den + 1):
            if gcd(num, den) == 1:
                test_thetas.append(Fraction(num, den))
    for theta in test_thetas:
        assert Fraction(1, 5) < theta <= 1
        buckets: dict[int, list[int]] = {}
        found = None
        for k in range(65):
            val = k * theta
            frac_part = val - (val.numerator // val.denominator)
            b = int(frac_part * 64)
            assert 0 <= b < 64
            if b in buckets:
                k1 = buckets[b][0]
                p = k - k1
                q = (k * theta).numerator // (k * theta).denominator - (
                    (k1 * theta).numerator // (k1 * theta).denominator
                )
                assert 1 <= p <= 64 and 1 <= q <= 64
                assert abs(p * theta - q) < Fraction(1, 64)
                found = (p, q)
                break
            buckets[b] = [k]
        assert found is not None

    # Check §4.1 height comparison margin with tau = 10^-10:
    tau = Fraction(1, 10 ** 10)
    # 5/64 + 64 * 6 * tau < 1/5 (with massive margin > 0.12 for log 2 / L)
    assert Fraction(5, 64) + 64 * 6 * tau < Fraction(1, 5) - Fraction(1, 10)

    # 1c. §4.2 fixed-menu localization constants (Evertse-Ferretti Annals 2013):
    N_star = 128
    r = (N_star + 1) ** 2 - 1
    assert r == 16640
    # First application: (16*N_* + (2r+1)*N_* * 6*tau - r/5) < -1
    coeff_1 = 16 * N_star + (2 * r + 1) * N_star * 6 * tau - Fraction(r, 5)
    assert coeff_1 < -1279 < -1
    # Check epsilon_1 = 1/(32*N_*): -epsilon_1 * 16*N_* = -1/2 > -1
    eps1 = Fraction(1, 32 * N_star)
    assert -eps1 * (16 * N_star) == Fraction(-1, 2) > -1

    # Second application: 3*(r+1)*N_* * 6*tau < 1/10, giving -L/5 + L/10 = -L/10
    coeff_2 = 3 * (r + 1) * N_star * 6 * tau
    assert coeff_2 < Fraction(1, 250) < Fraction(1, 10)
    # Check epsilon_2 = 1/(320*N_*): -epsilon_2 * 16*N_* = -1/20 > -1/10
    eps2 = Fraction(1, 320 * N_star)
    assert -eps2 * (16 * N_star) == Fraction(-1, 20) > Fraction(-1, 10)

    # Verify invertibility (|det| = 1) of star-difference basis and minimal-relation basis
    def det_exact(mat: list[list[Fraction]]) -> Fraction:
        n = len(mat)
        A = [row[:] for row in mat]
        det = Fraction(1, 1)
        for i in range(n):
            piv = None
            for k in range(i, n):
                if A[k][i] != 0:
                    piv = k
                    break
            if piv is None:
                return Fraction(0, 1)
            if piv != i:
                A[i], A[piv] = A[piv], A[i]
                det = -det
            det *= A[i][i]
            for k in range(i + 1, n):
                f = A[k][i] / A[i][i]
                for j in range(i, n):
                    A[k][j] -= f * A[i][j]
        return det

    # Star-difference matrix for r=8 (3x3 grid minus origin), testing every pivot 0..8
    for piv in range(9):
        mat = []
        for idx in range(9):
            if idx == piv:
                continue
            row = [Fraction(0)] * 8
            if idx != 0:
                row[idx - 1] += 1
            if piv != 0:
                row[piv - 1] -= 1
            mat.append(row)
        assert abs(det_exact(mat)) == 1

    # Second-application basis for s = 3..7, testing every omitted index l_v in 0..s-1
    for s_len in range(3, 8):
        dim = s_len - 1
        for omit in range(s_len):
            mat = []
            for idx in range(s_len):
                if idx == omit:
                    continue
                if idx < dim:
                    row = [Fraction(1 if j == idx else 0) for j in range(dim)]
                else:
                    row = [Fraction(-1) for _ in range(dim)]
                mat.append(row)
            assert abs(det_exact(mat)) == 1

    # 1d. §4.3 biquadratic archimedean height identity:
    # (1/4) * sum_{e1,e2 in {+-1}} max(0, e1*a*alpha + e2*b*nu) == (1/2) * max(a*alpha, b*nu)
    for a in (1, 3, 7):
        for b in (1, 2, 5):
            for alpha in (Fraction(5, 3), Fraction(11, 4)):
                for nu in (Fraction(7, 5), Fraction(13, 3)):
                    s_arch = Fraction(0)
                    for e1 in (-1, 1):
                        for e2 in (-1, 1):
                            s_arch += max(Fraction(0), e1 * a * alpha + e2 * b * nu)
                    assert s_arch / 4 == max(a * alpha, b * nu) / 2

    print(
        f"[Probe 1 PASS] triples={checked_triples}, ramified_checks={ramified_checks}, "
        f"thetas={len(test_thetas)}, coeff1_lt_neg1279={coeff_1 < -1279}, "
        f"coeff2_lt_1_250={coeff_2 < Fraction(1, 250)}"
    )


# ---------------------------------------------------------------------------
# Probe 2: §5 four-ratio theorem, polynomial reductions, D-string, two-lift, eta=10^-12
# ---------------------------------------------------------------------------

def probe2_four_ratios_and_eta():
    # 2a. Exhaustive eq. (8) reduction over 1 <= l <= 256, 1 <= k <= 128, gcd(l,k) = 1
    found = []
    for k in range(1, 129):
        for l in range(1, 257):
            if gcd(l, k) != 1:
                continue
            d = gcd(2 * k, l)
            if l - d <= min(k, 2 * l - 2 * k):
                found.append((l, k))
                if l % 2 == 1:
                    assert d == 1 and 2 * k - 1 <= l <= k + 1
                else:
                    assert d == 2 and k % 2 == 1 and 2 * k - 2 <= l <= k + 2
    assert sorted(found) == [(1, 1), (2, 1), (3, 2), (4, 3)]

    # 2b. Exact Fraction symbolic check of eq. (9), table (D, R, S, T), and T -> (F=e) -> S
    for num in range(3, 40):
        for den in (1, 2, 3):
            lam = Fraction(num, den)
            if lam <= 1:
                continue
            H = Fraction(num + 7, den + 2)
            # Row D: w = lam, w' = lam^2
            w_D, wp_D = lam, lam ** 2
            n_D = H * (w_D + 1 / w_D) / 2
            J0_D = H / 2
            T_D = wp_D + 1 / wp_D
            m_D = J0_D * T_D / 2
            assert 2 * m_D - 2 * n_D * n_D / H + H == 0
            assert J0_D == (H / 2) * (w_D ** 2 - w_D ** -2) / (wp_D - 1 / wp_D)
            assert J0_D ** 2 == 0 * m_D + (H ** 2 - 0) / 4

            # Row R: w = lam, w' = lam
            w_R, wp_R = lam, lam
            n_R = H * (w_R + 1 / w_R) / 2
            J0_R = n_R
            T_R = 2 * n_R / H
            m_R = J0_R * T_R / 2
            assert 2 * m_R - 2 * n_R * n_R / H + H == H
            assert J0_R == (H / 2) * (w_R ** 2 - w_R ** -2) / (wp_R - 1 / wp_R)
            assert J0_R ** 2 == H * m_R + (H ** 2 - H ** 2) / 4

            # Row S: w = lam^2, w' = lam^3
            a = lam + 1 / lam
            z = a * a - 2
            w_S, wp_S = lam ** 2, lam ** 3
            n_S = H * (w_S + 1 / w_S) / 2
            C_S = H / (z + 1)
            e_S = C_S / 2
            J0_S = e_S * a * z
            T_S = a * (z - 1)
            m_S = J0_S * T_S / 2
            assert z == 2 * n_S / H
            assert 2 * m_S - 2 * n_S * n_S / H + H == C_S
            assert J0_S == (H / 2) * (w_S ** 2 - w_S ** -2) / (wp_S - 1 / wp_S)
            assert J0_S ** 2 == C_S * m_S + (H ** 2 - C_S ** 2) / 4
            assert T_S ** 2 == (z + 2) * (z - 1) ** 2
            assert J0_S ** 2 == e_S ** 2 * (z + 2) * z ** 2

            # Row T: w = lam^3, w' = lam^4
            z_T = lam ** 2 + lam ** -2
            w_T, wp_T = lam ** 3, lam ** 4
            n_T = H * (w_T + 1 / w_T) / 2
            C_T = H / z_T
            e_T = C_T / 2
            J0_T = e_T * (z_T ** 2 - 1)
            T_T = z_T ** 2 - 2
            m_T = J0_T * T_T / 2
            assert z_T == H / C_T
            assert 2 * m_T - 2 * n_T * n_T / H + H == C_T
            assert J0_T == (H / 2) * (w_T ** 2 - w_T ** -2) / (wp_T - 1 / wp_T)
            assert J0_T ** 2 == C_T * m_T + (H ** 2 - C_T ** 2) / 4

            # Sole escape in T: F = e_T forces Row S at next step with new_a = z_T, new_lam = lam^2
            F_esc = e_T
            assert F_esc == J0_T / (T_T + 1)
            # Check new S parameters: new_lam = lam^2 => new_a = z_T, new_z = z_T^2 - 2 = T_T
            new_a = z_T
            new_z = new_a ** 2 - 2
            assert new_z == T_T
            new_C = J0_T / (new_z + 1)
            assert new_C == F_esc
            new_J0 = (new_C / 2) * new_a * new_z
            new_T = new_a * (new_z - 1)
            new_m = new_J0 * new_T / 2
            # Verify (9) for next step with (H->J0_T, n->m_T, C->F_esc, m->new_m, w'->lam^6)
            assert 2 * new_m - 2 * m_T * m_T / J0_T + J0_T == F_esc
            assert new_J0 == (J0_T / 2) * (wp_T ** 2 - wp_T ** -2) / (lam ** 6 - lam ** -6)

    # 2c. Verify the 4 ratio witnesses and eq. (11) identity 16*(M'')^2 = Z*J0^2*T^2*(T^2 - 4)
    ratio_witnesses = [
        ((1, 1), (24, 2), "R"),
        ((2, 1), (16, 2), "D"),
        ((3, 2), (2385, 12), "S"),
        ((4, 3), (140, 5), "T"),
    ]
    for (l, k), (M0, V0), name in ratio_witnesses:
        seq = run_orbit(M0, V0, 3)
        st0, st1 = seq[0], seq[1]
        assert chebyshev_trace(exact_trace(st0), l) == chebyshev_trace(exact_trace(st1), k)
        H = exact_gap(st0)
        C = exact_C(st0, st1)
        z = 2 * st0["n"] / H
        if name == "D":
            assert C == 0
        elif name == "R":
            assert C == H
        elif name == "S":
            assert C == H / (z + 1)
            # Also check [Z] = [U*(z+2)] and z^2 - 4 = 4*s^2/U
            assert z * z - 4 == Fraction(4 * st0["s"] ** 2, st0["U"])
            U, Z = st0["U"], st1["U"]
            # Z / (U*(z+2)) must be a rational square
            ratio_sq = Fraction(Z, U) / (z + 2)
            assert is_perfect_square(ratio_sq.numerator) and is_perfect_square(ratio_sq.denominator)
            # Check odd primes p not dividing U have even v_p(z+2)
            for p in prime_factors((z + 2).numerator * (z + 2).denominator):
                if p != 2 and U % p != 0:
                    assert v_p_frac(z, p) >= 0 and v_p_frac(z + 2, p) % 2 == 0
        elif name == "T":
            assert H / C == 7  # z = 7 for (140, 5)
            # Check eq. (11) identity 16*(M'')^2 = Z * J0^2 * T^2 * (T^2 - 4)
            J0 = exact_gap(st1)
            T_val = 2 * st1["n"] / J0
            assert T_val == 7 * 7 - 2
            M_pp = st1["M_next"]
            assert 16 * M_pp * M_pp == st1["U"] * J0 * J0 * T_val * T_val * (T_val * T_val - 4)

    # 2d. Verify polynomial reductions with cleared integer denominators (S and T)
    # Test rational z = p/q, e = e_n/e_d, F = f_n/f_d (0 < e < 1, 0 < F < 2)
    poly_tests = 0
    for q in range(1, 8):
        for p in range(2 * q + 1, 2 * q + 15):
            if gcd(p, q) != 1:
                continue
            z = Fraction(p, q)
            for e_d in (1, 2, 3):
                for e_n in range(1, e_d):
                    e = Fraction(e_n, e_d)
                    for f_d in (1, 2, 3):
                        for f_n in range(1, 2 * f_d):
                            F = Fraction(f_n, f_d)
                            D_mult = (e.denominator * F.denominator) ** 2 * (q ** 4)
                            # Case S: J0^2 = e^2 * (z+2) * z^2
                            J0_sq_S = e * e * (z + 2) * z * z
                            val_S = D_mult * (F * F - J0_sq_S)
                            assert val_S.denominator == 1
                            res_S1 = D_mult * (F * F)
                            res_S2 = D_mult * (F * F - 3 * e * e)
                            assert res_S1.denominator == 1 and res_S2.denominator == 1
                            assert (val_S.numerator - res_S1.numerator) % (p + 2 * q) == 0
                            assert (val_S.numerator - res_S2.numerator) % (p - q) == 0
                            assert res_S1.numerator != 0 and res_S2.numerator != 0
                            # Verify irrationality of sqrt(3) blocks F^2 = 3*e^2 via 3-adic parity:
                            assert v_p_frac(F * F, 3) % 2 == 0 and v_p_frac(3 * e * e, 3) % 2 == 1

                            # Case T: J0^2 = e^2 * (z^2 - 1)^2
                            J0_sq_T = e * e * (z * z - 1) ** 2
                            val_T = D_mult * (F * F - J0_sq_T)
                            res_T = D_mult * (F * F - e * e)
                            assert val_T.denominator == 1 and res_T.denominator == 1
                            assert (val_T.numerator - res_T.numerator) % (p * p - 2 * q * q) == 0
                            assert (res_T.numerator == 0) == (F == e)
                            poly_tests += 1

    # 2e. §5.3 D-string first failure: C = H = 1 -> R -> F = 1, plus orbit(192, 2)
    for k in range(6, 55):
        # 1 / (4k^2 - 4) with D = 4k^2 - 4, V0 = 4k^2 - 4 has n0 = 2k, H0 = 2
        M0 = 4 * k * k - 4
        seq = run_orbit(M0, M0, 4)
        st0, st1, st2, st3 = seq
        assert exact_gap(st0) == 2 and exact_C(st0, st1) == 0
        assert st0["n"] % 2 == 0 and st1["n"] == st0["n"] ** 2 // 2 - 1
        assert st1["n"] % 2 == 1
        assert exact_gap(st1) == 1 and exact_C(st1, st2) == 1
        assert st2["n"] == st1["n"] ** 2 and exact_gap(st2) == st1["n"]
        assert st3["n"] == st1["n"] ** 3 - (st1["n"] - 1) // 2
        assert exact_C(st2, st3) == 1 and st3["U"] > 0

    seq192 = run_orbit(192, 2, 6)
    assert [st["V"] for st in seq192] == [2] * 6
    assert [exact_gap(st) for st in seq192[:4]] == [8, 4, 2, 1]
    assert seq192[-1]["U"] == 3145168096063177073439746

    # 2f. §5.5 explicit eta = 10^-12 exponent arithmetic check (exact Fraction):
    eta = Fraction(1, 10 ** 12)
    tau = Fraction(1, 10 ** 10)  # Q = n^tau, Q >= 100
    assert 27 * eta < tau  # n_{i+3} < n^27 => V_{i+3} <= n_{i+3}^eta < Q
    # §5.5 bullet 1: (10k + d) * p0 / T0 < 1 with T0 >= L/2, k <= 128, d <= 2
    assert (10 * 128 + 2) * 2 * tau < 1
    # §5.5 bullet 2: Z >= m * Q^-10 / (1+H^2)^2 > Q at first failure (m >= n^2/(2H), H < n^(1/3))
    # => exponent 1/3 - 10*tau > tau (11*tau < 1/3)
    assert 11 * tau < Fraction(1, 3)
    # §5.5 bullet 3:
    # D_* = Z * d1^2 * (den(e)*den(F))^2 * q^4 <= Q * Q^2 * (2*Q * Q)^2 * (Q^2)^4 = 4*Q^15 < Q^17 (Q>=100)
    assert 1 + 2 + 2 * (1 + 1) + 4 * 2 == 15
    assert 4 < 100 ** 2  # 4 * Q^15 < Q^17
    assert 4 < 100       # 4 * D_* < Q^18
    # S: gcd(G, num T) <= gcd(G, p+2q) * gcd(G, p-q)^2 <= Q^18 * (Q^18)^2 = Q^54
    assert 18 + 2 * 18 == 54
    # Clearing 16*(M'')^2 = Z * J0^2 * T^2 * (T^2 - 4):
    # Conservative 4th-power bound (report): 1 + 4*4 + 4*54 + 4 = 237 <= 240
    assert 1 + 4 * 4 + 4 * 54 + 4 == 237 <= 240
    # Sharp square bound (gcd(G^2, P^2) = gcd(G, P)^2): 1 + 2*4 + 2*54 + 4 = 121 <= 240
    assert 1 + 2 * 4 + 2 * 54 + 4 == 121 <= 240
    # Final contradiction: G^2 <= Q^240 * m vs G^2 >= m^(3/2) * Q^-4 => m^(1/2) <= Q^244
    # Since m > n^(3/2)/2 > n, m^(1/2) > n^(1/2), whereas Q^244 = n^(244*tau)
    assert 244 * tau < Fraction(1, 2)
    # Horizon eq. (1): worst case b <= i+2, n_b <= N^9, h <= 1/2 + 4.5*log2(N),
    # f+3 <= i + 5.5 + 4.5*log2(N) < i + 100 + 32*ceil(log2(N)) for all N >= 8
    for B in range(3, 500):
        assert 6 + 5 * B < 100 + 32 * B

    print(f"[Probe 2 PASS] ratios={found}, poly_tests={poly_tests}, eta_checks=OK")


# ---------------------------------------------------------------------------
# Probe 3: §6-§7 bounded run length, irreversible ledger, one-jump refill, §9.3
# ---------------------------------------------------------------------------

def probe3_ledger_and_refill():
    # 3a. Exact denominator squaring under z -> z^2 - 2 (including ALL even q!)
    for q in range(2, 101):
        for p in range(1, 3 * q + 1):
            if gcd(p, q) != 1:
                continue
            assert gcd(p * p - 2 * q * q, q * q) == 1

    # 3b. Trace 2-adic valuation bound v_2(z_k) = O_B(1) for both even and odd z_1
    for z1 in range(3, 61):
        z_prev, z_curr = 2, z1
        z3 = z1 ** 3 - 3 * z1
        for k in range(1, 121):
            vk = v_p(z_curr, 2)
            if k % 2 == 0:
                assert vk <= 1
            elif z1 % 2 == 0:
                assert vk == v_p(z1, 2)
            else:
                if k % 3 == 0:
                    assert vk == v_p(z3, 2) == 1
                else:
                    assert vk == 0
            z_prev, z_curr = z_curr, z1 * z_curr - z_prev

    # 3c. §6.1 sharpness family: V=2, (3+2*sqrt(2))^k odd k, g=2^h => v_2(M) = h+2, >= h+1 states
    for h in (2, 3, 4, 5):
        # Find odd power (3+2*sqrt(2))^k with t + y*sqrt(2) > 2^h
        t, y = 3, 2
        while t <= (1 << h):
            # multiply by (3+2*sqrt(2))^2 = 17 + 12*sqrt(2)
            t, y = 17 * t + 24 * y, 12 * t + 17 * y
        assert t * t - 2 * y * y == 1
        assert v_p(y, 2) == 1
        s = 2 * y
        g = 1 << h
        M0 = g * s
        assert v_p(M0, 2) == h + 2
        seq = run_orbit(M0, 2, h + 3)
        assert len(seq) >= h + 1
        assert all(st["V"] == 2 for st in seq[: h + 1])

    # 3d. Eq. (14) dyadic sum == floor((h-1)^2 / 4) and history-monotonicity
    for h in range(1, 201):
        s_dyad = sum((h - j + 1) // 2 for j in range(2, h))
        assert s_dyad == ((h - 1) ** 2) // 4

    # History monotonicity check: adding arbitrary prior (m1 >= m2 >= 0) never lowers delta K
    for m1 in range(0, 12):
        for m2 in range(0, m1 + 1):
            for h in range(1, 9):
                xs = [(h - j + 1) // 2 for j in range(h)]
                # With prior {m1, m2}
                all_vals = sorted([m1, m2] + xs)
                delta_K = sum(all_vals[:-2])
                assert delta_K >= sum(xs[2:])

    # 3e. Eq. (15) exact multiplicative identity on actual orbits
    def check_eq15(D: int, V0: int, steps: int):
        seq = run_orbit(D, V0, steps)
        # Track K_j and Q_j prime-by-prime on {D, D, n_0, ..., n_{j-1}}
        all_n = [st["n"] for st in seq]
        all_primes = set(prime_factors(D))
        for n in all_n:
            all_primes.update(prime_factors(n))
        prod_g = 1
        prod_2_over_rho = Fraction(1, 1)
        prod_2n = 1
        B_j = 1
        for j, st in enumerate(seq):
            n_j, g_j = st["n"], st["g"]
            # rho_j = H_j^2 / n_j = (g_j^2 * U_j / V_j) / n_j
            rho_j = Fraction(g_j * g_j * st["U"], st["V"] * n_j)
            assert 0 < rho_j < 2
            prod_g *= g_j
            prod_2_over_rho *= Fraction(2, 1) / rho_j
            prod_2n *= 2 * n_j
            B_j *= n_j
            V_next = st["U"]
            M_next = st["M_next"]
            # Eq. (15) exact multiplicative form:
            assert V_next * (prod_g ** 2) * prod_2_over_rho == V0 * prod_2n
            assert prod_g * M_next == D * B_j
            # Compute K_{j+1}, Q_{j+1}
            K_next = 1
            Q_next = 1
            for p in all_primes:
                multiset = sorted([v_p(D, p), v_p(D, p)] + [v_p(x, p) for x in all_n[: j + 1]])
                assert multiset[-1] == v_p(M_next, p)
                Q_next *= p ** multiset[-2]
                K_next *= p ** sum(multiset[:-2])
            assert Q_next % D == 0
            assert prod_g * D == K_next * Q_next

    check_eq15(50, 50, 5)
    check_eq15(144, 169, 5)
    check_eq15(5355, 43, 6)

    # 3f. X12 mod-5 directed graph (both +1 and -1 signs)
    for sign in (1, 4):
        edges = set()
        for a in (1, 4):
            for b in (1, 4):
                for c in (1, 4):
                    if (a * b * c) % 5 == sign:
                        s_triple = (a + b + c) % 5
                        assert s_triple != 0  # always a 5-unit
                        for ratio in (2, 3):
                            # u * (1 - ratio) == s_triple (mod 5)
                            u = (s_triple * pow(1 - ratio, -1, 5)) % 5
                            edges.add((u, (u * ratio) % 5))
        if sign == 1:
            assert edges == {(1, 2), (1, 3), (2, 4), (3, 4)}
        else:
            assert edges == {(4, 3), (4, 2), (3, 1), (2, 1)}
        # Confirm no directed path of length 3 exists:
        has_len3 = any(
            (x, y) in edges and (y, z) in edges and (z, w) in edges
            for x in range(1, 5) for y in range(1, 5) for z in range(1, 5) for w in range(1, 5)
        )
        assert not has_len3

    # 3g. §7 one-jump purchase to 7 for h = 3, 4, 5, 6, 8
    refill_summary = []
    for h in (3, 4, 5, 6, 8):
        k = 1 << h
        a, y = 8, 3
        while a < k ** 4:
            # multiply by (8 + 3*sqrt(7))^2 = 127 + 48*sqrt(7)
            a, y = 127 * a + 336 * y, 48 * a + 127 * y
        assert a * a - 7 * y * y == 1 and y % 2 == 1 and a % 2 == 0 and gcd(a, 7 * y) == 1
        # Hensel lift (7*l*y)^2 + 7 == 0 (mod k^2)
        l = 1
        assert ((7 * l * y) ** 2 + 7) % 8 == 0
        for e in range(3, 2 * h):
            if ((7 * l * y) ** 2 + 7) % (1 << (e + 1)) != 0:
                l += 1 << (e - 1)
            assert ((7 * l * y) ** 2 + 7) % (1 << (e + 1)) == 0
        assert l % 2 == 1 and 1 <= l < k * k
        D = 7 * l * y
        assert (D * D + 7) % (k * k) == 0
        V0 = (D * D + 7) // (k * k)
        seq = run_orbit(D, V0, h + 2)
        assert len(seq) == h + 2
        assert seq[0]["n"] == k and seq[0]["g"] == 1 and seq[0]["t"] == k and seq[0]["U"] == 7
        # h+1 outgoing 7-to-7 steps:
        aa, yy = a, y
        for j in range(h + 1):
            st = seq[1 + j]
            assert st["V"] == 7 and st["U"] == 7
            assert st["g"] == l * (k >> j) and st["s"] == 7 * yy and st["t"] == aa
            aa, yy = 2 * aa * aa - 1, 2 * aa * yy
        orders_2 = sorted([v_p(D, 2), v_p(D, 2)] + [v_p(st["n"], 2) for st in seq])
        dyadic_price = sum(orders_2[:-2])
        assert dyadic_price == h * (h - 1) // 2 >= ((h - 1) ** 2) // 4
        refill_summary.append((h, D, V0, dyadic_price))

    # Match §11 reported values for h in (3, 4, 6, 8):
    expected_refill = {
        3: (1360149, 28906332847, 3),
        4: (44884917, 7869749117566, 6),
        6: (365164422987, 32554945267438636231, 15),
        8: (362314186440885, 2003045191899419799554437, 28),
    }
    for h, D, V0, price in refill_summary:
        if h in expected_refill:
            assert (D, V0, price) == expected_refill[h]

    # 3h. §9.3 genuine resets: D=5355, V0=43 and D=472, V0=38
    seq5355 = run_orbit(5355, 43, 24)
    assert len(seq5355) == 24 and seq5355[-1]["U"] > 0
    assert [st["V"] for st in seq5355[:6]] + [seq5355[5]["U"]] == [
        43, 26002, 7, 7, 7, 7, 103082258168984955935720010719767
    ]
    assert [st["n"] for st in seq5355[:6]] == [
        817, 27132, 6614432, 13387608734,
        109686699886580017, 14726036881283565133674287078809
    ]
    # Verify ALL six t_i in the §9.3 table (including t_3, t_4, t_5 not asserted in verify_r13_x.py!)
    assert [st["t"] for st in seq5355[:6]] == [
        817, 4, 2024, 8193151, 134255446617601, 14726036881283565133674287078809
    ]
    # Verify return state M_1, g_1, s_1 and 16*26002 - 645^2 = 7
    assert seq5355[1]["M"] == 4375035
    assert seq5355[1]["g"] == 6783
    assert seq5355[1]["s"] == 645
    assert 16 * 26002 - 645 * 645 == 7
    assert [exact_gap(st) for st in seq5355[2:5]] == [3268, 1634, 817]
    assert exact_C(seq5355[2], seq5355[3]) == 0
    assert exact_C(seq5355[3], seq5355[4]) == 0
    assert exact_C(seq5355[4], seq5355[5]) == 1
    k6_orders = []
    for p in (2, 19, 43):
        ords = sorted([v_p(5355, p), v_p(5355, p)] + [v_p(st["n"], p) for st in seq5355[:6]])
        k6_orders.append(sum(ords[:-2]))
    assert k6_orders == [1, 3, 2]
    assert (
        seq5355[-1]["n"].bit_length(),
        seq5355[-1]["M_next"].bit_length(),
        seq5355[-1]["U"].bit_length(),
    ) == (152821, 458268, 458077)

    seq472 = run_orbit(472, 38, 4)
    assert [st["V"] for st in seq472] == [38, 2518, 2637414, 38]
    assert seq472[2]["t"] == 1 and seq472[3]["M"] != 472

    print(f"[Probe 3 PASS] refills={len(refill_summary)}, K6={k6_orders}, D=472 verified")


# ---------------------------------------------------------------------------
# Probe 4: §3 X3 square burst, Pell enumeration soundness/completeness, §9 X4
# ---------------------------------------------------------------------------

def probe4_square_burst_pell_and_x4():
    # 4a. §3.1 sharp burst and uniqueness over broad scan + direct family n=8..200
    sharp_hits = 0
    sq_hits = 0
    for M in range(8, 300):
        V_max = min(150, (M * M - 1) // 49)
        for V in range(1, V_max + 1):
            st = cleared_step(M, V)
            if st["U"] == 0:
                b = isqrt(V)
                assert b * b == V and M % b == 0
                continue
            if is_perfect_square(V):
                sq_hits += 1
                b = isqrt(V)
                n, g, t, s, U = st["n"], st["g"], st["t"], st["s"], st["U"]
                k = t * b - s
                assert 1 <= k and k * g < b and t * b > n and s >= n
                assert U == k * (2 * s + k) >= 2 * n + 1
                is_sharp = (U == 2 * n + 1)
                assert is_sharp == (t == 1 and g == n and M == n * n and b == n + 1)
                if is_sharp:
                    sharp_hits += 1

    # Direct verification of sharp starts n = 8..200 and second-square family n = 2k(k+1)
    for n in range(8, 201):
        st = cleared_step(n * n, (n + 1) ** 2, check_frac=True)
        assert st["n"] == n and st["t"] == 1 and st["g"] == n and st["s"] == n
        assert st["U"] == 2 * n + 1 and gcd(st["U"], st["M_next"]) == 1
        # Next step cannot terminate
        st_next = cleared_step(st["M_next"], st["U"])
        assert st_next["U"] > 0
    for k in range(2, 15):
        n = 2 * k * (k + 1)
        st = cleared_step(n * n, (n + 1) ** 2)
        assert st["U"] == (2 * k + 1) ** 2
        st2 = cleared_step(st["M_next"], st["U"])
        assert st2["U"] >= 2 * st2["n"] + 1

    # Verify sharp starts n=8, 12, 120 reported in §9.2 and §11
    s8 = run_orbit(64, 81, 4)
    assert [st["n"] for st in s8] == [8, 16, 64] and [st["U"] for st in s8] == [17, 1, 0]
    s12 = run_orbit(144, 169, 4)
    assert [st["n"] for st in s12] == [12, 29, 246, 4588]
    assert [st["U"] for st in s12] == [25, 289, 1393, 460921]
    s120 = run_orbit(14400, 14641, 4)
    assert [st["n"] for st in s120] == [120, 928, 31040, 20253600]
    assert [st["U"] for st in s120] == [241, 181, 4, 0]

    # 4b. §3.2 exact Pell enumeration soundness & completeness against brute force!
    # For each (A, b, T) and cutoff n <= N_lim, enumerate ALL strict states (M, n) with V = A*b^2,
    # 1 <= U <= T, n <= N_lim by brute force, and compare with §3.2's Pell strip enumeration!
    def pell_fund_unit(A: int) -> tuple[int, int]:
        # Continued fraction for sqrt(A) to get minimal x^2 - A*y^2 = 1
        a0 = isqrt(A)
        assert a0 * a0 < A
        m, d, a = 0, 1, a0
        p_prev, p_curr = 1, a0
        q_prev, q_curr = 0, 1
        while p_curr * p_curr - A * q_curr * q_curr != 1:
            m = d * a - m
            d = (A - m * m) // d
            a = (a0 + m) // d
            p_prev, p_curr = p_curr, a * p_curr + p_prev
            q_prev, q_curr = q_curr, a * q_curr + q_prev
        return p_curr, q_curr

    pell_checked = 0
    N_lim = 150
    for A, b, T in [(2, 1, 10), (3, 2, 15), (5, 1, 12), (7, 1, 15)]:
        assert is_squarefree(A) and A > 1
        V = A * b * b
        # Brute force all strict states (M, n) with 8 <= n <= N_lim and 1 <= U <= T
        brute = set()
        for n in range(8, N_lim + 1):
            # Strict: (n-1)*sqrt(V) < M < n*sqrt(V)
            M_lo = isqrt((n - 1) ** 2 * V) + 1
            M_hi = isqrt(n * n * V)
            for M in range(M_lo, M_hi + 1):
                if M * M == n * n * V:
                    continue
                st = cleared_step(M, V)
                assert st["n"] == n
                if 1 <= st["U"] <= T:
                    brute.add((M, n, st["U"]))

        # §3.2 Pell strip enumeration:
        # Reduce into [sqrt(d), eps_A * sqrt(d)) with s0 >= 0, y0 > 0, then multiply by eps_A^k
        ep, eq = pell_fund_unit(A)
        enum_set = set()
        for d in range(1, T + 1):
            # Upper bound on y0 in [sqrt(d), eps_A*sqrt(d)):
            # 2*y0*sqrt(A) = alpha0 + d/alpha0 <= (ep + eq*sqrt(A))*sqrt(d) + sqrt(d)
            # Safe integer bound: y0 <= (ep + eq*(isqrt(A)+1) + 1) * (isqrt(d)+1)
            y0_max = (ep + eq * (isqrt(A) + 1) + 2) * (isqrt(d) + 1)
            seeds = []
            for y0 in range(1, y0_max + 1):
                s0_sq = A * y0 * y0 - d
                if s0_sq >= 0 and is_perfect_square(s0_sq):
                    s0 = isqrt(s0_sq)
                    # Check alpha0 = s0 + y0*sqrt(A) in [sqrt(d), eps_A*sqrt(d))
                    # Lower bound: alpha0 >= sqrt(d) holds automatically since A*y0^2 = s0^2 + d >= d!
                    # Upper bound: s0 + y0*sqrt(A) < (ep + eq*sqrt(A))*sqrt(d)
                    # Equivalently multiply by eps_A^-1 = ep - eq*sqrt(A):
                    # alpha_prev = (ep*s0 - A*eq*y0) + (ep*y0 - eq*s0)*sqrt(A) < sqrt(d)
                    # iff s_prev < 0! (Since alpha >= sqrt(d) <=> s >= 0 for norm -d!)
                    s_prev = ep * s0 - A * eq * y0
                    if s_prev < 0:
                        seeds.append((s0, y0))
            for s0, y0 in seeds:
                s_cur, y_cur = s0, y0
                while y_cur <= b * N_lim:
                    if s_cur > 0 and y_cur % b == 0:
                        t_cur = y_cur // b
                        if gcd(s_cur, t_cur) == 1:
                            # Strict condition: 1 <= g < b*sqrt(A)*(y*sqrt(A) + s)/d
                            # i.e. g*d - b*A*y < b*s*sqrt(A)
                            # Since lhs can be <= 0, test g*d <= b*A*y or (g*d - b*A*y)^2 < b^2 * s^2 * A
                            for g in range(1, N_lim // t_cur + 1):
                                if g * t_cur < 8:
                                    continue
                                lhs = g * d - b * A * y_cur
                                if lhs <= 0 or lhs * lhs < b * b * s_cur * s_cur * A:
                                    enum_set.add((g * s_cur, g * t_cur, d))
                    s_cur, y_cur = ep * s_cur + A * eq * y_cur, eq * s_cur + ep * y_cur
        assert brute == enum_set
        pell_checked += len(brute)

    # 4c. §9.1 witness set A(M, V), 1/162 counterexample, burst-stop family
    witness_primes = (2, 3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127)

    def witnesses(st: dict) -> set[int]:
        M, V = st["M"], st["V"]
        out = set()
        for p in witness_primes:
            if M % p == 0:
                if p == 2:
                    if V % 4 in (2, 3):
                        out.add(2)
                else:
                    if pow(V, (p - 1) // 2, p) == p - 1:
                        out.add(p)
        return out

    # 1/162 counterexample:
    seq162 = run_orbit(162, 162, 5)
    assert [(st["n"], st["V"], sorted(witnesses(st))) for st in seq162] == [
        (13, 162, [2]),
        (63, 1134, [2]),
        (518, 810, [2, 7]),
        (60606, 81, []),
    ]
    assert seq162[-1]["U"] == 0

    # Burst-stop family: n = 2k, m = k^2 - 1, k >= 16, M = n*m, V = (k^2 + 1)^2
    for k in range(16, 101):
        n, m = 2 * k, k * k - 1
        M, V = n * m, (k * k + 1) ** 2
        assert Fraction(V, M * M) == Fraction(1, n * n) + Fraction(1, m * m)
        seq_bs = run_orbit(M, V, 3)
        assert len(seq_bs) == 2
        assert seq_bs[0]["n"] == n and seq_bs[0]["U"] > 0
        assert seq_bs[1]["n"] == m and seq_bs[1]["U"] == 0

    # 4d. §9.2 broad scan (all reduced 0 < a/q < 1/49, q <= 1024, D=q, 9 steps)
    stop_hist = Counter()
    total_entries = 0
    for q in range(50, 1025):
        for a in range(1, (q - 1) // 49 + 1):
            if gcd(a, q) != 1:
                continue
            total_entries += 1
            seq = run_orbit(q, a * q, 9)
            if seq[-1]["U"] == 0:
                stop_hist[len(seq) - 1] += 1
            else:
                stop_hist[9] += 1
    assert total_entries == 6505
    assert dict(stop_hist) == {0: 25, 1: 19, 2: 12, 3: 7, 4: 1, 9: 6441}

    # 4e. §9.2 24-step trajectories (50, 50) and (144, 169) + witness propagation & top-two gap test
    for (D, V0), exp_misses, exp_changes, exp_bits in [
        ((50, 50), [], 24, (27478, 82339, 82241)),
        ((144, 169), [0, 1, 2, 3], 22, (40029, 120022, 119958)),
    ]:
        seq = run_orbit(D, V0, 24)
        assert len(seq) == 24 and seq[-1]["U"] > 0
        # Verify witness propagation formula AND top-two gap test on odd p == 3 (mod 4)
        hist_orders = {p: [v_p(D, p), v_p(D, p)] for p in witness_primes if p != 2}
        for idx, st in enumerate(seq):
            w_cur = witnesses(st)
            # Top-two gap check: if m1 > m2 then p MUST be in w_cur
            for p, ords in hist_orders.items():
                ords_s = sorted(ords)
                if ords_s[-1] > ords_s[-2]:
                    assert p in w_cur
                ords.append(v_p(st["n"], p))
            if idx + 1 < len(seq):
                w_nxt = witnesses(seq[idx + 1])
                keep = {p for p in w_cur if st["s"] % p == 0}
                arr = {p for p in witness_primes if st["t"] % p == 0}
                assert (keep | arr) <= w_nxt
        misses = [i for i, st in enumerate(seq) if not witnesses(st)]
        changes = sum(1 for st in seq if not is_perfect_square(st["V"] * st["U"]))
        bits = (
            seq[-1]["n"].bit_length(),
            seq[-1]["M_next"].bit_length(),
            seq[-1]["U"].bit_length(),
        )
        assert misses == exp_misses and changes == exp_changes and bits == exp_bits

    print(
        f"[Probe 4 PASS] sq_hits={sq_hits}, sharp_hits={sharp_hits}, "
        f"pell_states_matched={pell_checked}, scan={total_entries}"
    )


# ---------------------------------------------------------------------------
# Probe 5: §8 conditional Vojta geometry/discriminant & §2 X1 line-range audit
# ---------------------------------------------------------------------------

def probe5_vojta_algebra_and_x1_lines():
    # 5a. §8 Blowup linear system s1 = (X1-X0)Y0, s2 = X0(Y1-Y0), s3 = X1Y1 - X0Y0
    # Over finite fields F_p (p = 2, 3, 5, 7, 11), verify ONLY common zero on P^1 x P^1 is ([1:1],[1:1])!
    for p in (2, 3, 5, 7, 11):
        pts = [(1, a) for a in range(p)] + [(0, 1)]
        common_zeros = []
        for X0, X1 in pts:
            for Y0, Y1 in pts:
                s1 = ((X1 - X0) * Y0) % p
                s2 = (X0 * (Y1 - Y0)) % p
                s3 = (X1 * Y1 - X0 * Y0) % p
                if s1 == 0 and s2 == 0 and s3 == 0:
                    common_zeros.append(((X0, X1), (Y0, Y1)))
        assert common_zeros == [((1, 1), (1, 1))]

    # 5b. §8 Biquadratic order Z[sqrt(V), sqrt(U)] discriminant = 256 * V^2 * U^2
    # Trace matrix on basis (1, sqrt(V), sqrt(U), sqrt(VU)) is diag(4, 4V, 4U, 4VU)
    for V in (2, 3, 5, 7, 10):
        for U in (3, 5, 6, 11, 14):
            if is_perfect_square(V * U):
                continue
            disc = 4 * (4 * V) * (4 * U) * (4 * V * U)
            assert disc == 256 * V * V * U * U

    # 5c. §8 Curve classification: 2*g0 - 2 + d <= 0 with g0 >= 0, d >= 2 => ONLY (g0, d) = (0, 2)
    survivors = [
        (g0, d) for g0 in range(0, 50) for d in range(2, 50) if 2 * g0 - 2 + d <= 0
    ]
    assert survivors == [(0, 2)]

    # 5d. §2 X1 line-range audit on r12-X/report.md (read-only)
    r12_path = (
        "$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/"
        "theory-exploration/round12/r12-X/report.md"
    )
    with open(r12_path, "r", encoding="utf-8") as fh:
        lines = fh.readlines()
    assert "0<\\varepsilon\\le3/10" in lines[126]  # L127
    assert "For either sign write" in lines[264]  # L265
    assert "smaller" in lines[268] and "Z_1\\pm Z_0" in lines[268]  # L269
    # Confirm clerical catch: L351 wraps into L352 (missing from R13-X §2 row '351')
    assert "Finally fix a place above 2" in lines[350]  # L351
    assert "This proves (12)." in lines[351]  # L352 (omitted in R13-X L73)
    assert "**Scope.**" in lines[353]  # L354

    print("[Probe 5 PASS] blowup_base_locus=unique, disc=256V^2U^2, curve=(0,2), L352_catch=confirmed")


if __name__ == "__main__":
    probe1_local_divisor_and_margins()
    probe2_four_ratios_and_eta()
    probe3_ledger_and_refill()
    probe4_square_burst_pell_and_x4()
    probe5_vojta_algebra_and_x1_lines()
    print("[EXACT COMPUTATION] R13-RT-X ALL PROBES PASS")
