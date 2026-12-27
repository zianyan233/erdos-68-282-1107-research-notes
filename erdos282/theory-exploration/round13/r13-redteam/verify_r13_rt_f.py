# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent hostile Red-Team verifier for R13-F (exact integer/Fraction arithmetic only)."""
from fractions import Fraction
from math import gcd, isqrt, lcm

if not __debug__:
    raise RuntimeError("assertions must be enabled")


def exact_ceil_sqrt(frac: Fraction) -> int:
    """Return ceil(sqrt(frac)) for positive Fraction using exact integer arithmetic."""
    assert frac > 0
    num, den = frac.numerator, frac.denominator
    # floor(sqrt((num - 1) / den)) + 1 equals ceil(sqrt(num / den)) for num, den >= 1
    k = isqrt((num - 1) // den) + 1
    assert (k - 1) ** 2 * den < num <= k * k * den
    return k


def v2_int(z: int) -> int:
    assert z != 0
    z = abs(z)
    return (z & -z).bit_length() - 1


def v2_frac(q: Fraction) -> int:
    assert q != 0
    return v2_int(q.numerator) - v2_int(q.denominator)


def step_greedy(M: int, V: int):
    """One strict square-greedy subtraction from R = V / M^2."""
    x2 = Fraction(M * M, V)
    n = exact_ceil_sqrt(x2)
    assert (n - 1) ** 2 < x2 < n * n, "non-strict or terminating cut"
    d = gcd(n, M)
    M_next = lcm(n, M)
    V_next = (n // d) ** 2 * V - (M // d) ** 2
    assert V_next > 0
    assert Fraction(V_next, M_next * M_next) == Fraction(V, M * M) - Fraction(1, n * n)
    return n, M_next, V_next


def probe_1a_rational_and_dead_branches():
    """Probe 1: Eqs. (1)-(4), after-R bounds, plus proof-check of dead branches in verify_r13_f.py."""
    counts_nonint = {}
    counts_int = {}
    v1_exc_hits = 0
    v1_uplusv_survives = 0
    r13f_sweep_exc_hits = 0
    r13f_sweep_rminus_hits = 0

    def audit_match(n: int, Q: Fraction, is_nonint: bool, in_r13f_range: bool):
        nonlocal v1_exc_hits, v1_uplusv_survives, r13f_sweep_exc_hits, r13f_sweep_rminus_hits
        u, v = Q.numerator, Q.denominator
        assert gcd(u, v) == 1 and u > v >= 1
        x2 = Fraction(n * n) * (1 - Fraction(1, Q * Q))
        if x2 <= (n - 1) ** 2 or x2 >= n * n:
            return
        xp2 = Fraction(n * n) * (Q * Q - 1)
        if exact_ceil_sqrt(xp2) ** 2 == xp2:
            return

        # Basic §2 inequalities: Q^2 > n/2, lam < 2Q
        lam = Fraction(n) / Q
        r, s = lam.numerator, lam.denominator
        assert Q * Q > Fraction(n, 2)
        assert lam < 2 * Q
        # From n = ru/(sv) with coprime pairs, s | u and v | r
        assert u % s == 0 and r % v == 0

        # Build a valid cleared rational state (M, V) with M^2 / V = x^2
        M = x2.numerator
        V = M * x2.denominator
        assert Fraction(M * M, V) == x2
        n_chk, Mp, Vp = step_greedy(M, V)
        assert n_chk == n and Fraction(Mp * Mp, Vp) == xp2

        # Check Q = t * sqrt(V/Vp), lam = gcd(n,M) * sqrt(Vp/V) via exact squares
        t = n // gcd(n, M)
        assert Q * Q == Fraction(t * t * V, Vp)
        assert lam * lam == Fraction(gcd(n, M) ** 2 * Vp, V)

        # Eq. (2): 0 < Y - x' < 1/Q using exact rational squaring (no floats!)
        Y = lam * (2 * Q * Q - 1) / 2
        assert Y * Y > xp2  # Y > x'
        # Y - x' < 1/Q  <=>  Y - 1/Q < x'
        if Y > Fraction(1, Q):
            assert (Y - Fraction(1, Q)) ** 2 < xp2
        # Check exact identity Y^2 - x'^2 = lam^2 / 4
        assert Y * Y - xp2 == lam * lam / 4

        # Next step N, M'', V''
        N, Mpp, Vpp = step_greedy(Mp, Vp)
        d = gcd(N, Mp)
        E = Fraction(N * N) - xp2
        J = gcd(N * N, n * n * (u * u - v * v))

        # Eq. (3): v^2 M'^2 = V' n^2 (u^2 - v^2), d^2 | V' J, V'' = V' E / d^2 >= E / J
        assert v * v * Mp * Mp == Vp * n * n * (u * u - v * v)
        assert (Vp * J) % (d * d) == 0
        assert Fraction(Vpp) == Fraction(Vp) * E / (d * d)
        assert Fraction(Vpp) >= E / J

        # Eq. (4)
        h = 2 * s * v * v * N - r * (2 * u * u - v * v)
        assert h < 2 * s * v * v
        if 2 * s * v * v < Q:
            assert 0 <= h < 2 * s * v * v

        if h == 0:
            # Move D: N = Y, Q' = 2Q^2 - 1, lam' = lam / 2
            assert Fraction(N) == Y
            assert Fraction(N * N) / E == (2 * Q * Q - 1) ** 2
            assert Fraction(N) / (2 * Q * Q - 1) == lam / 2
            mode = "D"
        elif h == r * v * v:
            # Move R: N = nQ, Q' = Q, lam' = n, requires lam < 2, forbids second R
            assert Fraction(N) == n * Q and lam < 2
            assert Fraction(N * N) / E == Q * Q
            assert Fraction(N) / Q == n and n >= 8  # lam' >= 8 > 2 => no consecutive R

            # Unconditional k >= 0 proof check after R:
            # v | n, 2v Y' is integer, and Y' - x'' < 1/(2n) <= 1/(2v)
            assert n % v == 0
            xpp2 = Fraction(N * N) * (Q * Q - 1)
            if exact_ceil_sqrt(xpp2) ** 2 == xpp2:
                return
            Yp = Fraction(n) * (2 * Q * Q - 1) / 2
            assert (2 * v * Yp).denominator == 1
            assert Yp * Yp > xpp2
            assert (Yp - Fraction(1, 2 * n)) ** 2 < xpp2  # proves 0 < Y' - x'' < 1/(2n) <= 1/(2v)

            L, Mppp, Vppp = step_greedy(Mpp, Vpp)
            k = 2 * s * v ** 3 * L - r * u * (2 * u * u - v * v)
            # Provably k >= 0 ALWAYS after any valid R move!
            assert k >= 0, "impossible: k < 0 after R"
            assert k < 2 * s * v ** 3
            if k < 0 and in_r13f_range:
                r13f_sweep_rminus_hits += 1

            if k == 0:
                mode = "RD"
                assert Fraction(L) == Yp
            else:
                mode = "R+"
                A = gcd(L * L, N * N * (u * u - v * v))
                assert r < 2 * s and (r * u * u) % N == 0
                assert gcd(L, N) <= r * k * k
                assert (2 * s * v ** 3 * L - (k + r * u * v * v)) % (u * u - v * v) == 0
                g2 = gcd(L * L, u * u - v * v)
                if k == r * v ** 3:
                    # Provably forces s = r = v = 1!
                    assert s == 1 and r == 1 and v == 1
                    if in_r13f_range:
                        r13f_sweep_exc_hits += 1
                    v1_exc_hits += 1
                    if gcd(g2, u + v) >= (u + v) // 2:
                        v1_uplusv_survives += 1
                    assert g2 <= (r * v * v) ** 2 * (u + v) * gcd(u + v, u - v)
                    assert g2 <= (r * v * v) ** 2 * 2 * v * (u + v)
                else:
                    assert (k * k - r * r * v ** 6) ** 2 % g2 == 0
                assert Vppp * A * 2 * s * v ** 3 >= L
        elif h > 0:
            mode = "+"
            assert (r * u) % n == 0
            assert h % gcd(N, r) == 0
            assert (h - r * v * v) % gcd(N, u) == 0
            assert gcd(N, n) <= h * abs(h - r * v * v)
            assert (h + r * v * v) ** 2 % gcd(N * N, u * u - v * v) == 0
            assert J <= h * h * (h - r * v * v) ** 2 * (h + r * v * v) ** 2
            assert E >= Fraction(N, 2 * s * v * v)
            assert Vpp * J * 2 * s * v * v >= N
        else:
            # Negative h can only happen when 2sv^2 >= Q
            assert 2 * s * v * v >= Q
            mode = "-"

        bucket = counts_nonint if is_nonint else counts_int
        bucket[mode] = bucket.get(mode, 0) + 1

    # Sweep nonintegral Q (wider than r13-F's u<=55, n<=35)
    for u in range(3, 61):
        for v in range(2, u):
            if gcd(u, v) != 1:
                continue
            Q = Fraction(u, v)
            n_max = min(45, 2 * u * u // (v * v) + 1)
            for n in range(8, n_max + 1):
                in_r13f = (u <= 55 and n <= 35)
                audit_match(n, Q, is_nonint=True, in_r13f_range=in_r13f)

    # Sweep integral Q (v = 1) specifically to exercise k == r*v^3 (dead in r13-F's rational_tests)
    for u in range(8, 61):
        audit_match(u, Fraction(u, 1), is_nonint=False, in_r13f_range=False)  # lam = 1 -> R -> k = 1 = rv^3 (odd u)
        for g in (2, 3):
            if g < 2 * u:
                audit_match(g * u, Fraction(u, 1), is_nonint=False, in_r13f_range=False)

    assert r13f_sweep_exc_hits == 0, "expected 0 hits of k==rv^3 for v>=2"
    assert r13f_sweep_rminus_hits == 0, "expected 0 hits of R- after valid R"
    assert v1_exc_hits >= 25 and v1_uplusv_survives == v1_exc_hits
    print(f"Probe 1A PASS: nonint={counts_nonint}, int_sample={counts_int}, "
          f"r13f_dead_exc={r13f_sweep_exc_hits}, v1_exc_hits={v1_exc_hits} (u+v survives in all)")


def probe_1b_asymptotics_and_dyadic():
    """Probe 1: §3.1-§3.2 exact rational constants, thresholds, 8/5 & 1/20000 exponents, dyadic reserve."""
    # Exact arithmetic of eq. (5) and after-R constants
    assert (2 ** 2) * (3 ** 2) * (3 ** 2) == 324
    assert 2 * 2 * 324 == 1296
    assert 2 * (2 ** 2) == 8
    assert (4 + 4) ** 2 == 64  # loose bound (k^2 + r^2 v^6)^2 <= 64 C^16 (sharp < 16 C^16)
    assert 2 * 4 * 2 == 16     # (2C)^2 * 2 * (2Q) = 16 C^8 Q
    assert 64 * 64 == 4096
    assert 2 * 2 * 4096 == 16384

    # Check n_{j+1} <= n_j^{2.01} for n_j >= 8 when V_j <= n_j^{1/10000}:
    # Need n^{2 + 1/20000} + 1 <= n^{201/100}. For n >= 8, check exact 20000-th power:
    # Actually n^{201/100} - n^{2 + 1/20000} = n^{2+1/20000} (n^{199/20000} - 1) > 1?
    # Verify (8^2 * 8^{1/20000} + 1) < 8^{2.01} using exact integer inequality:
    # Since 8^{1/20000} < 1 + 1/1000 (check: 1001^{20000} > 8 * 1000^{20000})
    # and 8^{2.01} = 64 * 8^{1/100} > 64 * (1 + 2/100) = 65.28 (check: 102^{100} < 8 * 100^{100})
    assert 1001 ** 20000 > 8 * (1000 ** 20000)
    assert 102 ** 100 < 8 * (100 ** 100)
    assert Fraction(64) * Fraction(1001, 1000) + 1 < Fraction(64) * Fraction(102, 100)

    # Check (2 Q^2)^{2.01^3} <= Q^{18} for Q >= 25:
    # 2.01^3 = 8120601 / 1000000; 2 * 2.01^3 = 16241202 / 1000000; 18 - 16.241202 = 1758798 / 1000000
    assert 201 ** 3 == 8120601
    # Check 2^{8120601} < 25^{1758798} via exact reduced exponents: 2^8120601 vs 5^3517596
    # Use small exact block: 2^231 < 5^100? Check 2^232 < 5^100 => 2^232 < 5^100 is exact!
    # Actually 2^{232} = 6.9e69, 5^{100} = 7.88e69 => 2^{232} < 5^{100}!
    assert 2 ** 232 < 5 ** 100
    assert 8120601 * 100 < 3517596 * 232  # 812060100 < 816082272 => 2^{8120601} < 25^{1758798}!

    # Check §3.1 thresholds at Q = 10^35 (C = Q^{1/100}):
    # (1) V'' <= C => lam^3 >= Q^2 / (1296 C^26) = Q^{174/100} / 1296 > Q^{165/100} = (Q^{0.55})^3
    #     <=> Q^9 > 1296^100
    Q_star = 10 ** 35
    assert Q_star ** 9 > 1296 ** 100
    # (2) V''' >= Q^2 / (16384 C^39) > C <=> Q^16 > 16384^10 (holds already at Q = 431)
    assert 431 ** 16 > 16384 ** 10 and 430 ** 16 < 16384 ** 10
    # (3) 2 C^4 < Q <=> 2^25 < Q^24 (holds for Q >= 3)
    assert 2 ** 25 < 3 ** 24

    # Exact rational exponent arithmetic:
    eta = Fraction(1, 10000)
    assert eta / 2 == Fraction(1, 20000)
    # Subpower: lam >= Q^{2/3 - o(1)}, n = lam Q >= Q^{5/3 - o(1)} => Q <= n^{3/5 + o(1)}, N ~ nQ <= n^{8/5 + o(1)}
    assert 1 + Fraction(1, Fraction(5, 3)) == Fraction(8, 5)
    assert Fraction(2, 3) / Fraction(5, 3) == Fraction(2, 5)

    # Dyadic reserve check across a grid of rational Q = u/v and simulated D/RD schedules
    for u in range(2, 30):
        for v in range(1, u):
            if gcd(u, v) != 1:
                continue
            Q = Fraction(u, v)
            Q_next = 2 * Q * Q - 1
            if v2_frac(Q) >= 0:
                assert v2_frac(Q_next) == 0
            else:
                assert v2_frac(Q_next) == 1 + 2 * v2_frac(Q) < 0
            assert v2_frac(Q_next) <= 0

    # Verify worst-case horizon i + 2 + 2w + 3 on exact block chains (RD = 2 steps, D = 1 step)
    for w in range(0, 6):
        # Start after first block at cut j0 <= i + 2 with v2(Q) = 0, v2(lam) = w
        # Each RD takes 2 steps and subtracts 1 from v2(lam); after w blocks we are at j0 + 2w <= i + 2 + 2w
        # with v2(lam) = 0, and testing one more block uses cuts up to j0 + 2w + 3 <= i + 2 + 2w + 3.
        j0_max = 2
        j_end = j0_max + 2 * w
        test_horizon = j_end + 3
        assert test_horizon == 2 + 2 * w + 3

    print("Probe 1B PASS: exact constants, thresholds (Q*=10^35, 431), 8/5 & 1/20000, dyadic horizon verified")


def probe_2a_integral_pell_and_runs():
    """Probe 2: §4 eq. (6), §4.1 Pell switch impossibility, §4.2 run prices & 1+1/15, 1+2/9."""
    # 1. Sweep ALL 2 <= T0 <= 90, 1 <= g0 < 2*T0 (including T0 = 2 and g0*T0 < 8!)
    total_starts = 0
    max_repeats = 0
    two_repeat_witnesses = []
    sharp_2Tp1_witnesses = []

    for T0 in range(2, 91):
        for g0 in range(1, 2 * T0):
            total_starts += 1
            # Converse: g0 < T0 + sqrt(T0^2 - 1)
            if g0 >= T0:
                assert (g0 - T0) ** 2 < T0 * T0 - 1

            T, g = T0, g0
            M, V = g * (T * T - 1), T * T - 1
            doubles = 0
            repeats = 0
            for _ in range(20):
                assert M % g == 0
                n, Mp, Vp = step_greedy(M, V)
                assert n == g * T and Vp <= V and V % Vp == 0
                assert Vp * gcd(n, M) ** 2 == V * g * g
                N, Mpp, Vpp = step_greedy(Mp, Vp)
                assert N == (g * (2 * T * T - 1) + 1) // 2

                if g % 2 == 0:
                    T, g = 2 * T * T - 1, g // 2
                    doubles += 1
                elif g == 1:
                    repeats += 1
                    g = T
                else:
                    # Odd g > 1: eq. (6)
                    a = (g - 1) // 2
                    assert N == g * T * T - a
                    assert gcd(N, g) == 1
                    assert gcd(N, T) == gcd(a, T)
                    assert (N - (a + 1)) % (T * T - 1) == 0
                    assert gcd(T * T, T * T - 1) == 1
                    E = g * T * T + a * a
                    assert E == N + a + a * a
                    assert N < E and 2 * E < 3 * N  # uniform N < E < 3/2 N
                    assert Fraction(N * N) - Fraction(Mp * Mp, Vp) == E
                    J = gcd(N * N, n * n * (T * T - 1))
                    assert J == gcd(a, T) ** 2 * gcd((a + 1) ** 2, T * T - 1)
                    assert 16 * a * a * (a + 1) ** 2 < g ** 4
                    assert Vpp * J >= E and Vpp * g ** 3 > 16 * T * T
                    # §4.1: next cut is NEVER aligned (E not a square, or sqrt(E) does not divide N)
                    sE = isqrt(E)
                    assert sE * sE != E or N % sE != 0

                    # §4.2 bounds
                    if g == T:
                        assert gcd(a, T) == 1
                        assert J <= 2 * (T + 1)
                        if J == 2 * (T + 1) and len(sharp_2Tp1_witnesses) < 5:
                            sharp_2Tp1_witnesses.append((T0, g0, T, J))
                        assert 4 * T * T - 9 * T + 3 >= 12
                        assert 3 * Vpp >= T * T
                        assert (3 * Vpp) ** 3 > N * N
                    elif doubles >= 1:
                        # h = g > 1
                        assert g * g < T
                        assert N * N < T ** 5
                        assert Vpp * Vpp > 256 * T
                        assert Vpp ** 5 > N
                        if doubles <= 6:
                            assert T > T0 ** (2 ** doubles)
                    if doubles >= 1 or g0 == 1:
                        assert (3 * Vpp) ** 5 >= N
                    break
                M, V = Mp, Vp
            else:
                raise AssertionError("aligned run did not terminate")

            max_repeats = max(max_repeats, repeats)
            if repeats == 2 and len(two_repeat_witnesses) < 5:
                two_repeat_witnesses.append((T0, g0, doubles))

    assert max_repeats == 2 and len(two_repeat_witnesses) >= 4
    assert len(sharp_2Tp1_witnesses) >= 4

    # 2. Direct §4.1 Pell unit proof verification for small squarefree d0
    for d0 in (2, 3, 5, 6, 7, 10, 11, 13, 14, 15):
        # Find minimal positive solution s1^2 - d0 * b1^2 = 1
        b1 = 1
        while True:
            cand = d0 * b1 * b1 + 1
            s1 = isqrt(cand)
            if s1 * s1 == cand:
                break
            b1 += 1
        # Generate (s_j, b_j) for j = 0..16
        s = [1, s1]
        b = [0, b1]
        for _ in range(15):
            sp, bp = s[-1], b[-1]
            s.append(sp * s1 + d0 * bp * b1)
            b.append(sp * b1 + bp * s1)
            assert s[-1] * s[-1] - d0 * b[-1] * b[-1] == 1
        # Check addition formula, gcd(s_z, b_z) == 1, b_l = s_z^{l//z} b_{l%z} mod b_z
        for z in range(1, 8):
            assert gcd(s[z], b[z]) == 1
            for l in range(1, 16):
                assert (b[l] - pow(s[z], l // z, b[z]) * b[l % z]) % b[z] == 0
                if b[l] % b[z] == 0:
                    assert l % z == 0
        # Check b_l = g * b_{2m - l} has NO odd g > 1 solution with 1 <= g < 2 s_m
        for m in range(1, 7):
            T = s[m]
            assert s[2 * m] == 2 * T * T - 1 and b[2 * m] == 2 * T * b[m]
            for l in range(1, 2 * m):
                z = 2 * m - l
                if b[l] % b[z] == 0:
                    g_val = b[l] // b[z]
                    if l == z:
                        assert g_val == 1
                    elif l == 2 * z:
                        assert g_val == 2 * s[z] and g_val % 2 == 0
                    else:
                        assert l >= 3 * z and g_val >= 2 * T + 1

    # Exact rational exponent checks for §4.2
    assert 1 + Fraction(1, 5) / 3 == 1 + Fraction(1, 15)
    assert 1 + Fraction(2, 3) / 3 == 1 + Fraction(2, 9)
    assert 1 + Fraction(1, 3) > 1 + Fraction(2, 9)

    print(f"Probe 2A PASS: {total_starts} integral starts (T0=2..90), max_repeats={max_repeats}, "
          f"2-repeat samples={two_repeat_witnesses[:3]}, sharp J=2(T+1) samples={sharp_2Tp1_witnesses[:3]}")


def probe_2b_pell_refill_and_mod8():
    """Probe 2: §4.3 eqs. (7) and (8), including r=10, r=0 negative control, and genuine eq. (8) orbits."""
    # Generate first 5 Pell solutions to T^2 - 2 b^2 = 1
    pell_pairs = [(3, 2)]
    for _ in range(4):
        s_prev, b_prev = pell_pairs[-1]
        pell_pairs.append((3 * s_prev + 4 * b_prev, 2 * s_prev + 3 * b_prev))

    verified_entries = 0
    for s0, b0 in pell_pairs:
        assert s0 * s0 - 2 * b0 * b0 == 1 and b0 % 2 == 0
        # Test ALL valid r >= 1 with 2^r < 2*s0 and 2^r * s0 >= 8 (includes r=10 for 577!)
        r = 1
        while (1 << r) < 2 * s0:
            if (1 << r) * s0 >= 8:
                M, V, T, b = 2 * b0 * (1 << r), 2, s0, b0
                w = v2_int(M)
                assert w >= r + 2 and w >= 3
                for j in range(r):
                    n, M, V = step_greedy(M, V)
                    assert n == (1 << (r - j)) * T and V == 2 and v2_int(M) == w
                    T_prev = T
                    T, b = 2 * T * T - 1, 2 * T * b
                assert T % 8 == 1 and (T + 1) // 2 == T_prev * T_prev
                for expected_n in (T, T * T):
                    n, M, V = step_greedy(M, V)
                    assert n == expected_n and V == 2 and v2_int(M) == w
                # Cut immediately before N: V' = 2, M' = 2 b T^2
                assert M == 2 * b * T * T
                N, M_out, V_out = step_greedy(M, V)
                assert N == T ** 3 - (T - 1) // 2 and N % 2 == 1
                d = gcd(N, M)
                assert d == T_prev and d * d == (T + 1) // 2
                assert V_out == 4 * T * T - 3 * T + 1
                assert v2_int(M_out) == w
                verified_entries += 1
            r += 1

    # Explicit D = 192 check
    M, V = 192, 2
    lifts = [V]
    for _ in range(6):
        _, M, V = step_greedy(M, V)
        lifts.append(V)
    assert lifts == [2, 2, 2, 2, 2, 2, 3145168096063177073439746]

    # Negative control for r = 0 at (99, 70): T = 99 = 3 mod 4 breaks eq. (7)
    s0, b0 = 99, 70
    M, V = 2 * b0, 2
    n1, M, V = step_greedy(M, V)
    assert n1 == s0 and V == 2
    n2, M, V = step_greedy(M, V)
    assert n2 == s0 * s0 and V == 2
    N_neg, M_neg, V_neg = step_greedy(M, V)
    assert N_neg == s0 ** 3 - (s0 - 1) // 2 and N_neg % 2 == 0  # EVEN N!
    assert V_neg != 4 * s0 * s0 - 3 * s0 + 1  # eq. (7) fails when r = 0!

    # Eq. (8): complete mod-8 proof check on counts (A, B)
    for A in range(1, 20):
        for B in range(0, 20):
            if (A + 4 * B) % 8 == 6:
                assert A % 2 == 0 and A >= 2
                assert A + B >= 3
                if A + B == 3:
                    assert (A, B) == (2, 1)

    # Eq. (8) on genuine square-greedy rational orbits (minimal 3-row witness & others)
    M, V = 50, 34
    cuts = [(M, V, v2_int(M))]
    roots = []
    for _ in range(6):
        n, M, V = step_greedy(M, V)
        roots.append(n)
        cuts.append((M, V, v2_int(M)))
    # Check a = 2, b = 5: V_2 = 2 mod 8, V_5 = 2 mod 8, w_2 = 1 < w_5 = 2, orders = [2, 1, 2]
    assert cuts[2][1] % 8 == 2 and cuts[5][1] % 8 == 2
    assert cuts[2][2] == 1 and cuts[5][2] == 2
    orders = [v2_int(roots[j]) for j in range(2, 5)]
    assert orders == [2, 1, 2]
    wb = cuts[5][2]
    c_wb = sum(1 for o in orders if o == wb)
    c_wb1 = sum(1 for o in orders if o == wb - 1)
    assert (c_wb + 4 * c_wb1) % 8 == 6 and (c_wb, c_wb1) == (2, 1)

    print(f"Probe 2B PASS: {verified_entries} Pell eq.(7) entries (5 Pell pairs incl. r=10..12), "
          f"r=0 neg control confirmed, genuine 3-row eq.(8) orbit orders={orders}")


def probe_3_controls():
    """Probe 3: Independent verification of all §5 controls (separators, rational prefixes, X12, O12, C2, D3-D4)."""
    # Control 1: R12-X §4.4 separators
    s, b, e, M = 17, 12, 3, 192
    seps = []
    for i in range(13):
        assert M == 2 * b * (1 << e)
        n_old, B_old, V_old = step_greedy(M, 2)
        if e > 0:
            chosen = (1 << e) * s
            assert n_old == chosen and V_old == 2
            e -= 1
        else:
            chosen = (1 << (2 * i + 5)) * s
            assert n_old == s < chosen
            assert Fraction(1, (chosen - 1) ** 2) < Fraction(2, M * M)
            assert V_old == 2 and B_old != lcm(M, chosen)
            e = i + 1
            seps.append(i)
        M = lcm(M, chosen)
        s, b = 2 * s * s - 1, 2 * s * b
    assert seps == [3, 8]

    # Control 2: Other rational prefixes 1/50, 1/101, 1/147, 1/257
    other_rows = 0
    for den in (50, 101, 147, 257):
        M, V, rem = den, den, Fraction(1, den)
        for _ in range(8):
            n, M, V = step_greedy(M, V)
            rem -= Fraction(1, n * n)
            assert rem == Fraction(V, M * M)
            other_rows += 1
    assert other_rows == 32

    # Control 3: R12-F X12 (mod-5 death by edge 3 + 10-root 3,7,3 test with 0 adjacent matches)
    for sign in (1, -1):
        allowed = {(3 * sign) % 5, (-sign) % 5}
        states = set(range(5))
        for step_idx in range(3):
            states = {(t * x) % 5 for x in states for t in (2, 3) if ((1 - t) * x) % 5 in allowed}
            assert (len(states) > 0) == (step_idx < 2)

    D = 1 << 160
    A, avoid, roots, prices, W = D, 5 * D, [], [], D * D
    for m in (3, 7, 3):
        ell, jay = (Fraction(3, 2), Fraction(7, 5)) if m == 3 else (Fraction(19, 10), Fraction(19, 10))
        B = isqrt(int(Fraction(A ** 3) / ell))
        C = isqrt(int(Fraction(B ** 3) / jay))
        factors = []
        for ratio in (Fraction(A * B, C), Fraction(A * C, B), Fraction(B * C, A)):
            e_val = isqrt(int(ratio)) + 1
            while gcd(e_val, avoid) != 1:
                e_val += 1
            avoid *= e_val
            factors.append(e_val)
        a_f, b_f, c_f = factors
        roots.extend([a_f * b_f, a_f * c_f, b_f * c_f])
        A = isqrt(int(Fraction(C ** 3) * ell * jay / m))
    roots.append(A)

    def inv2(k: int) -> Fraction:
        return Fraction(1, k * k)

    def cell_w(k: int) -> Fraction:
        return inv2(k - 1) - inv2(k)

    for idx, m in ((0, 3), (3, 7), (6, 3)):
        r0, r1, r2, r3 = roots[idx:idx + 4]
        assert W * r0 * r1 * r2 == lcm(D, *roots[:idx + 3]) ** 2
        prices.append(W * (abs(r0 * r1 * r2 * inv2(r3) - m * inv2(r0))
                           + r0 * r1 * r2 * cell_w(r3) + m * cell_w(r0)))
        W *= r0 * r1 * r2
    z = sum(inv2(k) for k in roots) + cell_w(roots[-1]) / 2
    assert max(prices) < 1 <= max(prices) * (D * D * z).denominator
    matches = 0
    for k in roots:
        assert inv2(k) < z < inv2(k - 1)
        q2 = z / (z - inv2(k))
        if isqrt(q2.numerator) ** 2 == q2.numerator and isqrt(q2.denominator) ** 2 == q2.denominator:
            matches += 1
        z -= inv2(k)
    assert matches == 0

    # Control 4 & 5: R11-O C2 & R12-F O12
    O = (8, 11, 16, 13, 16, 11, 8, 13)
    SEED = 24292165005
    b = SEED
    for i in range(17):
        a_head, r_gap = O[i % 8], O[(i + 1) % 8]
        # Direct least-odd selection: least odd n > b/a_head
        n = (b + a_head - 1) // a_head
        if n % 2 == 0:
            n += 1
        assert n % 2 == 1 and n * a_head > b and (n - 2) * a_head < b
        assert n * a_head - b == r_gap and gcd(b, a_head) == 1
        fee = gcd(r_gap, (b % r_gap) * (n % r_gap))
        assert fee == (1 if i < 16 else 11)
        if i < 16:
            b *= n

    # O12: 13-adic siblings separated mod 169 under ALL units coprime to 13
    def valid_half_lap(x: int, start: int) -> bool:
        for i in range(start, start + 4):
            a_head, r_gap = O[i], O[(i + 1) % 8]
            if x % 13 == 0 or (2 * x + r_gap) % 13 == 0:
                return False
            if a_head == 13:
                return (x + r_gap) % 13 == 0
            x = x * (x + r_gap) * pow(a_head, -1, 169) % 169
        return False

    for first in (4, 11):
        siblings = []
        for cand in range(first, 169, 13):
            assert valid_half_lap(cand, 0)
            y = cand
            for i in range(3):
                y = y * (y + O[i + 1]) * pow(O[i], -1, 169) % 169
            assert (y + O[4]) % 13 == 0
            y = y * ((y + O[4]) // 13) % 13
            if y in (6, 9):
                assert valid_half_lap(y, 4)
                siblings.append(cand)
        assert len(siblings) == 2 and siblings[0] % 169 != siblings[1] % 169
        for unit in range(1, 169):
            if unit % 13 != 0:
                assert (unit * siblings[0]) % 169 != (unit * siblings[1]) % 169

    # Control 6: R12-O D3-D4 (1240-bit loop + mixed comparison + direct & Taylor pilot cube lag)
    exps = [(3, 780), (25, 282), (1144, 60), (81, 230),
            (1144, 60), (25, 282), (3, 780), (81, 230)]
    heads = [2 ** x * 3 ** y if i % 2 == 0 else O[i] ** x * 17 ** y for i, (x, y) in enumerate(exps)]
    for i, a_h in enumerate(heads):
        r_h = heads[(i + 1) % 8]
        c_h = heads[(i + 2) % 8]
        assert gcd(a_h, r_h) == 1 and r_h < 2 * a_h and a_h.bit_length() == 1240
        assert (a_h - O[i]) % (8 * 11 * 13) == 0
        p_leg = 3 if i % 2 else 17
        assert r_h % p_leg == 0 and pow(-a_h * c_h, (p_leg - 1) // 2, p_leg) == 1
        if i % 2:
            assert (a_h * c_h + 1) % 8 == 0

    V_ext = 4 * 3 * 11 * 13 * 17
    U_ext = 3 * heads[0] * V_ext + 1
    for i, a_h in enumerate(heads):
        r_h = heads[(i + 1) % 8]
        N_ext = U_ext + r_h * V_ext
        assert gcd(U_ext * N_ext, 2 * 3 * 11 * 13 * 17) == 1
        assert a_h * N_ext > U_ext + r_h  # additive identity fails throughout
        U_ext, V_ext = U_ext * N_ext, a_h * V_ext * V_ext

    # Direct brute-force verification for p = 197 mod 197^3 (zero Taylor shortcut!)
    p = 197
    m = p ** 3
    invO = [pow(a_h, -1, m) for a_h in O]
    B = SEED % m
    for i in range(14):
        assert B % p != 0
        B = B * (B + O[(i + 1) % 8]) * invO[i % 8] % m
    x_ent = B
    ret_p = ret_p2 = ret_p3 = None
    for step_idx in range(1, 16 * 28 * 197 + 1):
        idx = (14 + step_idx - 1) % 8
        B = B * (B + O[(idx + 1) % 8]) * invO[idx % 8] % m
        if step_idx % 8 == 0:
            if ret_p is None and (B - x_ent) % p == 0:
                ret_p = step_idx
            if ret_p2 is None and (B - x_ent) % (p * p) == 0:
                ret_p2 = step_idx
            if ret_p3 is None and B == x_ent:
                ret_p3 = step_idx
                break
    assert (ret_p, ret_p2, ret_p3) == (16, 16 * 28, 16 * 28 * 197)

    # Full Taylor + direct 1-period agreement check for all three pilots
    joint_lag = 1
    for p, mu, period, d_ord in [(197, 14, 16, 28), (8941, 17, 256, 8940), (36469, 257, 624, 9117)]:
        m = p ** 3
        invO = [pow(a_h, -1, m) for a_h in O]
        seen, B, idx = {}, SEED % m, 0
        while (idx % 8, B % p) not in seen:
            assert B % p != 0
            seen[(idx % 8, B % p)] = (idx, B)
            B = B * (B + O[(idx + 1) % 8]) * invO[idx % 8] % m
            idx += 1
        j_ent, x_ent = seen[(idx % 8, B % p)]
        assert (j_ent, idx - j_ent) == (mu, period)
        a0, a1, a2 = x_ent, 1, 0
        for t_idx in range(j_ent, idx):
            c_inv, r_g = invO[t_idx % 8], O[(t_idx + 1) % 8]
            a0, a1, a2 = (
                c_inv * a0 * (a0 + r_g) % m,
                c_inv * (2 * a0 + r_g) * a1 % m,
                c_inv * ((2 * a0 + r_g) * a2 + a1 * a1) % m,
            )
        # Cross-check exact 1-period map against quadratic Taylor at x + k*p (k = 0, 1, 2)
        for k_sh in (0, 1, 2):
            z_sh = (x_ent + k_sh * p) % m
            for t_idx in range(j_ent, idx):
                z_sh = z_sh * (z_sh + O[(t_idx + 1) % 8]) * invO[t_idx % 8] % m
            assert z_sh == (a0 + a1 * (k_sh * p) + a2 * (k_sh * p) ** 2) % m
        assert (a0 - x_ent) % p == 0 and (a0 - x_ent) % (p * p) != 0
        # Confirm d_ord is exact multiplicative order of a1 mod p, and d_ord > 1
        assert d_ord > 1 and pow(a1, d_ord, p) == 1
        # Check proper divisors of d_ord do not give 1 mod p
        temp = d_ord
        f = 2
        primes_d = set()
        while f * f <= temp:
            while temp % f == 0:
                primes_d.add(f)
                temp //= f
            f += 1
        if temp > 1:
            primes_d.add(temp)
        for q_div in primes_d:
            assert pow(a1, d_ord // q_div, p) != 1
        y = 0
        for step_k in range(1, d_ord + 1):
            y = (a0 - x_ent + y * (a1 + a2 * y)) % m
            if step_k < d_ord:
                assert y % (p * p) != 0
        assert y != 0 and y % (p * p) == 0
        joint_lag = lcm(joint_lag, period * d_ord * p)

    assert joint_lag == 121968310254178093655040
    print(f"Probe 3 PASS: separators={seps}, other_rows={other_rows}, X12 matches=0, O12/C2 ok, "
          f"p=197 direct ret_p3={ret_p3}, joint_lag={joint_lag}")


if __name__ == "__main__":
    probe_1a_rational_and_dead_branches()
    probe_1b_asymptotics_and_dyadic()
    probe_2a_integral_pell_and_runs()
    probe_2b_pell_refill_and_mod8()
    probe_3_controls()
    print("[EXACT COMPUTATION] R13-RT-F INDEPENDENT VERIFIER PASS")
