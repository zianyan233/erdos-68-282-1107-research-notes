# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Finite exact witnesses, not a numerical test for an asymptotic exponent."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, factorial, gcd, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def v(a, p):
    assert a
    a = F(a)
    n, d, j = abs(a.numerator), a.denominator, 0
    while n % p == 0:
        n //= p
        j += 1
    while d % p == 0:
        d //= p
        j -= 1
    return j


def mod(a, q):
    a = F(a)
    return a.numerator * pow(a.denominator, -1, q) % q


def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return tuple(a)


def add(a, b):
    return trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
                 for i in range(max(len(a), len(b)))])


def scale(a, c):
    return trim([x*c for x in a])


def mul(a, b):
    t = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            t[i+j] += x*y
    return trim(t)


def comp(a, b):
    c = (0,)
    for x in reversed(a):
        c = add(mul(c, b), (x,))
    return c


def ev(a, x):
    y = 0
    for c in reversed(a):
        y = y*x+c
    return y


def deriv(a):
    return tuple(i*x for i, x in enumerate(a) if i) or (0,)


def order(a, p):
    return min(v(x, p) for x in a[1:] if x)


def congr(a, b, q):
    return all(mod(x, q) == 0 for x in add(a, scale(b, -1)))


def check_iso(a, p):
    assert mod(a[1], p) and all(mod(x, p) == 0 for x in a[2:])
    assert all(not x or v(x, p) >= 0 for x in a)


def lift(a, y, p, n):
    """Inverse of an affine-reduction polynomial mod p^n by digit lifting."""
    z, q = 0, 1
    for _ in range(n):
        u = (y-ev(a, z)) // q * pow(a[1], -1, p) % p
        z += u*q
        q *= p
    assert (ev(a, z)-y) % q == 0
    return z


X = (0, 1)
# A type records p, forward coefficients, width, selected centers.
def quad(p, e=1):
    a = p**(e-1)
    return p, (0, F(-a, p*a*a), F(1, p*a*a)), e, (0, a)


def branch(T, c):
    p, f, e, roots = T
    assert c in roots
    a = comp(f, (c, p**e))
    check_iso(a, p)
    return tuple(int(x) for x in a)


def paths(types, y=0, extra=0):
    """List complete finite projected paths, with extra terminal digits."""
    p = types[0][0]
    out = [(y,)]
    n = extra
    for T in reversed(types):
        assert T[0] == p
        e = T[2]
        out = [(c+p**e*lift(branch(T, c), z[0], p, n),)+z
               for z in out for c in T[3]]
        n += e
        assert len({u[0] for u in out}) == len(out)
    return out


def exhaustive(ts):
    p = ts[0][0]
    q = p**sum(t[2] for t in ts)
    good = []
    for x in range(q):
        y, m = x, q
        for _, f, e, roots in ts:
            if y % (p**e) not in roots:
                break
            m //= p**e
            y = mod(ev(f, y), m)
        else:
            good.append(x)
    pp = paths(ts)
    assert sorted(a[0] for a in pp) == good
    assert len(good) == prod(len(t[3]) for t in ts)
    for i, j in combinations(range(len(pp)), 2):
        t = 0
        for k, T in enumerate(ts):
            z = (pp[i][k]-pp[j][k]) % p**T[2]
            if z:
                assert v(pp[i][0]-pp[j][0], p) == t+v(z, p)
                break
            t += T[2]
    return good


def law_checks():
    flat = (7, tuple(F(c, 7) for c in (0, 1, 0, -2, 1)), 1, (0, 1))
    assert [x for x in range(7) if mod(ev(scale(flat[1], 7), x), 7) == 0] == [0, 1]
    assert all(ev(deriv(deriv(flat[1])), x) == 0 for x in (0, 1))
    assert len(exhaustive([flat]*4)) == 16
    assert len(exhaustive([quad(2)]*7)) == 128
    assert len(exhaustive([(2, (0, F(-1, 4), F(1, 4)), 2, (0, 1))]*5)) == 32
    assert all(x*x//2 % 2 == 0 for x in range(0, 100, 2))
    p = 3
    unequal = scale(mul((0, -1, 1), (-1-p, 1)), F(1, p**3))
    for c, e in ((0, 3), (1, 2)):
        check_iso(comp(unequal, (c, p**e)), p)
    for n in range(2, 10):
        # Step polynomial matches both affine germs to arbitrarily high order.
        h = (0,)
        for j in range(n, 2*n):
            term = (0,)*j+(comb(2*n-1, j),)
            for _ in range(2*n-1-j):
                term = mul(term, (1, -1))
            h = add(h, term)
        f = scale(add(X, scale(h, -1)), F(1, 3))
        for c in (0, 1):
            a = branch((3, f, 1, (0, 1)), c)
            assert congr(a, X, 3**(n-1))
            assert all(x == 0 for x in a[2:n])
        if n <= 6:
            tree = paths([(3, f, 1, (0, 1))]*n)
            assert sorted(z[0] for z in tree) == sorted(
                sum(a*3**i for i, a in enumerate(ds)) for ds in product(range(2), repeat=n))
    print("coding: flat quartic, full tree, delayed/unequal widths, affine jets N=2..9")


def inverse_series(e, c, n=16):
    # At p=3, f(x)=x(x-a)/(3a^2), a=3^(e-1):
    # unscaled inverse germ t solves sign*t+3t^2=y.
    a = 3**(e-1)
    assert c in (0, a)
    sign = 1 if c else -1
    t = [0, sign]
    for j in range(2, n+1):
        t.append(-3*sign*sum(t[i]*t[j-i] for i in range(1, j)))
    assert congr(comp((0, sign, 3), t)[:n+1], X, 3**n)
    return add((c,), scale(t, 3**e))


def cmod(a, b, q):
    t = (0,)
    for z in reversed(a):
        t = trim([(x % q) for x in add(mul(t, b), (z,))][:22])
    return t


def word(es, bits, q=3**20):
    w = X
    for e, b in reversed(list(zip(es, bits))):
        w = cmod(inverse_series(e, b*3**(e-1), 21), w, q)
    return w


def hist(w, t, q):
    assert all(x % 3**t == 0 for x in w[1:])
    u = pow(w[1]//3**t, -1, q)
    h = trim([0]+[x//3**t*u % q for x in w[1:]])
    check_iso(h, 3)
    return h


def geometry():
    # All formal computations here use the indicated finite jets/moduli.
    q = 3**9
    es = (1, 2, 1, 2)
    for bits in product(range(2), repeat=4):
        w = word(es, bits)
        t = sum(es)
        h = hist(w, t, q)
        for a in (0, 1):
            g = hist(word((1,)+es, (a,)+bits), t+1, q)
            assert congr(g, h, 3**t)
        # finite entire inverse L=P(w(0)+w'(0)z); check inverse at sample nodes
        for y in range(13):
            z = (w[0]+w[1]*ev(h, y)) % (q*3**t)
            for e in es:
                t -= e
                z = mod(ev(quad(3, e)[1], z), q*3**t)
            assert z == y
            t = sum(es)
    for n in range(1, 8):
        T = [quad(3)]*n
        # Lift alternate zeros to precision n+5, then undo all letters.
        vals = paths(T, extra=5)
        assert len({z[0] % 3**n for z in vals}) == 2**n
        for row in vals:
            for j in range(n):
                assert mod(ev(T[j][1], row[j]), 3**(n+4-j)) == row[j+1]
    # Reflected siblings alone give constant slope ratio; with a preceding
    # guard the ratio is separated with valuation 2 + suffix precision.
    def lam(w, t, x):
        return ev(deriv(w), x)//3**t % q
    for ell in range(3):
        for a, b in product(range(2), repeat=2):
            t = 4+ell
            w1 = word([1]*t, [a, 0, 0, 0]+[1]*ell)
            w2 = word([1]*t, [b, 0, 0, 1]+[1]*ell)
            rr = [lam(w1, t, y)*pow(lam(w2, t, y), -1, q) % q for y in range(27)]
            for i, j in combinations(range(27), 2):
                assert v(rr[j]-rr[i], 3) == 2+ell+v(j-i, 3)
    # Stationary normalized iterates at the fixed point zero, lambda=-3.
    for k in range(1, 7):
        h = hist(word([1]*k, [0]*k), k, q)
        hn = hist(word([1]*(k+1), [0]*(k+1)), k+1, q)
        assert congr(h, hn, 3**(k+1))
        assert congr(cmod(h, inverse_series(1, 0), q), scale(h, -3), 3**(k+1))
    # Affine symmetries of z^d-1 over these integer sample slopes.
    for d in range(2, 8):
        poly = (-1,)+(0,)*(d-1)+(1,)
        assert [(a, b) for a in range(-3, 4) for b in (-2, -1, 1, 2)
                if comp(poly, (a, b)) == poly] == [(0, b) for b in (-1, 1) if b**d == 1]
    print("geometry: suffix stability, finite inverse, alternate zeros, guarded ratios, linearizer")


def energy(xs, q):
    counts = Counter((x+y) % q for x in xs for y in xs)
    return F(q*sum(c*c for c in counts.values()), len(xs)**4)


def moments():
    for es in product((1, 2), repeat=5):
        xs = exhaustive([quad(3, e) for e in es])
        # apply a nonlinear output isometry
        q = 3**sum(es)
        xs = [(x+3*x*x) % q for x in xs]
        starts = [sum(es[:i])+e-1 for i, e in enumerate(es)]+[sum(es)]
        assert len({x % (3**starts[0]) for x in xs}) == 1
        bound = 3**starts[0]
        for i, j in zip(starts, starts[1:]):
            groups = {}
            for x in xs:
                groups.setdefault(x % 3**i, Counter())[x//3**i % 3**(j-i)] += 1
            for row in groups.values():
                assert len(row) == 2 and len(set(row.values())) == 1
                a, b = row
                assert (a-b) % 3
            bound *= F(6*3**(j-i), 16)
        assert energy(xs, q) <= bound
    # A fourth moment over primitive characters via Ramanujan summation.
    xs = [r[0] for r in paths([quad(3)]*6)]
    q = 3**6
    sums = Counter((x+y) % q for x in xs for y in xs)
    assert energy(xs, q)-energy(xs, q//3) == F(sum(
        a*b*(q*(x == y)-(q//3)*((x-y) % (q//3) == 0))
        for x, a in sums.items() for y, b in sums.items()), len(xs)**4)
    # Exact collision and Jensen comparison under a common reveal.
    m = 4
    q = 3**m
    maps = {bits: word([1]*m, bits) for bits in product(range(2), repeat=m)}
    collision = 0
    for V in maps.values():
        z = V[0] % q
        rows = [Counter(), Counter()]
        for bits, U in maps.items():
            c = (ev(deriv(U), z)//q)*(V[1]//q) % q
            rows[bits[0]][c] += 1
            for y in (0, 1, 4, 17):
                Y = ((ev(V, y)-V[0])//q)*pow(V[1]//q, -1, q) % q
                assert (ev(U, ev(V, y) % (q*q))-ev(U, V[0])-q*q*c*Y) % (q**3) == 0
        tot = sum(x*x for x in (rows[0]+rows[1]).values())
        assert tot <= 2*sum(x*x for row in rows for x in row.values())
        collision += tot
    assert 0 < collision < len(maps)**3
    assert len({3*i % q for i in range(q)}) == q//3
    print("moments: 32 shifted schedules, carry energy, Taylor and collision", F(collision, len(maps)**3))



def phases():
    # Reverse stripping: check exact norm identity even for fractional coefficients.
    for bits in product((-1, 0, 1), repeat=5):
        if not any(bits):
            continue
        a = trim((0, bits[0]))
        for e, b in zip((2, 1, 2, 1, 1, 2), bits[1:]+(0, 0)):
            f = quad(3, e)[1]
            r = min(v(c, 3) for c in f if c)
            u = add(scale(comp(a, f), 3**e), (0, b))
            if len(a) > 1:
                expected = e+min(v(c, 3)+j*r for j, c in enumerate(a) if j and c)
                assert min(v(c, 3) for c in u[2:] if c) == expected
            a = u
        assert order(a, 3) < 0
    # Different outgoing degrees, mixed supports, and normalized degeneration.
    for ds in product((2, 3, 4), repeat=4):
        choices = [[k for k in range(1, 8) if k % d] for d in ds]+[range(1, 8)]
        for ks in product(*choices):
            assert len({k*prod(ds[:j]) for j, k in enumerate(ks)}) == 5
    for n in range(2, 9):
        for x in range(3**n):
            if x % 3 in (0, 1):
                y = x*(x-1)//3
                assert (x*x-x+3**n*x**3-3*y) % 3**n == 0
            if x % 3:
                assert pow(x, 2*3**(n-1), 3**n) == 1
    # Critical derivative of order d, difference interpolation, mass and content implication.
    divs = 0
    for d in range(1, 6):
        for nodes in (tuple(range(d+1)), tuple(1+9*i for i in range(d+1))):
            assert sum(F((d+1)*x**d, prod(x-y for y in nodes if y != x))
                       for x in nodes) == d+1
            divs += 1
        xs = [a[0] for a in paths([quad(3)]*9)]
        for h in range(1, 10):
            a = max(0, (h-v(d+1, 3)-1)//d)
            bad = [x for x in xs if (d+1)*x**d % 3**h == 0]
            assert len({x % 3**a for x in bad}) <= d
            assert len(bad)*2**a <= d*len(xs)
    for g in range(1, 8):
        w = word([1]*(g+1), [0]*(g+1))
        phi = add(scale(mul(w, w), F(1, 3**(g+1))), (0, 3**(g+2)))
        assert order(phi, 3) == g+1
    histograms = []
    for g in range(1, 7):
        es = ([1, 2]*3)[:g]
        t = sum(es)
        counts = Counter()
        for bits in product(range(2), repeat=g):
            w = word(es, bits)
            # cubic old phase: dominant Taylor coefficient norm is exact
            # after substitution by the normalized isometry.
            z = w[0]
            c = comp((0, 0, 0, 1), (z, w[1]))
            L = order(c, 3)-t
            a = cmod((0, 0, 0, 1), w, 3**20)
            if L+t < 20:
                assert order(a, 3) == L+t
            counts[min(6, L)] += 1
            for y in (0, 1, 5, 7):
                assert 3*ev(w, y)**2 % 3**min(6, L) == 0
            # Central character identity with an old linear test (support
            # rule is tested separately) and a next linear term.
            for y in (1, 2):
                R, n1, n2 = 5, t+5, 3
                wval = ev(w, y)
                raw = F(wval-z, 3**n1)+F(y, 3**n2)
                centered = F((wval-z)//3**t+3**(R-n2)*y, 3**R)
                assert raw == centered
        histograms.append(sorted(counts.items()))
    print("phases: 242 strips,", divs, "divided differences; capped cubic loss at gap 6", histograms[-1])


def dispersion():
    # For I of length <= Q test nearest-grid L2 and the exact second-modulus
    # Parseval/Cauchy inequality using centered counts in physical space.
    trials = 0
    for k in range(1, 6):
        Q = 3**k
        S = set(a[0] for a in paths([quad(3)]*k))
        assert all(x % 3 in (0, 1) for x in S)
        for R in (2, 4, 5, 8, 11, 25, 64):
            assert gcd(R, Q) == 1
            for j in range(k+1):
                d = 3**j
                u = F(R*d, Q)
                rs = [(d*a) % R for a in range(1, R)]
                assert sorted(rs) == list(range(1, R))
                assert sum(min(1, u/min(r, R-r))**2 for r in rs) <= 6*u
            for l in (-2*Q+1, -5, 0, 13):
                for length in (1, Q//2, Q):
                    T = {x*x % R for x in range(R)}
                    I = range(l, l+length)
                    c = Counter(x % R for x in I if x % Q in S)
                    count = sum(x % Q in S and x % R in T for x in I)
                    assert count == sum(c[t] for t in T)
                    avg = F(sum(c.values()), R)
                    assert (count-len(T)*avg)**2 <= len(T)*sum((c[t]-avg)**2 for t in range(R))
                    trials += 1
    assert F(1, 2) != F(1, 2)**2  # the {0,1} experiment
    print("dispersion: nearest-grid and filter checks", trials)


def block_data():
    A = (8, 11, 16, 13, 16, 11, 8, 13)
    def row(i):
        return (0, F(A[(i+1) % 8], A[i % 8]), F(1, A[i % 8]))
    def block(i, n):
        a = X
        for j in range(i, i+n):
            a = comp(row(j), a)
        return a
    tests = [(11, 0, 2, [2, 9]), (11, 2, 4, [4, 5]), (11, 6, 4, [1, 3, 6, 8]),
             (13, 0, 4, [4, 11]), (13, 4, 4, [6, 9])]
    for p, i, n, roots in tests:
        f, a = block(i, n), block(i, n-1)
        P = scale(f, p)
        candidates = [x for x in range(p) if mod(ev(a, x)+A[(i+n) % 8], p) == 0]
        assert [x for x in candidates if mod(ev(deriv(P), x), p)] == roots
        assert set(candidates)-set(roots) == ({10} if (p, i) == (11, 6) else set())
        for r in roots:
            check_iso(comp(f, (r, p)), p)
        if p == 11 and i == 6:
            assert {mod(ev(f, 10+11*k), 11) for k in range(11)} == {7}
        if p == 13:
            d = [mod(ev(deriv(P), x), p) for x in roots]
            dd = [mod(ev(deriv(deriv(P)), x), p) for x in roots]
            assert d == ([12, 1] if i == 0 else [2, 11])
            assert dd == ([6, 6] if i == 0 else [8, 8])
            assert {(-b*pow(a0, -2, p)) % p for a0, b in zip(d, dd)} == ({7} if i == 0 else {11})
            assert comp(P, (-A[i+1], -1)) == P
    assert 7*12*pow(3, -1, 13) % 13 == 2
    assert [x for x in range(16) if (x+11) % 16 == 8] == [13]
    check_iso(scale(add(comp(row(0), (13, 16)), (-1,)), F(1, 2)), 2)
    for i in (1, 3, 5, 7):
        B = A[(i+1) % 8]
        good = [x for x in range(1, B, 2)
                if mod(ev(row(i), x)+A[(i+2) % 8], 2*B) == B]
        assert good == ([7, 9] if B == 16 else [1, 7])
        for r in good:
            check_iso(scale(add(comp(block(i, 2), (r, B)), (-1,)), F(1, 2)), 2)
    assert comp(row(7), (1, 2)) == scale((9, 20, 4), F(1, 13))
    assert len(block(6, 2)) == 5 and mod(block(6, 2)[-1], 11)
    for n in range(1, 21):
        assert 4+sum(([3, 3, 2, 2]*n)[:-1]) == 10*n+2
        assert 2**(4*n-1)*2*2**n*4**(n-1)*4**n == 512**n//4
    print("alignment: 11 exceptional lift, 13 jets, dyadic pairs and terminal widths")


def log_bounds(x):
    # Positive x>=1, log x via 2*atanh((x-1)/(x+1)) with rational remainder.
    z = (F(x)-1)/(F(x)+1)
    assert 0 <= z < 1
    n = 100
    lo = 2*sum(z**(2*i+1)/(2*i+1) for i in range(n))
    return lo, lo+2*z**(2*n+1)/((2*n+1)*(1-z*z))


def exponents():
    r = 33
    B = F(169*sum(comb(66, r+i)*comb(66, r+j)
                  for i in range(-r, r+1) for j in range(-r, r+1)
                  if (13*i+2*j) % 169 == 0), 16**r)
    assert B == F(562385637059379684769356452933629117185, 2**128) < 4
    a, b = log_bounds(2)
    c, d = log_bounds(13)
    u, w = log_bounds(4/B)
    dlo, dhi = u/(396*d), w/(396*c)
    assert b/c-3*dlo/4 < F(269586, 10**6) < F(269602, 10**6) < (a/d-dhi)/(1-dhi)
    assert 2*dhi*d*5 < 40*a
    print("two-digit moment:", B, "; rational exponent separation verified")


def applications():
    T0 = quad(5)
    T1 = (5, scale(mul((0, -1, 1), (1, 5)), F(1, 5)), 1, (0, 1))
    # Test the actual integer iteration, not just inverse lifting.
    for ts in product((T0, T1), repeat=5):
        xs = exhaustive(ts)
        for start in (-3125, 0):
            got = []
            for x in range(start, start+3125):
                y = x
                for T in ts:
                    a = y*(y-1)*(1+5*y if T == T1 else 1)
                    if a % 5:
                        break
                    y = a//5
                else:
                    got.append(x-start)
            assert got == xs and len(xs) == 32
    # Sliding precision, exact factorial moments and sieve inversion.
    # Alternate ordinary and delayed ternary branches; sample adjacent and distant times.
    times = [0, 1, 3, 5, 6]
    ts = [quad(3, e) for e in (1, 2, 1, 2, 1, 2, 1, 1, 1, 1)]
    qs = [3**sum(t[2] for t in ts[i:]) for i in times]
    pp = paths(ts)
    vs = []
    for path in pp:
        flags = [(len(times)*((path[i]-j) % q) < q) for j, (i, q) in enumerate(zip(times, qs))]
        vs.append(flags)
    n = len(times)
    histo = Counter(map(sum, vs))
    fac = []
    for r in range(n+1):
        z = sum(sum(all(flags[i] for i in subset) for flags in vs)
                for subset in combinations(range(n), r))
        assert z == sum(comb(k, r)*count for k, count in histo.items())
        fac.append(z*factorial(r))
    for k in range(n+1):
        total = 0
        for j in range(n-k+1):
            total += (-1)**j*comb(k+j, k)*fac[k+j]//factorial(k+j)
            assert (-1)**j*(total-histo[k]) >= 0
        assert total == histo[k]
    # CRT graph: same local path for both coordinates, independent between primes.
    pairs = Counter()
    for a, b in product(paths([quad(3)]*4), paths([quad(5)]*4)):
        row = []
        for i in (0, 2):
            q, r = 3**(4-i), 5**(4-i)
            x = (a[i]*r*pow(r, -1, q)+b[i]*q*pow(q, -1, r)) % (q*r)
            assert (x % q, x % r) == (a[i], b[i])
            row.append(x)
        pairs[tuple(row)] += 1
    assert len(pairs) == 256 and all(z == 1 for z in pairs.values())
    assert len({x for x, _ in pairs}) == 256 and len({y for _, y in pairs}) == 16
    # Exact cyclic box, including wrap; Fejer triangle by difference counts.
    assert 0 < sum(x*2 < 15**4 and (y-200) % 225 < 60 for x, y in pairs) < 256
    for K in range(2, 12):
        c = Counter(i-j for i in range(K) for j in range(K))
        assert all(c[h] == K-abs(h) for h in range(-K, K+1)) and c[0] == K
    print("applications: 32 degree schedules, 256 CRT pairs; visits", sorted(histo.items()), "factorial sums", fac)




def additional_checks():
    # Singular leading digits: a ternary tree with an initial partial split.
    # Centers 0,1,3 mod 9.
    # Here only the digit lemma (metric tree, no polynomial assumption) is tested.
    centers = [0, 1, 3]
    assert len({c % 3 for c in centers}) == 2
    assert Counter(c % 3 for c in centers) == {0: 2, 1: 1}
    xs = [a+9*b+81*c for a, b, c in product(centers, repeat=3)]
    assert energy(xs, 729) <= energy(centers, 9)**3
    # Duplication, correlated fair choices and highly biased independent choices.
    for n in range(2, 9):
        pp = paths([quad(3)]*n)
        assert len({row[0] for row in pp if all(x % 3 == 0 for x in row[:-1])}) == 1
        same = [row for row in pp if len({x % 3 for x in row[:-1]}) == 1]
        assert len(same) == 2 and all(sum(x[i] % 3 for x in same) == 1 for i in range(n))
        delta = same[0][0]-same[1][0]
        assert pow(delta, -1, 3**n)*delta % 3**n == 1
        assert prod(1-F(1, 2**(i+4)) for i in range(n)) >= F(7, 8)
    assert F(1, 2)*(1-F(22, 7)**2*F(1, 144)) > F(2, 5)
    assert sum(x % 2 == 0 and x % 3 == 0 for x in range(2)) == 1
    # Old cubic transported across a gap, then any linear or quadratic added.
    # The inaccessible third-and-higher coefficient bounds all cancellation.
    max_loss = 0
    for n in range(1, 7):
        for bits in product((0, 1), repeat=n):
            w = word([1]*n, bits)
            a = cmod((0, 0, 0, 1), w, 3**20)
            a = (0,)+a[1:]
            h = order(a, 3)
            higher = min(v(x, 3) for x in a[3:] if x)
            assert h <= higher < 20
            # Worst cancellation at this precision achieved by explicit subtraction.
            old = scale(a, F(1, 3**h))
            B = scale(old[:3], -1)
            assert order(add(old, B), 3) == higher-h
            max_loss = max(max_loss, higher-h)
            # Taylor tail after rescaling relative to the last nonzero jet k0.
            # Add a fourth term to Phi=x^3+3x^4.  At z=0 the cubic survives.
            if not any(bits):
                jet = comp((0, 0, 0, 1, 3), (w[0], w[1]))
                assert v(jet[4], 3)-v(jet[3], 3) == n+1
    # Compare conditional gap-plus-independent-suffix averages to direct sampling.
    for g in range(1, 5):
        ts = [quad(3, e) for e in ([1, 2]*4)]
        tail = paths(ts[g:])
        L = sum(T[2] for T in ts[g:])
        split = Counter(row[0] for y in tail for row in paths(ts[:g], y[0], L))
        full = Counter(row[0] for row in paths(ts))
        assert split == full
        for h in range(1, 6):
            # b^2: the bad-gap event implies the derivative event for all tails.
            bad = 0
            for bits in product((0, 1), repeat=g):
                es = [t[2] for t in ts[:g]]
                t = sum(es)
                w = word(es, bits)
                b = comp((0, 0, 1), (w[0], w[1]))
                if order(b, 3)-t >= h:
                    bad += 1
                    assert all(2*ev(w, y[0]) % 3**h == 0 for y in tail)
            assert bad*len(tail) <= sum(2*x % 3**h == 0 for x in full)
    print("boundaries: partial splits, biased/correlated choices, projective loss", max_loss,
          "and conditional suffix laws")


if __name__ == "__main__":
    law_checks()
    geometry()
    moments()
    phases()
    dispersion()
    block_data()
    exponents()
    applications()
    additional_checks()
    print("All finite exact checks passed.")

