# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent exact finite probes for R10-RT-X. No project imports or writes."""
from fractions import Fraction as R
from math import gcd, isqrt, prod, lcm, factorial

if not __debug__:
    raise RuntimeError("enable assertions")


def digit(r):
    a, b = r.as_integer_ratio()
    n = isqrt(b // a)
    return n + (n*n*a < b)


def factors(v):
    assert v > 0
    out = {}
    p = 2
    while p*p <= v:
        if v % p == 0:
            out[p] = out.get(p, 0) + 1
            v //= p
        else:
            p += 1 if p == 2 else 2
    if v > 1:
        out[v] = out.get(v, 0) + 1
    return out


def squarepart(v):
    return prod(p**(a//2) for p, a in factors(v).items())


def exposure():
    seen = set()
    cuts = 0
    for B in range(50, 401):
        for A in range(1, (B-1)//49 + 1):
            if gcd(A, B) > 1:
                continue
            r, history, last = R(A, B), [B], None
            for _ in range(3):
                if not r:
                    break
                cuts += 1
                a, b = r.as_integer_ratio()
                n = digit(r)
                M, P = lcm(*history), prod(history)
                u, v = squarepart(a), squarepart(b)
                T = b // v**2
                C = a // u**2 * T
                unit = u*(M//(T*v))
                assert C*unit**2 == M*M*r
                E = 1
                rows = [factors(t) for t in history]
                orders = factors(b)
                for p, e in factors(M).items():
                    vals = [row.get(p, 0) for row in rows]
                    runner = (sorted(vals, reverse=True)+[0])[1]
                    gap = 0
                    if vals.count(e) > 1:
                        seen.add("tie")
                    elif vals[0] == e:
                        seen.add("seed")
                    else:
                        seen.add("root")
                        gap = e-runner
                        j = vals.index(e)
                        mod = p**(2*gap)
                        E *= p**gap
                        assert orders[p] == 2*e and gcd(unit, p) == 1
                        w = (M//history[j])*pow(unit, -1, mod) % mod
                        assert gcd(w, p) == 1 and (w*w+C) % mod == 0
                        if p == 2:
                            assert -C % (4 if gap == 1 else 8) == 1
                            if gap == 1 and -C % 8 == 5:
                                seen.add("only4")
                            if gap >= 2:
                                seen.add("high2")
                    k = orders.get(p, 0)
                    if k:
                        seen.add(k % 2)
                    assert k+k%2 <= 2*e <= sum(vals)+vals[0]+gap
                assert b % E**2 == M**2 % (b*T) == B*P*E % M**2 == 0
                assert a*T*(n-1)**2 < B*P*E
                if last:
                    m, bound = last
                    assert E % (M//m) == 0 and (n-1)**2 < M*M <= bound*E**2
                last = M, B*P*E
                history.append(n)
                r -= R(1, n*n)
    assert {0, 1, "tie", "seed", "root", "only4", "high2"} <= seen
    print("A1 exact local witnesses and transport:", cuts, "cuts")


def defects():
    for start, mode in [(R(1, 101), "one"), (R(1, 103), "zero"),
                        (R(1, 121), "hit"), (R(1, 121)+R(1, 2500), "hit")]:
        U, W = start.as_integer_ratio()
        rows = []
        for i in range(9):
            n = digit(R(U, W))
            assert U > 0 and n >= 11 and (not rows or n > rows[-1][2])
            lower = R(U, W)
            upper = lower + R(1, W*(n*n-1))
            assert R(1, n*n) <= lower < upper < R(1, (n-1)**2)
            assert digit(upper) == n
            hit = U*n*n == W
            if mode == "hit":
                assert hit == (i > 0 or start == R(1, 121))
                if start == R(1, 121):
                    assert U == 1 and n == 11**(2**i) and W == n*n
            if mode == "one" and i == 0:
                assert n == 11 and 101*upper < R(101, 100)
            eta = int(mode == "one" or (mode == "hit" and hit))
            rows.append((U, W, n, eta))
            U, W = U*n*n-W+eta, W*n*n
        for i, (a, b, n, h) in enumerate(rows[:-3]):
            Z = sum(R(b, t*t) for _, _, t, _ in rows[i:i+3])
            L = n*n*b*R(1, (rows[i+3][2]-1)**2)
            assert abs(n*n*(Z-a)-h) <= L + R(1, rows[i+1][2]**2-1)
            if i >= 2:
                for mult in (1, 2, 7):
                    assert abs(mult*Z-mult*a) < R(1, 2)
                    assert abs(mult*n*n*abs(Z-a)-mult*h) < R(1, 10)
    print("A2/C3: cell envelopes from cut zero, scaled defects and two repair starts")


def pairs():
    # Primitive Pythagorean triangles, including cancellation before reduction.
    cases = set()
    for t in range(4, 85):
        for s in range(1, t):
            if gcd(t, s) > 1 or (t-s)%2 == 0:
                continue
            hyp = t*t+s*s
            for w, b in ((hyp, t*t-s*s), (hyp, 2*t*s), (2*hyp, 2*(t*t-s*s))):
                for n in range(4, min(160, w//(w-b)+1)):
                    if w%n or n*(w-b) >= w:
                        continue
                    a = w//n
                    if gcd(a, b) > 1:
                        continue
                    v = isqrt(w*w-b*b)
                    m = digit(R(v*v, (b*n)**2))
                    e, ep = R(w-b, a), m-R(b*n, v)
                    J = 8*a*(w-b)*m*m-4*v*(w+b)*m+a*a*n**3+3*b*b*n
                    assert J > 0 and 2*J == a*a*e*(e*e+(4*ep-e*R(w-b, v))**2)
                    if gcd(n, b) > 1:
                        cases.add("cancel")
                        continue
                    H = gcd(w-b, w+b)
                    cases.add(H)
                    x, y = isqrt((w-b)//H), isqrt((w+b)//H)
                    k = 4*a*x*m//H-y**3
                    assert H*x*y == v and J % H**2 == 0
                    assert 2*a*J == H**3*(k*k+x**6)
    assert cases == {1, 2, "cancel"}
    # Independent loss substitution S=lambda+nu+tail, using basis evaluations.
    def raw(L, loss, nu, tail):
        S = loss+nu+tail
        m = 5*L/3+loss
        a = (L+3*S)/2
        e = 3*L-2*m
        ep = 3*m-2*(5*m/3+nu)
        return 2*a+3*e, 4*a+e+3*ep
    vectors = list(zip(*(raw(*(R(i == j) for i in range(4))) for j in range(4))))
    assert vectors == [(0, -3, 3, 3), (0, 3, 0, 6)]
    slope = sum(vectors[1])
    assert 3*R(16, 3)-R(3, 8) > 0 and R(1, 1024*slope) == R(1, 9216)
    print("B1: both H, cancellation, slope", int(slope), "rate", R(1, 1024*slope))


def iroot(n, k):
    # Newton upper iterates, followed by an integer certificate.
    x = 1 << ((n.bit_length()+k-1)//k)
    while True:
        y = ((k-1)*x+n//x**(k-1))//k
        if y >= x:
            assert x**k <= n < (x+1)**k
            return x
        x = y


def logbox(t):
    # 2 atanh(z), with the tail bounded by a geometric progression.
    z = (t-1)/(t+1)
    assert 0 < z < R(1, 2)
    lo = 2*sum(z**j/j for j in (1, 3, 5, 7))
    return lo, lo+2*z**9/(9*(1-z*z))


def delta_box(n):
    D = 1 << (n.bit_length()//2+32)
    f = iroot(D**9//n**4, 9)
    return R(f, D), R(f+1, D)


def budgets(block, x, k):
    b, n, m, z = block
    T, T1 = logbox(R(b*b, 16*n**3))
    L, L1 = logbox(R(m**3, n**5))
    V, V1 = logbox(R(z**3, m**5))
    g, g1 = logbox(R(k**3, 1024*x))
    dl, dh = delta_box(n)
    assert T > L1+V1 and V1*100 < L
    for lower, upper, target in (
            ((2*L-T1)/3, (2*L1-T)/3, R(16, 3)),
            (2*T-L1-2*V1-g1, 2*T1-L-2*V-g, R(3, 8))):
        assert target-R(1, 1000) < lower/dh <= upper/dl < target+R(1, 1000)
    assert 999 < 1000*3072*x*L <= 1000*3072*x*L1 < 1001
    assert 999 < 1000*4*k*V/(9*g1) <= 1000*4*k*V1/(9*g) < 1001


def local(c):
    assert c % 2048 == 1025
    k, x = c**3, (c**9-1)//1024
    a = (x**6+k*k)//2
    assert k**3-1024*x == gcd(8, a*x) == gcd(a, k*x) == gcd(k, x) == 1
    step = 8*a*x
    constraints = [(a, -x**4*pow(k, -1, a)), (8, 4-c), (x, -c)]
    y0 = sum(v*(step//p)*pow(step//p, -1, p) for p, v in constraints) % step
    # Convex (1+w)^(-rho), second derivative at most 2 throughout.
    rho, w = R(1, 3)+R(3, 2*k), R(1, 1024*x)
    lo = (R(x**9, 8)*(1-rho*w)-y0)/step
    hi = lo+R(x**9, 8*step)*w*w
    idx = (lo+R(1, 2))//1
    assert idx-R(1, 2) < lo <= hi < idx+R(1, 2)
    if c == 3073:
        assert 836 <= 1000*(lo%1) <= 1000*(hi%1) < 837 and idx == lo//1+1
    y = y0+idx*step
    assert all((y-v)%p == 0 for p, v in constraints)
    b = (y*y-x*x)//2
    n = digit(R(a*a, b*b))
    r = R(a*a, b*b)-R(1, n*n)
    assert r.as_integer_ratio() == ((x*y)**2, (b*n)**2)
    m = digit(r)
    z = digit(r-R(1, m*m))
    assert a*n-b == x*x and a*n+b == y*y and 4*a*x*m == y**3+k
    assert gcd(a, b) == gcd(n, b) == 1 and n%8 == 5 and m%2 == 1 and b%4 == 0
    assert 0 < n-R(b, a) == R(x*x, a) < 1
    assert 0 < m-R(b*n, x*y) == R(k*y+x**4, 4*a*x*y) < 1
    assert n < m < z
    block = (b, n, m, z)
    budgets(block, x, k)
    return block, x, k


def slack():
    a = R(5, 3)
    assert 1/(R(2, 3)*a) == R(9, 10)
    radical = R(3, 10)+R(9, 640)+R(3, 2)/a**14
    assert radical < R(32, 100)
    assert R(1, 2)-R(32, 100) > R(2, 15) > R(1, 9) > R(1, 12)
    assert R(3, 5)/4 > R(2, 15) and R(5, 6) > R(4, 9)
    # Reserve half the exponent for subpower losses. Excess grows by at
    # least 5/3 at each later offset in the same regime.
    for start, denom in ((3, 4), (6, 256), (20, 216)):
        excess = a**start/denom-R(1, 12)
        assert excess > 0 and a > R(start+1, start)
    # Exact inclusion-exclusion discrepancy on progression parameters.
    primes = [5, 13, 17, 29]
    density = prod(R(p-2, p) for p in primes)
    H = 3**len(primes)
    for length in (1, 30, 119, 2000):
        count = sum(gcd((4*i+2)**2+1, prod(primes)) == 1 for i in range(length))
        assert abs(count-length*density) <= H
        if length*density > H:
            assert count
    print("B3 radical exponent", radical, "uniform slack bases verified")


def rounded(x6, b, residue, count=1):
    # Select by searching both sides of the twelfth root.
    center = iroot(x6//1, 12)
    u = center - (center-residue)%4
    out = []
    for d in range(10000):
        v = u+4*((d+1)//2)*(-1 if d%2 == 0 else 1)
        n = v*v+1
        if gcd(n, b) == 1:
            out.append(n)
            if len(out) == count:
                return sorted(out)
    raise AssertionError("selection exhausted")


def bridge(b, p, s):
    qs = rounded(R(p**7*b*b, 16), b*p, 0, s+1)
    A = R(b*b, 16*p**3)
    assert A > 1 and len(set(qs)) == s+1
    for q in qs:
        B = R((b*p)**2, 16*q**3)
        assert A**2 < B**5 < A**3 and q**3 > p**5
    values = [R(b*b, p*p)+R(b*b, q*q) for q in qs]
    assert s*(values[0]-values[-1]) < R(1, 2)
    assert all((y-x)**6 > p**5 for x, y in zip(qs, qs[1:]))
    assert all((x-y)**2*p**3 > 4 for x, y in zip(values, values[1:]))
    excluded = set()
    for d in range(1, s+1):
        bad = {i for i, t in enumerate(values) if min(d*t%1, (-d*t)%1)**2*p**3 <= 1}
        assert len(bad) <= 1
        excluded.update(bad)
    assert len(excluded) < len(values)


def projection():
    # First preparation, T=1/10. Certify the nearest c by comparing N^9
    # with the image of both midpoints, not with an approximate logarithm.
    h = 1250
    b0 = 4**h
    terms = [R(-3, 5)**j/factorial(j) for j in range(22)]
    low = (b0//4)**10*sum(terms)
    high = low-(b0//4)**10*terms[-1]

    def ninth(q):
        return R((q**9-1)**108, 1024**108*64**9)

    c = 1025
    step = 2048
    while ninth(c+step-1024) < low:
        step *= 2
    while step >= 2048:
        if ninth(c+step-1024) < low:
            c += step
        step //= 2
    assert ninth(c-1024) < low < high < ninth(c+1024)
    (bs, ns, ms, zs), x, k = local(c)
    u = isqrt(isqrt(bs//b0)-1)
    u -= u%2
    u = min((u, u+2), key=lambda t: abs(b0*(t*t+1)**2-bs))
    base = u*u+1
    prep = base**2
    b = b0*prep
    assert prep%8 == 1 and (b0//4)**2 > prep**3
    T0, T1 = logbox(R(b0*b0, 16*prep**3))
    assert R(29, 100) < T0 <= T1 < R(31, 100)
    # t=1 mod base implements (17) since b0 is square.
    residue = 2+4*pow(-4, -1, base)
    t = residue+4*base*((isqrt(ns-1)-residue+2*base)//(4*base))
    n = t*t+1
    assert n%base == 2 and n%8 == 5 and n**3 > prep**5
    assert abs(R(n, ns)-1)**50 * ns**9 < 1
    dl, dh = delta_box(n)
    D = (dl+dh)/2
    m, = rounded(R(n**7*b*b, 16)*(1+16*D), b*n, 2)
    z, = rounded(R(m**7*b**4*1024*x, 256*n*k**3)*(1-3*D/8), b*n*m, 0)
    block = b, n, m, z
    assert m%8 == 5 and z%8 == 1
    for actual, ideal in zip(block, (bs, ns, ms, zs)):
        assert abs(actual-ideal)**15*ns**2 < ideal**15
    budgets(block, x, k)
    bridge(b*n*m, z, 9)
    # Pure scales, not orbits: expose dependence of the B5 coefficient.
    for Q in (4, 8):
        p, b, z = 7**18, Q*7**27, 7**50
        assert R(b*b*7**46, z*z) == Q*Q
    print("B2/B3/B5: certified nearest labels, first preparation h =", h,
          "c =", c, "and 10 choices vs 9 multipliers")


def sign(t, p):
    v = pow(t, (p-1)//2, p)
    assert v in (1, p-1)
    return 1 if v == 1 else -1


def split_primes():
    for p in range(293, 200000, 4):
        if all(p%j for j in range(3, isqrt(p)+1, 2)):
            yield p


def odd_root(v, p, exponent):
    v %= p**exponent
    w = next(i for i in range(1, p) if (i*i-v)%p == 0)
    m = p
    inv = pow(2*w, -1, p)
    while m < p**exponent:
        w += m*((v-w*w)//m*inv % p)
        m *= p
    assert (w*w-v)%m == 0
    return w


def two_root(v, e):
    assert v%8 == 1
    w = 1
    for j in range(3, e):
        if (w*w-v) % (2**(j+1)):
            w += 2**(j-1)
    assert (w*w-v)%2**e == 0
    return w


def marker(b, roots, old, pool):
    # Build a factored character witness by linear algebra over F_2.
    # This control tests history, not growth or the form t^2+1.
    targets = [2*(b//roots[j]) for p, j, e in old]
    def mask(nums):
        return sum((sign(v, p) < 0) << i
                   for i, (v, (p, j, e)) in enumerate(zip(nums, old)))
    anchor = next(p for p in pool if p%8 == 5)
    goal = mask(targets) ^ mask([anchor]*len(old))
    basis, answer = {}, {anchor}
    while goal:
        bit = goal.bit_length()
        if bit in basis:
            v, subset = basis[bit]
            goal ^= v
            answer ^= subset
            continue
        q = next(p for p in pool if p%8 == 1)
        v, subset = mask([q]*len(old)), {q}
        while v and v.bit_length() in basis:
            w, parts = basis[v.bit_length()]
            v ^= w
            subset ^= parts
        if v:
            basis[v.bit_length()] = v, subset
    n = prod(answer)
    assert n%8 == 5 and mask([n]*len(old)) == mask(targets)
    return {p: 1 for p in answer}


def history():
    marks = (1, 21, 43)
    h = 6
    pool, old = split_primes(), []
    ns, bs, fs = [], [4**h], [(2**h+3)**2]
    assert fs[0]%16 == 9
    for j in range(marks[-1]+1):
        b = bs[j]
        if j in marks:
            dec = marker(b, ns, old, pool)
        else:
            want = 5 if j-1 in marks else 1
            p = next(p for p in pool if p%8 == want)
            power = 2 if j+1 in marks else (64 if j >= 7 and want == 1 else 1)
            dec = {p: power}
        n = prod(p**v for p, v in dec.items())
        assert n%8 == (5 if j in marks or j-1 in marks else 1) and gcd(n, b) == 1
        old.extend((p, j, e) for p, e in dec.items())
        ns.append(n)
        fs.append(fs[-1]*n*n-b*b)
        bs.append(b*n)
        assert fs[-1] > 0 and gcd(fs[-1], bs[-1]) == 1
    def jac(x, start, end):
        return prod(sign(x, p)**e for p, j, e in old if start <= j < end)
    assert digit(R(fs[0], bs[0]**2)) < ns[0]
    checks = 0
    for t in marks:
        F, n, b = fs[t], ns[t], bs[t]
        assert F*n*n%16 == 1 and jac(b, t, t+1) == 1
        alpha = two_root(F, 24)
        if alpha*n%8 > 1:
            alpha = -alpha
        for s in (-1, 1):
            two_root(alpha*n+s*b, 24)
        for p, j, e in old:
            if j >= t:
                continue
            assert (F+(b//ns[j])**2)%p**(2*e) == 0
            assert sign(n, p) == sign(2*(b//ns[j]), p)
            # Check existence of both character options for t^2+1.
            assert any(pow(u*u+1, (p-1)//2, p) == p-1 for u in range(p))
            a = odd_root(F, p, 2*e+1)
            for s in (-1, 1):
                odd_root(a*n+s*b, p, 2*e+1)
        for i in marks:
            if i >= t:
                continue
            U, V = prod(ns[i:t]), prod(ns[i+1:t+1])
            assert U%8 == 1 and b == bs[i]*U
            assert F == fs[i]*U*U-sum((b//v)**2 for v in ns[i:t])
            assert jac(bs[i], i+1, t+1) == jac(2, i, t) == 1
            for p, j, e in old:
                if j < i:
                    assert sign(V, p) == 1 and (F-fs[i]*U*U)%p**(2*e) == 0
                    odd_root(V, p, 2*e+1)
                    checks += 1
    print("B4: all marker pairs", marks, "old-prime checks", checks)


def harmonic():
    # Check the actual weighted sum and its majorant for signed shifts.
    X = 90
    shifts = (R(0), R(-5, 4), R(13, 72), R(-1, 25), R(7, 2*3*5*7*11))
    seen, tests = set(), 0
    for r in shifts:
        S = r.denominator
        def strip(n):
            while gcd(n, S) > 1:
                n //= gcd(n, S)
            return n
        weight, majorant = R(0), R(0)
        tau_max = 1
        triples = set()
        for N in range(2, X+1):
            for l in range(1, N):
                d = gcd(l, N)
                a, b = l//d, N//d
                c = gcd(d*d, a*a+b*b)
                M = 1
                for p, v in factors(c).items():
                    seen.add((p == 2, v%2))
                    if p == 2:
                        assert v == 1
                    M *= p**((v+1)//2)
                pair = R(N*N+l*l, N*N*l*l)
                h = d//M
                assert M*h == d and pair.denominator*c == (a*b*d)**2
                assert squarepart(pair.denominator) == a*b*h
                triples.add((a, b, c, h))
                tau_max = max(tau_max, prod(v+1 for v in factors(a*a+b*b).values()))
                den = (r+pair).denominator
                if r+pair == 0:
                    assert den == 1
                    seen.add("zero")
                f = squarepart(den)
                g = strip(a)*strip(b)*strip(h)
                assert f%g == 0
                weight += R(1, f)
                majorant += R(1, g)
                tests += 1
        assert len(triples) == X*(X-1)//2
        assert weight <= majorant <= tau_max*sum(R(1, strip(u)) for u in range(1, X+1))**3
    assert seen == {"zero", (True, 1), (False, 1), (False, 0)}
    print("C1: pair/shift checks including zero", tests)


def heights():
    X = Y = 216
    Z = 6
    assert Z**3 == Y
    # Enumerate every greedy word backwards, retaining only the last
    # boundary comparison needed on prepending one more root.
    found = set()
    lengths = set()
    def prepend(first, tail, size):
        lengths.add(size)
        if tail.denominator <= Y:
            assert tail not in found
            found.add(tail)
        for n in range(8, first):
            if tail >= R(2*n-1, (n*(n-1))**2):
                break
            prepend(n, tail+R(1, n*n), size+1)
    for n in range(8, X+1):
        prepend(n, R(1, n*n), 1)
    forward, all_seeds = set(), 0
    for b in range(1, Y+1):
        for a in range(1, (b-1)//49+1):
            if gcd(a, b) > 1:
                continue
            all_seeds += 1
            seed = r = R(a, b)
            prev = 0
            while r:
                n = digit(r)
                assert n > prev
                if n > X:
                    break
                r -= R(1, n*n)
                prev = n
            if not r:
                forward.add(seed)
    assert forward == found and max(lengths) >= 3
    big = {u for u in found if squarepart(u.denominator) > Z}
    assert big and found-big
    assert len(big) <= sum(Y*(Y//(j*j)) for j in range(Z+1, isqrt(Y)+1))
    assert len(found-big) <= Z*sum(R(1, squarepart(u.denominator)) for u in found)
    raw = lambda t: sum((b-1)//49 for b in range(1, t+1))
    assert 0 < raw(Y)-sum(raw(Y//d) for d in range(2, Y+1)) <= all_seeds
    print("C2: X=Y=216, terminated within cap / reduced", len(found), "/", all_seeds,
          "word lengths", sorted(lengths))


if __name__ == "__main__":
    exposure()
    defects()
    pairs()
    for label in (1025, 3073, 5121):
        local(label)
    print("B2: 3 nearest CRT pairs; c=3073 differs from floor by one step")
    slack()
    projection()
    history()
    harmonic()
    heights()
    print("R10-RT-X PASS (finite probes only)")
