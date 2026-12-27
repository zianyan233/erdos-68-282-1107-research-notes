# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""[EXACT COMPUTATION] Finite consistency tests for R11-A, not a proof by sampling."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

CASES = ((3, 1), (5, 1), (7, 1), (3, 2), (11, 1), (13, 1), (17, 1),
         (5, 2), (3, 3), (7, 2), (3, 4), (5, 3), (3, 5), (257, 1))
SIGNS = (-1, 1)


def words(m):
    return list(product(SIGNS, repeat=m))


def vp(x, p):
    assert x
    n = 0
    while x % p == 0:
        x //= p
        n += 1
    return n


def plog(x, p, digits):
    """Log(1+z) modulo p**digits; for n>=2*digits, n-v_p(n)>=digits."""
    mod = p**digits
    z = (x - 1) % mod
    assert z % p == 0
    total = 0
    for n in range(1, 2 * digits):
        a = p**vp(n, p)
        num = pow(z, n, mod * a)
        assert num % a == 0
        t = (num // a) * pow(n // a, -1, mod)
        total += t if n % 2 else -t
    return total % mod


def thresholds(q):
    ell = 2
    while 2**ell <= q*q:
        ell *= 2
    d = 2 * q.bit_length()
    assert 2**(ell//2) < q*q < 2**ell and 2**(d-2) < q*q < 2**d
    assert (ell <= q-1) == (q >= 9)
    assert (d <= q-1) == (q >= 7)
    # Store 2**(2*p_b) as a rational, including the CS upper bound for odd b.
    even = {2: Fraction(q*q, 4)}
    for r in range(2, 2*ell+2):
        if r % 2:
            # 2**(4*p_r) upper bound, avoiding square roots
            twice = even[r-1] * even[r+1]
        else:
            twice = even[r]**2
        goal = max(Fraction(1), Fraction(q*q, 4**r))
        assert max(1, Fraction(twice, q*q)) <= goal
        even[2*r] = goal
    assert even[ell] == even[d] == 1
    return ell, d


def groups(p, e):
    q = p**e
    g = 1 - 4*q
    for l in range(1, 6):
        mod = q**l
        size = q**(l-1)
        log = lambda z: plog(z, p, e*l)
        assert log(g*(1+q)) == (log(g)+log(1+q)) % mod
        if l > 1:
            assert vp(log(g), p) == e
        assert pow(g, size, mod) == 1
        if size > 1:
            assert pow(g, size//p, mod) != 1
        for t in range(e):
            stab = p**min(t, e*(l-1))
            orbit = size//stab
            assert orbit * (q*q//p) >= mod
            for unit in (1, 2, q+1):
                h = (p**t * unit) % mod
                assert h % q
                assert (pow(g, orbit, mod)-1)*h % mod == 0
                if orbit > 1:
                    assert (pow(g, orbit//p, mod)-1)*h % mod != 0
                if size <= 350:  # only small unit groups, never a large shell
                    assert sum(h*q*j % mod == 0 for j in range(size)) == stab


class Branches:
    """A=-1 for the square-root model (original admissible iff e even).
    For the asymmetric example d=2, c3=2+s, c4=1+s.
    """
    def __init__(self, p, e, root=False):
        self.p, self.e, self.q, self.root = p, e, p**e, root

    def unit(self, mod):
        return pow(-2, -1, mod) if self.root else 2

    def jet(self, word, x, m):
        # W(x) and W'(x)/u**len(W); no precision lost to division by q.
        mod = self.q**m
        half = (mod+1)//2
        u = self.q * self.unit(mod) % mod
        slope = 1
        for s in reversed(word):
            z = u*x % mod
            if self.root:
                val, r = (1+z*z) % mod, 1
                for _ in range((m+1).bit_length()):
                    r = (r + val*pow(r, -1, mod))*half % mod
                assert (r*r-val) % mod == 0 and r % self.q == 1
                y = (z+s*r) % mod
                assert (1-y*y-self.q*x*y) % mod == 0
                fac = 1+s*z*pow(r, -1, mod)
            else:
                z2 = z*z % mod
                fac = 1+s*z+z2*(3*(2+s)+4*(1+s)*z)
                y = (s+z+z2*(s*half+z*((2+s)+(1+s)*z))) % mod
            x, slope = y, slope*fac % mod
        return x, slope

    def output(self, word, x, m):
        n = len(word)
        z = self.jet(word, x, m+n)[0] - self.jet(word, 0, m+n)[0]
        assert z % self.q**n == 0
        mod = self.q**m
        return z//self.q**n * pow(self.unit(mod), -n, mod) % mod

    def angle(self, word, x, m):
        return plog(self.jet(word, x, m)[1], self.p, self.e*m)

    def tune(self, a, r):
        return (1, -1)*r + (1,)*(3*a+2*self.q**(a-1)-2*r)


def rectangles(f):
    p, e, q = f.p, f.e, f.q
    opposite = f.jet((1,), 1, 4)[0] + f.jet((-1,), -1, 4)[0]
    assert (opposite % q**4 == 0) == f.root
    count = 0
    for a in range(4):
        for suffix in words(a):
            w = (1, -1, 1) + suffix
            z = (-1, 1, -1) + suffix
            m = a+5
            diff = lambda x: (f.angle(w, x, m)-f.angle(z, x, m)) % q**m
            for t in sorted({0, 1, e, 2*e+1}):
                assert vp((diff(1+p**t)-diff(1)) % q**m, p) == e*(a+1)+t
                count += 1
    # True high-digit tables with a fixed reference, two lanes, later
    # changes beyond the short future, and a nonzero other-lane term.
    R, width = 2, 5
    for j, r, s in product((1, 2), range(R), range(R)):
        m = j+width
        ref = (1,)*m
        change = lambda l: (1,)*(m-l-1)+(-1,)+(1,)*l
        future = lambda l: (1,)*l+(-1,)+(1,)*(m-l-1)

        def entry(w, v):
            x = f.jet(v, 0, m)[0]
            d = f.angle(w, x, m)-f.angle(w, 0, m)
            d -= f.angle(ref, x, m)-f.angle(ref, 0, m)
            assert d % q**j == 0
            return d//q**j % q**width

        def delta(l, b):
            w = change(j+l)
            v = future(b)
            assert entry(w, v) == entry(w, v[:width]+(-1,)*j)
            return entry(w, v)-entry(w, ref)

        x = (delta(r, s)-delta(r, R)) % q**width
        order = q**(width-r-1-s)
        assert vp(x, p) == e*(r+1+s) and x % q == 0
        assert x*order % q**width == 0 and x*(order//p) % q**width != 0
        count += 1
    return count


def jets_and_collisions(f, m=4):
    q, u = f.q, f.q*f.unit(f.q**2)
    prefix = (1, -1, -1)
    for w in words(4):
        h = sum(i*j for i, j in zip(w, w[1:]))
        for x in (-1, 1, 2):
            y = f.output(w, x, 2)
            assert (2*y-2*(1+u*h)*x-u*w[-1]*x*x) % q**2 == 0
            slope = f.jet(prefix+w, 0, m)[1]
            shape = f.output(w, x, m)*pow(f.jet(w, 0, m)[1], -1, q**m)
            assert (f.output(prefix+w, x, m)-slope*shape) % q**m == 0
    mass, seen = 0, {}
    blocks = words(m)
    for v in blocks:
        x = f.jet(v, 0, m)[0]
        slopes = [f.jet(prefix+w+v, 0, m)[1] for w in blocks]
        mass += sum(n*n for n in Counter(slopes).values())
        for i in range(len(blocks)):
            for j in range(i):
                if slopes[i] == slopes[j]:
                    a = next(a for a in range(m) if blocks[i][-a-1] != blocks[j][-a-1])
                    residue = x % q**(m-a-1)
                    assert seen.setdefault((i, j), residue) == residue
    assert Fraction(mass, 2**(3*m)) <= Fraction(m+1, 2**m)


def programming(f, a):
    q = f.q
    prefix = (-1, -1, 1)
    mod = q**a
    rows = {}
    for r in range(a, a+q**(a-1)):
        w = prefix+f.tune(a, r)
        assert w[-a:] == (1,)*a and len(w) == len(prefix)+3*a+2*q**(a-1)
        rows[f.jet(w, 0, a)[1]] = w
    assert set(rows) == set(range(1, mod, q))
    ratio = list(rows)
    step = ratio[1]*pow(ratio[0], -1, mod) % mod
    assert (step-1+4*q*f.unit(mod)) % q**2 == 0
    assert all((x*step-y) % mod == 0 for x, y in zip(ratio, ratio[1:]))
    for v in words(a):
        x = f.jet(v, 0, a)[0]
        total = (q-1)*f.output(rows[1], x, a)+f.output(rows[(1-q) % mod], x, a)
        assert total % mod == 0
    return len(rows)


def digits(q):
    # Pure columns are unique at all k<q. At k=q a zero residue
    # admits exactly the two pure columns, even when e>1.
    for k in range(1, q+1):
        counts = [(2*r-k) % q for r in range(k+1)]
        assert len(set(counts)) == min(k+1, q)
        if k == q-2:
            assert 0 not in counts
        if k < q:
            assert counts.count(counts[0]) == counts.count(counts[-1]) == 1
        else:
            assert [r for r, v in enumerate(counts) if not v] == [0, q]
    assert 2**(q-1) > q and 2**q > 2*q


def controller(q):
    for k in (q, q+1):
        fillers = {2*i+j for i in range(2) for j in range(k-3)}
        assert fillers == set(range(k-1))
        for j in range(q):
            allowed = {b for b in (0, 1, 2) if any((b+x) % q == j for x in fillers)}
            assert allowed == ({0, 1, 2} if k == q+1 else
                               {0, 2} if not j else {0, 1} if j == 1 else
                               {1, 2} if j == q-1 else {0, 1, 2})
        for j in range(1, q):
            assert any(1 <= j-b <= q-3 for b in range(k-(q-2)+1))
    for z, tau in product(range(q), SIGNS):
        if (z+2*tau) % q:
            for b in range(q):
                assert any((b-o*(z+tau)-tau*o) % q for o in SIGNS)
    # The path 2,4,...,-2 visits every nonzero parking position.
    assert {2*i % q for i in range(1, q)} == set(range(1, q))
    for b in range(q):
        assert any(2 <= (b-2*o) % q <= q-2 for o in SIGNS)
        for z in (1, 3):
            assert any((b-o*z) % q for o in SIGNS)
        assert any(1 <= (b-2*o) % q <= q-3 for o in SIGNS)
    # Triangular schedule: changing one digit by 2*d is transitive.
    for d in (1, 2, q-1):
        assert {2*d*i % q for i in range(q)} == set(range(q))


def adjacent_switches(f):
    """Two consecutive digit positions, one switch each, after first tuning.
    Use r2=2 and split at N (no padding); precision two still survives.
    """
    q, u = f.q, 2*f.q
    assert not f.root
    n2 = 1+3*3+2*q**2
    N = n2+1
    M = q**(N+2)
    # Representatives of a realizable first tuning modulo q**(N+2).
    common = (1,)*(N+2)
    norm = pow(f.jet(common, 0, N+2)[1], -1, M)
    factors = (1+u**N, 1)
    paths = []
    for i, s in enumerate((1, -1)):
        target = 1+u**2 if i == 0 else 1
        choices = [(s,)+f.tune(3, r) for r in range(3, 3+q**2)]
        w, = [w for w in choices
              if (norm*f.jet(common+w, 0, 3)[1]-target) % q**3 == 0]
        assert len(w) == n2
        paths.append(w)
    centers, maps = {}, set()
    for first, second in product(range(2), repeat=2):
        center, ordered = 0, [None]*2
        for i in range(2):
            w = paths[i]+((1, -1)[i ^ second],)
            x = f.jet(w, 0, N+2)[0]
            factor = factors[i ^ first]
            center += factor*norm*f.output(common, x, N+2)
            ordered[i ^ second] = tuple(
                (factor*norm*f.output(common+w, z, 2)) % q**2 for z in (-1, 1, 2))
        centers[first, second] = center % M
        maps.add(tuple(ordered))
    assert len(maps) == 1
    assert len({z % q**N for z in centers.values()}) == 1
    for b in range(2):
        assert (centers[1, b]-centers[0, b]+2*u**N) % q**(N+1) == 0
        assert (centers[b, 1]-centers[b, 0]+2*u**(N+1)) % M == 0
    return N


def ledger(f):
    """Finite stationary cyclic pair, exact entropy via 2**(period*H)."""
    n, depth, w = 307, 4, 2
    q = f.q
    symbols = [SIGNS[pow(17, i, 1009) % 2] for i in range(n)]

    def block(i, length):
        return tuple(tuple(symbols[(i+j+off) % n] for j in range(length))
                     for off in (0, 53))

    def correction(P, V, m):
        if not m:
            return 0
        def term(a, b):
            x = f.jet(b, 0, m)[0]
            return f.angle(a, x, m)-f.angle(a, 0, m)
        return (term(P[0], V[0])-term(P[1], V[1])) % q**m

    angles = [0]
    for i in range(n):
        step = correction(block(i-depth, depth), block(i, 1), depth)
        angles.append((angles[-1]+step) % q**depth)
    assert angles[-1] == 0  # second lane is a time translate
    P, V, c, T = {}, {}, {}, {}
    for j in range(depth+1):
        P[j] = [block(i-j, j) for i in range(n)]
        V[j] = [block(i, j) for i in range(n)]
        c[j] = [x % q**j for x in angles[:n]]
        T[j] = [(a+correction(p, v, j)) % q**j for a, p, v in zip(c[j], P[j], V[j])]
        if j:
            for i, (s, t) in enumerate(V[j]):
                assert T[j][i] % q**(j-1) == T[j-1][i]
                assert (T[j][i]+f.angle(s, 0, j)-f.angle(t, 0, j)
                        -angles[(i+j) % n]) % q**j == 0

    def H(*cols):
        return Fraction(n**n, prod(t**t for t in Counter(zip(*cols)).values())) if cols else Fraction(1)

    def cond(a, *cols):
        return Fraction(H(a, *cols), H(*cols))

    def info(a, b, *cols):
        return Fraction(cond(a, *cols), cond(a, b, *cols))

    X = {j: list(zip(P[j], c[j])) for j in P}
    A = {j: cond(c[j], P[j]) for j in P}
    v = V[depth]
    assert A[depth] == cond(T[depth], v) > 1
    cost = leak = chain = lower = Fraction(1)
    for j in range(0, depth, w):
        t = j+w
        d = info(c[j], P[t], P[j])
        g = info(T[t], P[t], X[j], v)
        loss = info(c[t], v, X[j], P[t])
        joint = info(X[t], v, X[j])
        assert min(d, g, loss) >= 1 and joint >= loss
        assert cond(T[t], X[j], v) == Fraction(g*A[t]*d, A[j]*loss)
        chain *= cond(T[t], T[j], v)
        lower *= cond(T[t], X[j], v)
        cost *= d*g
        leak *= joint
    assert chain == A[depth] and lower <= chain
    assert cost <= leak == info(X[depth], v)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for q in range(3, 4096, 2):
        thresholds(q)
    for q in (3, 5, 7, 9, 17, 257):
        print("q, L, D:", q, *thresholds(q))
    for q in (3, 5):
        assert any(all(not 1 <= (b-2*o) % q <= q-3 for o in SIGNS) for b in range(q))
    count = periods = 0
    for p, e in CASES:
        groups(p, e)
        q = p**e
        digits(q)
        if q >= 7:
            controller(q)
        for root in (False, True):
            f = Branches(p, e, root)
            count += rectangles(f)
            jets_and_collisions(f)
            if q <= 27:
                periods += programming(f, 2)
            if q <= 9:
                periods += programming(f, 3)
    print("prime powers:", len(CASES), "rectangle checks:", count, "tuned slopes:", periods)
    for p, e in ((7, 1), (3, 2), (11, 1)):
        f = Branches(p, e)
        ledger(f)
        print("cyclic ledger and adjacent switches: q =", f.q, "N =", adjacent_switches(f))
    print("[EXACT COMPUTATION] PASS: finite checks only")


if __name__ == "__main__":
    main()
