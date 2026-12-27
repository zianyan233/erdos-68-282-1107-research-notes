# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Exact finite probes, not proofs of compactness or asymptotic decay."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb


def bits(n):
    return product(range(2), repeat=n)


def order(z, p, cap):
    i = 0
    while i < cap and not z % p:
        i += 1
        z //= p
    return i


def bridge_probe():
    # Two inverses of x(x-1)(x-4)/27 on 27 Z_3 and 1+9 Z_3.
    # The inverse tables also give the derivative with its own scale removed.
    mod = 81
    tables = [{}, {}]
    for z in range(mod):
        vals = [z * (27*z-1) * (27*z-4), (1+9*z)*z*(3*z-1)]
        ds = [3*27**2*z*z - 270*z + 4, 81*z*z - 12*z - 1]
        for a in range(2):
            x = a + (27 if not a else 9)*z
            assert x*(x-1)*(x-4) == 27*vals[a]
            tables[a][vals[a] % mod] = x % mod, pow(ds[a], -1, mod)
    assert all(len(d) == mod for d in tables)

    @lru_cache(None)
    def jet(path, y):
        if not path:
            return y, 1
        x, d = jet(path[1:], y)
        z, t = tables[path[0]][x]
        return z, t*d % mod

    # Slot alternatives genuinely have a nonconstant ratio on these residues.
    ratios = {jet((0, 0), y)[1]*pow(jet((1, 1), y)[1], -1, mod) % mod
              for y in range(mod)}
    assert len(ratios) > 1

    def wt(i, src, dst):
        u = 1 + (2*i+src) % 4
        return u if not dst else 5-u

    def weight(path):
        z = 1
        for i, a in enumerate(path):
            z *= wt(i, path[i-1] if i else 0, a)
        return z

    # Exterior 0,3..6,9..12. The first slot needs only one left neighbor.
    starts = (1, 7)
    def local(path, i):
        a, b, c, d = path[i-1:i+3]
        return wt(i, a, b)*wt(i+1, b, c)*wt(i+2, c, d)

    def flip(path, i):
        b = 1-path[i]
        return path[:i]+(b, b)+path[i+2:]

    def reveal(path):
        s = list(path)
        for i in starts:
            if s[i] == s[i+1]:
                s[i:i+2] = [2, 2]
        return tuple(s)

    @lru_cache(None)
    def futures(last):
        # All genuine stopped middles have at least four digits.
        return [(jet((a, b), 0)[0], wt(13, last, a)*wt(14, a, b))
                for a, b in bits(2)]

    groups = defaultdict(list)
    for p in bits(13):
        groups[reveal(p)].append((p, weight(p)))
    assert sum(sum(z for _, z in v) for v in groups.values()) == 5**13
    direct = F()
    pinned = F()
    diagonal = F()
    coupled = F()
    unequal = F()
    balanced = F()
    changed = F()
    pin_ratios = {}
    histories = 0
    for key, choices in groups.items():
        total = sum(z for _, z in choices)
        support = {sum(p) for p, _ in choices}
        assert len(support) <= 1+key.count(2)//2
        for y, w in futures(key[-1]):
            hist = Counter()
            for p, z in choices:
                hist[(39-sum(p), jet(p, y)[1])] += z
            direct += F(w*sum(z*z for z in hist.values()), total*5**15)
        for p, z in choices:
            for q, u in choices:
                histories += 1
                pair = F(z*u, total*5**13)
                coupled += pair
                # The independent second draw costs only pinned interfaces.
                cond = F(1)
                for i in starts:
                    if key[i] == 2:
                        cond *= F(local(q, i), local(q, i)+local(flip(q, i), i))
                assert pair == F(z, 5**13)*cond
                # Unpin positions 4,5,10,11. Check the exact density, not
                # just the marginals of each free string.
                pins = tuple((p[j], q[j]) for j in (0, 1, 2, 3, 6, 7, 8, 9, 12))
                free_product = local(p, 4)*local(p, 10)
                ratio = pair/free_product
                assert pin_ratios.setdefault(pins, ratio) == ratio
                if p == q:
                    diagonal += pair
                if not sum(p) == sum(q):
                    unequal += pair
                    continue
                if not p == q:
                    balanced += pair
                for y, w in futures(p[-1]):
                    same = jet(p, y)[1] == jet(q, y)[1]
                    if not p == q:
                        j = max(i for i in starts if not p[i:i+2] == q[i:i+2])+2
                        assert p[j:] == q[j:]
                        after = jet(p[j:], y)[0]
                        assert same == (jet(p[:j], after)[1] == jet(q[:j], after)[1])
                    if same:
                        pinned += pair*F(w, 25)
                        if not p == q:
                            changed += pair*F(w, 25)
    assert coupled == 1 and pinned == direct == diagonal+changed
    assert 0 < unequal < 1 and 0 < balanced < 1
    assert 0 < changed < balanced
    assert changed == F(17794584, 5908203125)
    assert direct == F(4430103509, 5908203125)
    assert histories == len(pin_ratios)*16
    print("Bridges: groups, coupled pairs, pinned classes, Gamma:",
          len(groups), histories, len(pin_ratios), direct)


def conv(a, b):
    n = len(a)
    out = [0]*n
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                out[(i+j) % n] += u*v
    return out


def mismatch(hist, p):
    step = len(hist)//p
    return sum(max(0, z-hist[i-step]) for i, z in enumerate(hist))


def carries():
    assert mismatch([1, 1, 0, 0, 0], 5) == 1
    assert mismatch([1, 0, 1, 0, 0], 5) == 2
    checks = 0
    for n in range(1, 5):
        m = 3**n
        for cut in (False, True):
            a = [0]*m
            for path in bits(n):
                if cut and path[0]:
                    continue
                x, w = 0, 1
                for j, b in enumerate(path):
                    w *= 1 + (b == (path[j-1] if j else 1))
                    x += 2*b*3**j
                a[x] = w
            hist = [1]+[0]*(m-1)
            for k in range(1, 6):
                hist = conv(hist, a)
                assert sum(hist) == sum(a)**k
                low = [sum(hist[i::m//3]) for i in range(m//3)]
                shell = m*sum(z*z for z in hist)-(m//3)*sum(z*z for z in low)
                # At p=3 each primitive squared shift factor equals three.
                change = [z-hist[i-m//3] for i, z in enumerate(hist)]
                assert m*sum(z*z for z in change) == 3*shell
                t = mismatch(hist, 3)
                assert 2*t == sum(map(abs, change))
                assert (2*t)**2 <= 3*shell
                assert (t == 0) == (shell == 0)
                if n <= 3 and k <= 3:
                    # Independently run the digit carries on tuples.
                    poss = [(i, z) for i, z in enumerate(a) if z]
                    bins = [0]*m
                    for links in product(poss, repeat=k):
                        c, x, mass = 0, 0, 1
                        for _, u in links:
                            mass *= u
                        for j in range(n):
                            c, digit = divmod(c+sum(i//3**j % 3 for i, _ in links), 3)
                            x += digit*3**j
                        bins[x] += mass
                    assert hist == bins
                checks += 1
    assert mismatch([3]*27, 3) == 0
    # At depth one over F_2 each probability law has rational
    # primitive modulus, so test (11) directly without roots.
    for u in range(9):
        a = [u, 8-u]
        hist = [1, 0]
        for k in range(1, 6):
            hist = conv(hist, a)
            t = mismatch(hist, 2)
            bk = abs(a[0]-a[1])**k
            assert t*t <= 2*bk*bk and bk <= t
            if not u:
                assert (2*t)**2 > 2*bk*bk
    print("Carry and primitive energy checks:", checks)


def mul(a, b, length, mod):
    out = [0]*length
    for j, z in enumerate(a[:length]):
        if z:
            for i, w in enumerate(b[:length-j]):
                out[i+j] += z*w
    return [z % mod for z in out]


def inverse_series(poly, root, rhs, length, mod):
    # Solve poly(u) = rhs in truncated power series at u(0)=root.
    d = sum(j*c*root**(j-1) for j, c in enumerate(poly) if j)
    inv = pow(d, -1, mod)
    u = [root]+[0]*(length-1)
    for k in range(1, length+1):
        val = [0]*k
        for c in reversed(poly):
            val = mul(val, u, k, mod)
            val[0] = (val[0]+c) % mod
        if k > 1:
            u[k-1] = (rhs[k-1]-val[-1])*inv % mod
        else:
            assert val[0] == rhs[0] % mod
    val = [0]*length
    for c in reversed(poly):
        val = mul(val, u, length, mod)
        val[0] = (val[0]+c) % mod
    assert val == [z % mod for z in rhs]
    return u


def deriv(a, mod):
    return [j*z % mod for j, z in enumerate(a) if j]


def shifts17():
    first = F(-20, 3)
    assert F(2*10, -3) == first
    assert F(6*(-60), -3)-first**2 == F(680, 9)
    assert F(24*460, -3)-3*first*120+2*first**3 == F(-50560, 27)
    assert 680 % 17 == 0 and 25280 % 17 and 67 % 17
    seen = Counter()
    for g in range(1, 6):
        cap = 3*g+5
        m = 17**cap
        # Work with -6P; scalar factors do not affect the split.
        poly = [0, -6, 11, -6, 1]
        phi = inverse_series(poly, 1, poly+[0]*(cap+1-len(poly)), cap+1, m)
        assert phi[:5] == [1, m-3, 10, m-60, 460]
        d = deriv(phi, m)
        def past(c):
            u = [(2*17+2*c*17**(g+1))*z % m for z in phi[:cap]]
            u[0] += 1
            return mul(d, u, cap, m)
        def scaled(a, z, sign):
            return [sum(c*comb(i, j)*pow(17*z, i-j, m)
                        for i, c in enumerate(a) if i >= j)
                    *pow(sign*17**(g+1), j, m) % m for j in range(cap)]
        runs = []
        for path in bits(g):
            z, s = 0, 1
            for b in reversed(path):
                z, s = (3-17*z, -s) if b else (17*z, s)
            runs.append((z, s))
        assert len({z % 17**g for z, _ in runs}) == len(runs)
        for reset, (f, h) in enumerate(((past(0), past(1)),
                                         (deriv(poly, m), deriv(poly, m)))):
            left = [scaled(f, *v) for v in runs]
            right = [scaled(h, *v) for v in runs]
            for i, j in combinations(range(len(runs)), 2):
                a, b = left[i], right[j]
                vals = [order(a[l]*b[0]-a[0]*b[l], 17, cap)
                        for l in range(1, cap)]
                q = min(vals)
                last = len(vals)-vals[::-1].index(q)
                assert q <= g+2*(g+1) and last <= 2
                if not runs[i][1] == runs[j][1]:
                    assert q == g+1 and last == 1
                seen[reset, last] += 1
    print("17-adic transported ratio tests by (reset, last index):", dict(seen))


def schedules():
    # Three symbols: ordinary, forced affine exception, hit.
    def patterns(n, allow=False):
        if not n:
            yield ()
        else:
            for tail in patterns(n-1, True):
                yield (0,)+tail
            if allow:
                for tail in patterns(n-1, False):
                    for a in (1, 2):
                        yield (a,)+tail

    packed = 0
    records = 0
    for path in patterns(13):
        cuts = [-1]+[i for i, a in enumerate(path) if a == 2]+[len(path)]
        runs = []
        for start, end in zip(cuts, cuts[1:]):
            g = end-start-1
            if g:
                fair = path[start+1:end].count(0)
                assert 2*fair >= g
                runs.append((max(0, start-g-1), end, g, fair))
        chosen = []
        for l, r, g, h in sorted(runs, key=lambda x: x[0]-x[1]):
            if all(r <= a or b <= l for a, b, _, _ in chosen):
                chosen.append((l, r, g, h))
        assert sum(x[2] for x in runs) <= 12*sum(x[2] for x in chosen)
        assert sum(x[2] for x in runs) <= 24*sum(x[3] for x in chosen)
        packed += 1
        if 2 in path:
            continue
        n = len(path)
        m = [path[:i].count(1) for i in range(n+1)]
        j = min(range(n+1), key=lambda l: 4*m[l]-l)
        assert n-j <= 4*m[n]
        assert all(4*(m[j]-m[i]) <= j-i for i in range(j+1))
        # Exact first-hit weights and record error for a model kernel
        # 2^{-residual}; this is not a numerical exponent for (15).
        weights = [(l, F(1, 2**m[l+1])) for l in range(j) if path[l]]
        survival = F(1, 2**m[j])
        assert sum(z for _, z in weights)+survival == 1
        err = sum(z/2**(j-l-1) for l, z in weights)
        assert err <= survival*F(1, 2)
        records += 1

    n = 9
    mod = 17**n
    seq = [1+bin(i).count("1") % 2 for i in range(n+1)]
    def L(a, x):
        return (x+17*pow(a, -1, mod)*x*x) % mod
    def H(a, x):
        v = x
        for _ in range(n):
            v = (x-17*pow(a, -1, mod)*v*v) % mod
        assert L(a, v) == x % mod
        return v
    centers = set()
    for path in bits(n):
        x, y = 0, 0
        for i in reversed(range(n)):
            a, b = seq[i:i+2]
            tmp = 17*H(b, x)
            z = -b-tmp if path[i] else tmp
            y = -b-17*y if path[i] else 17*y
            x = L(a, z)
            assert x == L(a, y)
            assert z % mod == y % mod
            assert 16*abs(y) <= 2*(mod-1)
        centers.add(y % mod)
    assert len(centers) == 2**n
    print("Packed patterns, record checks, aperiodic centers:", packed, records,
          len(centers))


def markov_survival():
    # Letter 1 is a hit only at an exception. The transition probabilities
    # vary with time and depend on the previous letter.
    n = 9
    schedules = 0
    for tail in bits(n-2):
        exceptions = (0, 0)+tail
        if any(a*b for a, b in zip(exceptions, exceptions[1:])):
            continue
        schedules += 1
        def wt(j, prev, b):
            z = 1+(prev+2*j) % 4
            return z if b else 5-z
        alive = [1, 0]
        survival = [F(1)]
        for j in range(n):
            alive = [sum(alive[a]*wt(j, a, b) for a in range(2))
                     if not (b and exceptions[j]) else 0 for b in range(2)]
            survival.append(F(sum(alive), 5**(j+1)))
            ratio = survival[-1]/survival[-2]
            if exceptions[j]:
                assert F(1, 5) <= ratio <= F(4, 5)
            else:
                assert ratio == 1
        first = Counter()
        for path in bits(n):
            j = next((i for i, b in enumerate(path) if b and exceptions[i]), n)
            z = 1
            for i, b in enumerate(path):
                z *= wt(i, path[i-1] if i else 0, b)
            first[j] += z
        assert first[n] == survival[-1]*5**n
        for j in range(n):
            assert first[j] == (survival[j]-survival[j+1])*5**n
    print("Markov survival matrix vs direct first-hit laws:", schedules)


# Bivariate t,x arithmetic over F_3, dropping t orders >= cap.
def add3(*polys):
    c = Counter()
    for a in polys:
        c.update(a)
    return {k: z % 3 for k, z in c.items() if z % 3}


def times3(a, b, cap):
    c = Counter()
    for (t, x), z in a.items():
        for (u, y), w in b.items():
            if t+u < cap:
                c[t+u, x+y] += z*w
    return {k: z % 3 for k, z in c.items() if z % 3}


def constant3(x):
    return {(0, 0): x % 3} if x % 3 else {}


def cmul3(a, s):
    return {k: z*s % 3 for k, z in a.items() if z*s % 3}


def eval3(poly, y, cap):
    acc = {}
    for z in reversed(poly):
        acc = add3(times3(acc, y, cap), constant3(z))
    return acc


def diff3(a):
    return {(i, j-1): j*z % 3 for (i, j), z in a.items() if j % 3}


def scale3(a, d):
    assert all(i >= d for i, j in a)
    return {(i-d, j): z for (i, j), z in a.items()}


def compare3(a, b, cap):
    a0 = {k: z for k, z in a.items() if not k[1]}
    b0 = {k: z for k, z in b.items() if not k[1]}
    assert a0[0, 0] and b0[0, 0]
    c = add3(times3(a, b0, cap), cmul3(times3(b, a0, cap), -1))
    if not c:
        return None
    q = min(i for i, j in c)
    return q, max(j for i, j in c if i == q)


def field_probe():
    cap = 24  # The normalized t^12 witness after four letters needs cap > 16.
    x = {(0, 1): 1}
    t = {(1, 0): 1}
    polys = [[0, -1, 1], [0, 1, 0, -2, 1]]
    words = []
    for P in polys:
        branches = []
        for root in (0, 1):
            phi = inverse_series(P, root, [0, 1]+[0]*(cap-2), cap, 3)
            f = {(j, j): z for j, z in enumerate(phi) if z}
            assert eval3(P, f, cap) == {(1, 1): 1}
            branches.append(phi)
        words.append(branches)
    paired = []
    for u, v in product(range(2), repeat=2):
        ds = []
        for phi, psi in product(words[u], words[v]):
            inner = {(j, j): z for j, z in enumerate(psi) if z}
            composite = eval3(phi, times3(t, inner, cap), cap)
            assert eval3(polys[u], composite, cap) == times3(t, inner, cap)
            d = scale3(diff3(composite), 2)
            if u == v == 1:
                assert not diff3(d)
                assert all(not j % 3 for i, j in d)
            ds.append(d)
        tests = [compare3(a, b, cap-2) for a, b in combinations(ds, 2)]
        assert any(tests)
        first = min(z for z in tests if z)
        if u == v == 1:
            assert first[1] >= 3
        paired.append(first)
    # Mixed T followed by g additive wild steps: test transported ratios.
    def wild(y, digit):
        a = times3(t, y, cap)
        terms = [constant3(digit)]
        while a:
            terms.append(cmul3(a, -1))
            a = {(3*i, 3*j): z for (i, j), z in a.items() if 3*i < cap}
        z = add3(*terms)
        assert eval3([0, -1, 0, 1], z, cap) == times3(t, y, cap)
        return z
    tested = 0
    for g in range(1, 5):
        ds = []
        for path in product(range(3), repeat=g):
            y = x
            for b in reversed(path):
                y = wild(y, b)
            h = eval3(words[0][0], times3(t, y, cap), cap)
            ds.append(scale3(diff3(h), g+1))
        for a, b in combinations(ds, 2):
            q, last = compare3(a, b, cap-g-1)
            assert q <= g+(g+1) and last == 1
            tested += 1
    # Insert one or two wild steps between the tame maps and compare
    # complete derivatives, including the vanishing-second-derivative case.
    gap_witnesses = []
    for g, u, v in product((1, 2), range(2), range(2)):
        ds = []
        for psi in words[v]:
            inner = {(j, j): z for j, z in enumerate(psi) if z}
            for digits in product(range(3), repeat=g):
                y = inner
                for a in reversed(digits):
                    y = wild(y, a)
                for phi in words[u]:
                    h = eval3(phi, times3(t, y, cap), cap)
                    ds.append(scale3(diff3(h), g+2))
        witnesses = [compare3(ds[0], a, cap-g-2) for a in ds[1:]]
        assert any(witnesses)
        gap_witnesses.append(min(z for z in witnesses if z))

    assert gap_witnesses == [(3, 1), (3, 1), (9, 3), (9, 3),
                             (4, 1), (4, 1), (12, 3), (12, 3)]
    # Descent: evaluate B_g(U) by the monic recurrence, not by
    # composition of the rational maps using negative t powers.
    cap = 46
    descended = 0
    def quotient(z, g):
        e = 1
        for _ in range(g):
            third = {(3*i, 3*j): w for (i, j), w in z.items() if 3*i < cap}
            z = add3(third, times3({(2*e, 0): 2}, z, cap))
            e = 3*e+1
        return z
    for g in (1, 2, 3):
        e = (3**(g+1)-1)//2
        image = quotient(x, g)
        assert {j: w for (i, j), w in image.items() if not i} == {3**g: 1}
        kernels = set()
        for digits in product(range(3), repeat=g):
            y = x
            for a in reversed(digits):
                y = wild(y, a)
            center = {k: z for k, z in y.items() if not k[1]}
            kernels.add(tuple(center.get((j, 0), 0) for j in range(g)))
            assert quotient(add3(x, times3(t, center, cap)), g) == image
            assert quotient(times3(t, y, cap), g) == {(e, 1): 1}
            descended += 1
        assert len(kernels) == 3**g
    print("T-W gaps: first witnesses, descent identities:", gap_witnesses, descended)

    # At depth five construct the code and the inverse coordinate map.
    n = 5
    inverse = {}
    for digits in product(range(3), repeat=n):
        y = {}
        for a in reversed(digits):
            y = wild(y, a)
        vec = tuple(y.get((i, 0), 0) for i in range(n))
        assert vec not in inverse
        inverse[vec] = digits
    assert len(inverse) == 3**n
    basis = []
    for j in range(n):
        unit = tuple(int(i == j) for i in range(n))
        basis.append(inverse[unit][-1])
    hist = Counter()
    for vec, digits in inverse.items():
        last = sum(z*w for z, w in zip(vec, basis)) % 3
        assert last == digits[-1]
        hist[last] += 2**digits.count(0)
    assert basis[-1] and sum(hist.values()) == 4**n
    assert hist[1] == hist[2] and F(hist[0]-hist[1], 4**n) == F(1, 4)
    print("F_3: first pair witnesses, mixed comparisons, wild last functional:",
          paired, tested, basis)


def translation_ties():
    # Synthetic template F(Z)=1+Z^6+t^(2u) Z^4 in characteristic three.
    # [Z^3]E_F = 2Y^3+t^(2u)Y loses its witness exactly at a tie
    # for pure monomial displacements. Check the remaining moved centers.
    count = 0
    g, u, D = 12, 9, 3
    cap = 4*D*(g+1)+3
    x = {(0, 1): 1}
    one = constant3(1)
    J = add3(x, {(1, 3): 1})
    def template(z, perturb=False):
        z2 = times3(z, z, cap)
        z4 = times3(z2, z2, cap)
        z6 = times3(z4, z2, cap)
        extra = times3({(D*g+1, 0): 1}, z, cap) if perturb else {}
        return add3(one, z6, times3({(2*u, 0): 1}, z4, cap), extra)
    ties = []
    for d in range(g//2+1, g+1):
        delta = {(d, 0): 1}
        mixed = add3(template(add3(x, delta)),
                     cmul3(times3(template(x), template(delta), cap), -1))
        orders = [i for i, j in mixed if j == 3]
        if 3*d == 2*u+d:
            ties.append(d)
            assert not orders
            continue
        assert min(orders) == min(3*d, 2*u+d)
        for sign in range(3):
            b = add3(times3({(g+1, 0): 1}, J, cap), {(g//2+1, 0): sign})
            a = template(b)
            c = template(add3(b, delta), True)
            q, last = compare3(a, c, cap)
            assert q <= D*g+3*D*(g+1) and last <= 4*D
            count += 1
    assert ties == [u]
    print("Translation ties and retained moved-center checks:", ties, count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    bridge_probe()
    carries()
    shifts17()
    schedules()
    markov_survival()
    field_probe()
    translation_ties()
    print("Exact checks passed.")

