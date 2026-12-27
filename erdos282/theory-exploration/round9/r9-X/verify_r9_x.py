# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent finite checks for R9-X. Run with python3 -B, assertions on."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import gcd, isqrt, prod


def det(m):
    if not m:
        return 1
    return sum((-1)**i*y*det([r[:i]+r[i+1:] for r in m[1:]])
               for i, y in enumerate(m[0]))


def weight_tables():
    # Laurent exponents in beta,n,m,z,w. Derive from the leading factors.
    def add(*terms):
        return [sum(col) for col in zip(*terms)]

    def mul(k, row):
        return [k*v for v in row]

    b, n, m, z, w = [[int(i == j) for j in range(5)] for i in range(5)]
    real, other = [], []
    for B, N, M in [(b, n, m), (add(b, n), m, z), (add(b, n, m), z, w)]:
        real.append(add(mul(2, B), mul(7, N), mul(-6, M)))
        other.append(add(mul(2, B), mul(-1, N), mul(2, M)))
    h = add(mul(3, b), mul(3, n), mul(-1, m), mul(-2, z))
    hc = add(mul(3, b), m, mul(-1, n))
    p = add(real[2], h)
    pc = add(mul(5, add(b, n)), mul(-3, m), mul(3, z))
    real.extend([add(p, mul(4, n), mul(2, z), mul(-6, m)), p])
    other.extend([add(other[2], hc), pc])
    assert (det(real), det(other)) == (-84, 34)
    scale = [F(3, 2), 1, F(5, 3), F(25, 9), F(125, 27)]
    for rows, expected in [(real, [0, 0, 0, -9, 15]),
                           (other, [288, 480, 800, 1079, 855])]:
        assert [54*sum(x*y for x, y in zip(scale, r)) for r in rows] == expected
    assert min(sum(pair) for pair in zip([0, 0, 0, -9, 15],
                                            [288, 480, 800, 1079, 855])) == 288
    # All mixed monomials of degree <=4. Resolve the first trace cancellation.
    rows = real+other
    model = [F(1, 16), F(1, 16), F(1, 16), F(1, 4), 2,
             16, 16, 16, -16384, 256]
    left, right = (0, 2, 8), (3, 5, 7)
    def vector(indices):
        return add([0]*5, *(rows[i] for i in indices))
    collision = vector(left)
    assert collision == vector(right) == [9, 10, -1, 6, -4]
    assert prod(model[i] for i in left) == -64
    assert prod(model[i] for i in right) == 64
    ratio = add(mul(-4, n), mul(10, m), mul(-8, z), mul(2, w))
    new = add(collision, ratio)
    assert new == [9, 6, 9, -2, -2]
    assert 54*sum(x*y for x, y in zip(scale, new)) == 1063
    assert F(8, 27) < F(4, 9) < F(20, 27)
    assert F(20, 27)-F(4, 9) == F(8, 27)
    assert F(100, 81)-F(4, 9) > F(4, 9)
    old, changed = set(), set()
    for k in range(5):
        for indices in combinations_with_replacement(range(10), k):
            r = vector(indices)
            old.add(tuple(r))
            if set(left) <= set(indices):
                r = add(r, ratio)
            assert tuple(r) not in changed
            changed.add(tuple(r))
    assert (len(old), len(changed)) == (990, 1001)
    assert 2*(1063-9) > 4*288
    print("A1 mixed leading rows before/after:", len(old), len(changed))
    print("A1 determinants:", det(real), det(other), "norm weight:", F(1079-9, 54))


def ceiling(r):
    n = isqrt(r.denominator // r.numerator)
    return n if n*n*r == 1 else n+1


def crt_trace():
    # A concrete instance, not a test of an infinite exponent limit.
    C, M = 2, 2*3*5*7*11
    ns = [83]  # 9^2 + 2
    offsets = [9]
    while len(ns) < 5:
        n = ns[-1]
        lo, hi = 0, n
        while hi-lo > 1:
            mid = (lo+hi)//2
            if (mid*mid+C)**3 < n**5:
                lo = mid
            else:
                hi = mid
        while gcd(hi*hi+C, M*prod(ns)) != 1:
            hi += 1
        ns.append(hi*hi+C)
        offsets.append(hi)
    assert ns == [83, 2027, 328331, 1563648851, 2106519463017227]
    assert all(j**3 >= i**5 for i, j in zip(ns, ns[1:]))
    n = ns[0]
    r1 = sum((F(1, j*j) for j in ns[1:]), F(1, ns[-1]**4))
    v = M*2**400
    d = M*prod(ns[1:])
    u0 = 1+d*((offsets[0]*v-1)*pow(d, -1, n) % n)
    h = sum(isqrt(int(v*v*t)) for t in (C*(1+n*n*r1), C*n*n*r1))
    u = u0+((h-u0)//(n*d))*n*d
    assert u*u > C*v*v and gcd(u, C*v*prod(ns)) == 1
    a, rem = divmod(u*u+C*v*v, n)
    assert rem == 0
    b = 2*u*v
    A, B = a*a, C*b*b
    assert gcd(A, B) == 1 and b % M == 0
    squares = []
    for j, root in enumerate(ns):
        assert ceiling(F(A, B)) == root and gcd(B, root) == 1
        squares.append(isqrt(A)**2 == A)
        if j == 1:
            assert A == (u*u-C*v*v)**2
        for p in [2, 3, 5, 7, 11]:
            # Lift the known root modulo p (mod 8 for p=2).
            y = a*prod(ns[:j])
            power = 8 if p == 2 else p
            assert gcd(A, p) == 1 and (A-y*y) % power == 0
            while power < p**10:
                step = power//2 if p == 2 else power
                y = next(t for k in range(p) if (A-(t := y+k*step)**2) % (power*p) == 0)
                power *= p
            assert (y*y-A) % p**10 == 0
        for i in range(j):
            h0 = ns[i]
            # Lift sqrt(-C) from h0 to h0^2 even for composite h0.
            t = offsets[i]
            t -= h0*((t*t+C)//h0)*pow(2*t, -1, h0)
            y = t*b*prod(ns[:i])*prod(ns[i+1:j])
            assert gcd(y, h0) == 1 and (A-y*y) % (h0*h0) == 0
        A, B = A*root*root-B, B*root*root
        assert A > 0 and gcd(A, B) == 1
    assert squares == [True, True, False, False, False]
    print("A2 local lifts; global trace roots:", ns, "global class 2:", squares)


class Poly(dict):
    """Sparse Z[x,K,s,W] used before specializing any triple."""
    def __add__(self, b):
        out = Poly(self)
        for key, v in b.items():
            out[key] = out.get(key, 0)+v
            if not out[key]:
                del out[key]
        return out

    def __neg__(self):
        return Poly({key: -v for key, v in self.items()})

    def __sub__(self, b):
        return self+(-b)

    def __mul__(self, b):
        out = Poly()
        for u, v in self.items():
            for r, t in b.items():
                key = tuple(i+j for i, j in zip(u, r))
                out[key] = out.get(key, 0)+v*t
        return Poly({key: v for key, v in out.items() if v})

    def __rmul__(self, k):
        return Poly({(0, 0, 0, 0): k})*self

    def __pow__(self, k):
        out = Poly({(0, 0, 0, 0): 1})
        for _ in range(k):
            out = out*self
        return out


def raw_cubic():
    # Formal one-parameter specialization: n=t^54, terminal r3=w^-2.
    # Raw degree bounds j0,j2,h0,p1 <= 288,800,279,855, hence L <= 2167.
    # Dropping >1200 relative degrees in each square root cannot affect 1063.
    def mono(degree):
        return Poly({(degree, 0, 0, 0): 1})

    roots = (54, 90, 150, 250)
    beta, a = [], []
    for i, n in enumerate(roots):
        B = 81+sum(roots[:i])
        beta.append(mono(B))
        # sqrt(1 + sum (n_i/n_j)^2) by the binomial recurrence
        tail = sum((mono(2*(n-m)) for m in roots[i+1:]), Poly())
        term = series = mono(0)
        for k in range(1, 18):
            term = F(3-2*k, 2*k)*(term*tail)
            term = Poly({u: c for u, c in term.items() if u[0] >= -1200})
            series = series+term
        a.append(mono(B-n)*series)

    def raw(sign):
        js = []
        for i in range(3):
            n, m = map(mono, roots[i:i+2])
            b, v = sign*beta[i], a[i+1]
            d, E = a[i]*n-b, a[i]*n+b
            f = 4*a[i]*m
            js.append(8*a[i]*d*m**2-4*v*E*m+a[i]**2*n**3+3*b**2*n)
            if i == 0:
                h = f*d**2-v**3
            if i == 1:
                p = f**3*d**2-3*f**2*v**3+3*f*d*E**3-E**4*v
        return js[0]*js[2], p-64*js[2]*h

    j, delta = raw(1)
    star, ds = raw(-1)
    trace = j*ds+star*delta
    lead = max(trace)
    assert (lead[0], trace[lead]) == (1063, -192)
    print("A1 formal raw cubic: degree", lead[0], "coefficient", trace[lead])


def triple():
    x, K, s, W = (Poly({tuple(int(i == j) for i in range(4)): 1}) for j in range(4))
    # W=X^2. Substitute K L^2 = 2 s x K y - K W^3 directly.
    B = 2*x*(2*(K**2+x**6)*W-s*x**4)-K*W**3
    D = 4*x*(K**2+x**6)-K*W**2
    E = 2*x**2*D-s*K*W
    J = E*D-s*K*B
    assert not D*W-2*s*x**5-B
    assert not E*W-2*x**2*B-s*D+4*s*x*K**2
    assert not 2*x**2*J-E**2-s**2*K*D+4*s**2*x*K**3
    residues = set()
    for x in (1, 3):
        for K in (1, 3):
            for X in (1, 3):
                for L in (1, 3):
                    s = 1
                    D = 4*x*(K*K+x**6)-K*X**4
                    E = 2*x*x*D-s*K*X**2
                    residues.add((E*D-s*K*K*L*L) % 4)
    assert residues == {2}
    assert F(1, 3)+F(10, 9)+2-F(10, 3) == F(1, 9)
    assert (32-4*1024)//2 == -2032 and -2032 % 4 == 0
    print("B1 polynomial residuals: 0 0 0; F mod 4:", sorted(residues))


def jacobi(a, b):
    assert b > 0 and b % 2
    sign = 1
    a %= b
    while a:
        while not a % 2:
            a //= 2
            if b % 8 in (3, 5):
                sign = -sign
        if a % 4 == b % 4 == 3:
            sign = -sign
        a, b = b % a, a
    return sign if b == 1 else 0


def losses():
    # Formal log vectors in (log n, S_i, lambda_i, lambda_{i+1}, delta).
    def combine(*terms):
        return tuple(sum(c*v[i] for c, v in terms) for i in range(5))

    n, S, u, v, delta = [tuple(int(i == j) for i in range(5)) for j in range(5)]
    m = combine((F(5, 3), n), (1, u))
    e = combine((3, n), (-2, m))
    ep = combine((F(-1, 3), m), (-2, v))
    a = combine((F(1, 2), n), (F(3, 2), S))
    x = combine((F(1, 2), a), (F(1, 2), e))
    k = combine((1, a), (1, x), (1, ep), (F(-1, 8), delta))
    gap = combine((3, k), (-1, x))
    assert gap == (0, 6, -3, -6, F(-3, 8))
    _, tail, first, second, correction = gap
    slope = tail+first
    assert tail+second == 0 and tail > 0
    assert slope*F(16, 3)+correction > 0  # eventual integer gap >= 1
    assert slope+tail == 9 and 1/(slope+tail) == F(1, 9)
    print("B2 formal log vector:", gap, "upper slope:", slope+tail)
    # Formal two-edge test: old 3 has a MINUS sign. Not an ordinary trace.
    a, b, n, A, m = 1, 12, 13, 5, 1217
    assert (a*n-b, a*n+b) == (1, 25)
    assert (A*m-b*n, A*m+b*n) == (77**2, 79**2)
    assert (A+a*n) % 9 == 0 and (A-a*n) % 3
    assert jacobi(b, m) == jacobi(2, n) == jacobi(m, 3) == -1
    # R7 sharp controls, both values of H; no assumption on future loss.
    count = 0
    for H in (1, 2):
        for t in range(7, 200, 4):
            k = t**3
            x = 2*t*(t**8//2048)+H
            a = H*(k*k+x**6)//2
            f = 4*a//(H*H)
            D = H*k*x**3//16
            r0 = (x**4-t*k)*pow(f, -1, H*x) % (H*x)
            r1 = x**4*pow(f, -1, k) % k
            r = r0+H*x*((r1-r0)*pow(H*x, -1, k) % k)
            D += (r-D) % (H*x*k)
            y, rem = divmod(f*D-x**4, k)
            assert rem == 0
            n, rem = divmod(H*(x*x+y*y), 2*a)
            assert rem == 0
            b = a*n-H*x*x
            A = H*x*y
            m, rem = divmod(b*n+D, A)
            assert rem == 0 and n == (b+a-1)//a and m == (b*n+A-1)//A
            assert gcd(b, n) == 1 and a*a*n*n-b*b == A*A
            assert H*(y**3+k) == 4*a*x*m and H*(k*k+x**6) == 2*a
            assert k**3-1024*x != 0
            count += 1
    assert count == 98
    print("B2 formal old-sign control: -1; two-parity local controls:", count)


def shape(a, b, n):
    assert gcd(a, b) == 1
    g = gcd(b, n)
    q, l = n//g, b//g
    H = gcd(a*q-l, a*q+l)
    assert H in (1, 2)
    x, y = isqrt((a*q-l)//H), isqrt((a*q+l)//H)
    assert H*x*x == a*q-l and H*y*y == a*q+l
    R, S = isqrt(H*(y+x)//2), isqrt(H*(y-x)//2)
    assert H*l == 2*(R*S)**2
    Y, L = R*R+S*S, R-S
    u = gcd(g, H*x*y)
    assert (H*x, H*y) == (R*R-S*S, Y)
    assert H*a*q == R**4+S**4 and Y*Y+2*L*L*Y-L**4 == 2*H*a*q
    return (H*x*y//u, b*q//u), (H, g, u, L, Y, R*S)


def denominator():
    # Both parity changes, with actual rational subtractions, not ceilings.
    for a, b, n, m in [(17, 1080, 135, 328), (41, 2880, 320, 153)]:
        (A, B), (H, g, u, L, Y, Z) = shape(a, b, n)
        (aa, bb), (h, j, _, l, _, z) = shape(A, B, m)
        assert F(a, b)**2-F(1, n*n) == F(A, B)**2
        assert F(A, B)**2-F(1, m*m) == F(aa, bb)**2
        assert H != h and u > 1 and j > 1 and n != (b+a-1)//a
        d = H*u*j
        k, rem = divmod(d*z, Z)
        assert rem == 0 and k*k == d*h*n
        T = 2*H*u*d*d*l**4
        D, rem = divmod(H*u*(2*d*d*l**4-4*d*l*l*L*L*k+L**4*k*k), Y)
        assert rem == 0 and (D*Y-T) % k == 0
        W = T*T+2*L*L*T*D-L**4*D*D
        assert W != 0 and d*h*g*W % k == 0
    # An ordinary triple: shape holds only on the first edge.
    (a, b), data = shape(881, 7200, 9)
    assert data[:3] == (1, 9, 9)
    m = (b+a-1)//a
    assert (7200+880)//881 == 9 and m == 20
    w = (a*m)**2-b*b
    assert isqrt(w)**2 == w
    j = gcd(m, b)
    base = gcd(a*m-b, a*m+b)*b//(2*j*j)
    assert isqrt(base)**2 != base
    print("C two formal eliminations; ordinary triple second base:", base)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    raw_cubic()
    weight_tables()
    crt_trace()
    triple()
    losses()
    denominator()
    print("[EXACT COMPUTATION] R9-X PASS")
