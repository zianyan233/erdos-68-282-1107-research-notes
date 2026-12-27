# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


"""Independent exact polynomial checks of R91. No symbolic dependencies."""
from fractions import Fraction as F
from itertools import product


class P(tuple):
    def __new__(cls, a=()):
        if isinstance(a, cls):
            return a
        if isinstance(a, (int, F)):
            a = [a]
        a = list(map(F, a))
        while a and not a[-1]:
            a.pop()
        return tuple.__new__(cls, a)

    def __add__(self, other):
        a, b = self, P(other)
        if len(b) > len(a):
            a, b = b, a
        return P([v + b[i] if i < len(b) else v for i, v in enumerate(a)])

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-P(other))

    def __rsub__(self, other):
        return P(other) - self

    def __neg__(self):
        return P(-v for v in self)

    def __mul__(self, other):
        b = P(other)
        a = [F(0)] * (len(self) + len(b))
        for i, v in enumerate(self):
            for j, w in enumerate(b):
                if v and w:
                    a[i+j] += v*w
        return P(a)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        if n == 0:
            return P(1)
        if n == 1:
            return self
        h = self ** (n//2)
        return h*h if n % 2 == 0 else h*h*self

    def __divmod__(self, other):
        b = P(other)
        assert b
        a, q = list(self), [F(0)] * max(0, len(self)-len(b)+1)
        while len(a) >= len(b):
            d = len(a) - len(b)
            c = q[d] = a[-1] / b[-1]
            for i, x in enumerate(b):
                a[i+d] -= c*x
            while a and not a[-1]:
                a.pop()
        return P(q), P(a)

    def __truediv__(self, other):
        q, e = divmod(self, other)
        assert not e
        return q

    def der(self):
        return P(i*x for i, x in enumerate(self) if i)

    def ord(self, factor):
        assert self and factor.deg > 0
        n, p = 0, self
        while True:
            p, rem = divmod(p, factor)
            if rem:
                return n
            n += 1

    @property
    def deg(self):
        return len(self)-1


X = P([0, 1])
ONE = P(1)


def square_part(v):
    """Monic polynomial part at infinity, obtained by successive subtraction."""
    assert v[-1] == 1 and v.deg % 2 == 0
    r = v.deg//2
    z = X**r
    for j in range(r-1, -1, -1):
        rem = v-z*z
        if rem.deg >= r+j:
            assert rem.deg == r+j
            z += rem[-1]/2 * X**j
    assert (v-z*z).deg < r
    return z


def check(q, p, n, factors=None):
    a = n*n - q**4/p + q*q
    assert p[-1] > 0 and a[-1] > 0
    r, l, s, k = q.deg, p.deg, n.deg, a.deg
    assert 0 <= l <= r and 2*s == 4*r-l and k <= s
    gap = p/4 - a
    if not gap:
        assert (q*q-p/2)**2 == n*n*p
        return "dbl"
    m = gap.deg
    g = q*q-p/2
    d = (2*p*g.der()-p.der()*g)*n-2*p*g*n.der()
    phi = 4*a*d*d - (p*(a*p.der()-p*a.der()))**2
    assert d and d.deg*2 == 3*l+2*m-2
    assert phi and phi.deg == k+3*l+2*m-2
    assert r <= l+k+2*m-2 <= 4*max(l, k)-2
    if factors:
        radq, radp, loss = 0, 0, 0
        odd, real = False, True
        for f, u, v in factors:
            if not u:
                continue
            assert q.ord(f) == u and p.ord(f) == v
            radq += f.deg
            radp += f.deg * bool(v)
            loss += f.deg * max(0, v-2*u)
            lower = 2*u+3*v-1-bool(v)-max(0, v-2*u)
            assert phi.ord(f) >= lower
            if v % 2:
                odd = True
                real = real and f.deg == 1
        assert 2*r-radq-radp-loss <= k+2*m-2
        if real:
            assert m >= 2*r-l
            if not odd:
                assert m == s
    return ("K=P-deg" if m == l else "K=other", k == l, k == s)


def trial():
    factors = [X+2, X-1, X*X+1]
    counts = {}
    for us in product(range(3), range(3), range(2)):
        q = ONE
        for f, u in zip(factors, us):
            q *= f**u
        if not q.deg:
            continue
        for vs in product(*(range(4*u+1) for u in us)):
            p = ONE
            for f, v in zip(factors, vs):
                p *= f**v
            if p.deg > q.deg or p.deg % 2:
                continue
            y = q**4 / p - q*q
            z = square_part(y)
            for n in [z, z+F(1, 2)]:
                a = n*n-y
                if not a or a[-1] < 0:
                    continue
                label = check(q, p, n, list(zip(factors, us, vs)))
                counts[label] = counts.get(label, 0)+1
    # Equal degrees with and without leading cancellation in P/4-A.
    for v in (F(1, 2), F(2, 3)):
        p = X*X + v
        n = X**3 + (3*v-1)/2 * X
        label = check(p, p, n, [(p, 1, 1)])
        counts[label] = counts.get(label, 0)+1
    assert "dbl" in counts and len(counts) >= 5
    print("ordinary polynomial examples", sum(counts.values()), counts)


def chebyshev():
    y = 3*X*X
    # T_(2j+1)(sqrt(3)t)/sqrt(3), U_(2j)(sqrt(3)t)
    w0, w = X, 12*X**3-3*X
    c0, c = ONE, 12*X*X-1
    for j in range(1, 12, 2):
        p = w0*w0-F(1, 3)
        n = w0**3-w0
        assert p == (X*X-F(1, 3))*c0*c0
        assert w0.der() == j*c0
        assert n*n == p**3-p*p+F(4, 27)
        assert check(p, p, n) == ("K=P-deg", False, False)
        # At both endpoints C=j and N=-2t/3, the desired signs.
        assert divmod(c0-j, X*X-F(1, 3))[1] == P()
        assert divmod(n+2*X/3, X*X-F(1, 3))[1] == P()
        if j > 1:
            # At a zero of C inside the interval, (1-3t²) C' = -3j W
            # and N=-2W/3 with W²=1/3, hence C'N>0.
            assert not divmod((1-y)*c0.der()+3*j*w0, c0)[1]
            assert not divmod(n+2*w0/3, c0)[1]
        w0, w = w, (4*y-2)*w-w0
        c0, c = c, (4*y-2)*c-c0
    print("Chebyshev degrees 1,3,5,7,9,11: identities and signs OK")


if __name__ == "__main__":
    trial()
    chebyshev()
