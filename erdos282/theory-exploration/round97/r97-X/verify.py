# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""R97-X: finite checks of the algebraic ingredients, independent of R96 code."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt


class Quad:
    """a+b*sqrt(d), d a fixed positive integer in this computation."""
    def __init__(self, d, a, b=0):
        self.d,self.a,self.b = d,F(a),F(b)

    def __mul__(self, other):
        assert self.d == other.d
        return Quad(self.d,self.a*other.a+self.d*self.b*other.b,
                    self.b*other.a+self.a*other.b)

    def __add__(self, other):
        assert self.d == other.d
        return Quad(self.d,self.a+other.a,self.b+other.b)

    def flip(self):
        return Quad(self.d,self.a,-self.b)

    def inverse(self):
        norm = self.a**2-self.d*self.b**2
        return Quad(self.d,self.a/norm,-self.b/norm)

    def __eq__(self, other):
        return self.d == other.d and self.a == other.a and self.b == other.b


def split(n):
    d,c = n,1
    j = 2
    while j*j <= d:
        while d%(j*j) == 0:
            d //= j*j
            c *= j
        j += 1
    assert d*c*c == n
    return d,c


def check(n,delta,d,r):
    # n^2 - 4 delta = d r^2
    assert n*n-4*delta == d*r*r
    y = Quad(d,F(n,2),F(r,2))
    one = Quad(d,1)
    assert y*y.flip() == Quad(d,delta)
    x = (y*y).inverse()
    z = Quad(d,F(1,delta*delta))*x.inverse()
    assert z.flip() == x
    for u in [x,z]:
        f = (one+Quad(d,delta)*u).inverse()
        assert u*f*f == Quad(d,F(1,n*n))


def ordinary():
    total = pairs = triples = 0
    byclass = defaultdict(set)
    for b in range(25,701):
        for a in range(1,13):
            if gcd(a,b) != 1 or b <= 16*a:
                continue
            R = F(a,b)
            roots = []
            for j in range(3):
                if not R:
                    break
                n = isqrt((R.denominator-1)//R.numerator)+1
                assert n >= 5 and F(1,n*n) <= R < F(1,(n-1)**2)
                R -= F(1,n*n)
                roots.append(n)
            total += 1
            if len(roots)>1:
                pairs += 1
            if len(roots)>2:
                triples += 1
            for n in roots:
                if n <= 500:
                    for D in (1,4,8,-4):
                        d,r = split(n*n+D)
                        check(n,F(-D,4),d,r)
                        byclass[d].add((n,D))
    repeats = sum(len(s)>1 for s in byclass.values())
    assert repeats >= 10
    print("actual starts, pairs, triples:",total,pairs,triples)
    print("distinct tested fields with at least two labels:",repeats)


def det(rows):
    if not rows:
        return 1
    return sum((-1)**j*t*det([r[:j]+r[j+1:] for r in rows[1:]])
               for j,t in enumerate(rows[0]))


def reset():
    count = 0
    for packet in (3,4,5):
        # Packet-wise vectors in a rank-three family. The third independent
        # vector can occur much later than the first two.
        vec = []
        for j in range(6):
            u = 1 << (packet**j)
            v = 0 if j < 3 else u+1
            row = [1,u,v,packet*u-2*v+5]
            vec.append(row)
        marked = []
        for row in vec:
            test = marked+[row]
            independent = any(det([[r[k] for k in ix] for r in test])
                              for ix in combinations(range(4),len(test)))
            if independent:
                marked.append(row)
                continue
            b = len(marked)
            used = next(ix for ix in combinations(range(4),b)
                        if det([[r[k] for k in ix] for r in marked]))
            cols = list(used)+[next(k for k in range(4) if k not in used)]
            coeff = [(-1)**j*det([[r[k] for k in cols[:j]+cols[j+1:]]
                                  for r in marked]) for j in range(b+1)]
            assert any(coeff)
            assert all(sum(r[k]*w for k,w in zip(cols,coeff))==0
                       for r in marked+[row])
            count += 1
        assert len(marked) == 3
    print("rank reset checks:",count)


if __name__ == "__main__":
    ordinary()
    reset()

