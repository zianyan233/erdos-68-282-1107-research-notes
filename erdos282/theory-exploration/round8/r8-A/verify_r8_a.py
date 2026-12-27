# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""R8-A. Run with python3 -B; no files read or written. All endpoints exact."""
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt

TAG = "[EXACT COMPUTATION]"
S = 10**12
SIGNS = (-1, 1)


def up(n, d):
    return -(-n // d)


def angles():
    # Alternating bounds and Machin's formula.
    def atan(z, n):
        return sum(F((-1)**i, (2*i+1)*z**(2*i+1)) for i in range(n))
    L = 16*atan(5,16)-4*atan(239,5)
    U = 16*atan(5,17)-4*atan(239,6)
    scale = 10**18
    a = F(3141592653589793238, scale)
    b = a+F(1,scale)
    assert a < L < U < b
    def cos(x,n):
        term = total = F(1)
        for i in range(1,n):
            term *= -x*x/((2*i)*(2*i-1))
            total += term
        return total
    tab = []
    for j in range(41):
        x, y = S*cos(b*j/81,12), S*cos(a*j/81,13)
        tab.append((x.numerator//x.denominator, up(y.numerator,y.denominator)))
    return tab + tab[:0:-1]


ANGLE = angles()
COS = ANGLE[::9]


def evolve(f, t, l):
    # Each input and output endpoint is in units of 1/S.
    c, d = COS[t]
    ans = []
    for j in range(9):
        a, b = f[j-l]
        x, y = f[(j+l) % 9]
        lo = max(0, a-y, x-b)
        hi = max(b-x, y-a)
        L = lo**2*S**2 + 4*c*c*a*x
        H = hi**2*S**2 + 4*d*d*b*y
        ans.append((isqrt(L)//(2*S), up(isqrt(H)+1, 2*S)))
    return ans


def renewal():
    # Sum exactly over the frequency tree, compressing t and -t only.
    entries = ((8, 1931), (9, 1768), (10, 1633), (12, 1422),
               (18, 1090), (22, 1022))
    worst = {k: 0 for k, _ in entries}
    def add(f, fac, depth):
        if depth:
            for t in range(5):
                add(evolve(f, t, l), fac*(1 if t == 0 else 2), depth-1)
        else:
            for k in sums:
                sums[k] += fac*sum((v*outer)**k for _, v in f)
    # g = d^{-1} mod 9 up to reflection. Keep the count wrap phase.
    for g in (1, 2, 4):
        sums = {k: 0 for k in worst}
        for l in range(1, 5):
            outer = COS[l][1]
            add([ANGLE[(9*i-l*g) % 81] for i in range(9)], 2, 4)
        for k in sums:
            worst[k] = max(worst[k], sums[k])
    rates = {}
    for k, z in entries:
        rate = rates[k] = F(z, 1000)
        B = F(worst[k], S**(2*k))
        cap = (rate-1)*rate**5
        assert B < cap
        print("k", k, "ceil(1e6 B)", up(B.numerator*10**6, B.denominator),
              "floor(1e6 cap)", cap.numerator*10**6//cap.denominator)
    c4 = F(comb(4, 2), 16)
    rho = c4*rates[12]**2*rates[22]**12
    assert rho < 1
    print("24-shell rho <=", rho, "< 1")


def branch(A, q, M, s, x):
    # R7 (4) coordinates. Return value and derivative divided by u.
    d = 1 if A is None else pow(2*A, -1, M)
    t = q*d*x % M
    if A is None:  # asymmetric polynomial in the structural class
        c = 1 if s == 1 else 2
        return ((s+t+s*t*t*pow(2,-1,M)+c*t**3) % M,
                (1+s*t+3*c*t*t) % M)
    z = (1+t*t) % M
    r = 1
    while (r*r-z) % M:
        r = (r+z*pow(r,-1,M))*pow(2,-1,M) % M
    assert r % q == 1
    return (t+s*r) % M, (1+s*t*pow(r,-1,M)) % M


def evaluate(A, q, M, w, x=0):
    c = 1
    for s in w[::-1]:
        x, a = branch(A, q, M, s, x)
        c = c*a % M
    return x, c


def normalized(A, q, w, m, x):
    M = q**(m+len(w))
    z = evaluate(A, q, M, w, x)[0]-evaluate(A, q, M, w)[0]
    assert z % q**len(w) == 0
    invd = 1 if A is None else 2*A
    return z//q**len(w) * pow(invd, len(w), q**m) % (q**m)


def rotations(A, q, m):
    M = q**m
    P = (-1, 1, 1)
    R = q**(m-1)
    n = 3*m+2*R
    seen = []
    for r in range(m, m+R):
        w = P + (1,-1)*r + (1,)*(n-2*r)
        seen.append(evaluate(A, q, M, w)[1])
    assert sorted(seen) == list(range(1, M, q))
    ratio = seen[1]*pow(seen[0], -1, M) % M
    assert all(x*ratio % M == y for x, y in zip(seen, seen[1:]+seen[:1]))
    invd = 1 if A is None else 2*A
    assert (ratio-1+4*q*pow(invd,-1,M)) % q**2 == 0
    # Verify the digit prescribed just before a single exchange.
    r = seen.index((seen[0]+pow(q*pow(invd,-1,M), m-1, M)) % M)+m
    assert r != m
    if q == 9:
        w0 = P + (1,-1)*m + (1,)*(n-2*m)
        w1 = P + (1,-1)*r + (1,)*(n-2*r)
        for x in (0, 1, -1, 7, 19):
            delta = normalized(A,q,w1,m,x)-normalized(A,q,w0,m,x)
            assert (delta*invd**(m-1)-x*q**(m-1)) % M == 0
    # Test last-m shape and the multiplicative edge rule with all m-words.
    for v in product(SIGNS, repeat=m):
        a = evaluate(A,q,M,P+v)[1]
        b = evaluate(A,q,M,v)[1]
        for s in SIGNS:
            assert (normalized(A,q,P+v,m,s)*b-normalized(A,q,v,m,s)*a) % M == 0
            assert (evaluate(A,q,M,P+v+(s,))[1]*b-evaluate(A,q,M,v+(s,))[1]*a) % M == 0
    assert n-2*(m+R-1) >= m


def controller(q):
    def dist(i):
        return min(i % q, -i % q)
    # Two start tests, then q-2 coordinates, including one active pair.
    assert all(max(dist(b),dist(b+4)) >= 2 for b in range(q))
    for z in (1,3):
        assert all(max(dist(b),dist(b+2*z)) >= 1 for b in range(q))
    assert all(any(1 <= j-c <= q-3 for c in (0,1,2)) for j in range(1,q))
    assert all(any(1 <= r % q <= q-3 for r in (b,b+4)) for b in range(q))
    assert {(-2*r) % q for r in range(q)} == set(range(q))
    B = (q-1).bit_length()
    assert 2*B+1 <= q < 2**B
    for k in (q-1, q, q+1):
        counts = [sum(comb(k,j) for j in range(a,k+1,q)) for a in range(q)]
        assert sum(counts) == 2**k and min(counts) > 0
        delay = 1
        while q**delay <= max(counts):
            delay += 1
        assert all((c*2**(k*delay)) % q**delay for c in counts)
        print("one-digit relaxation q,k,lookahead,trials",q,k,1,delay)


def mixtures(A):
    # Exact cyclic powers mod 9^6. Every proper intermediate digit fits
    # a base-2^64 limb, even before wrapping. k=9 uses at most 2^54.
    N = 9**6
    words = [evaluate(A,9,N,w)[0] for w in product(SIGNS,repeat=6)]
    assert len(set(words)) == 64
    mask = (1 << (64*N))-1
    f = 1
    for _ in range(9):
        g = sum(f << (64*x) for x in words)
        f = (g & mask)+(g >> (64*N))
    buf = f.to_bytes(8*N, 'little')
    a = [int.from_bytes(buf[i:i+8], 'little') for i in range(0,len(buf),8)]
    assert min(a)>0 and sum(a) == 2**54
    n = N//9
    h = [sum(a[j::n]) for j in range(n)]
    assert all(c % 512 == 0 for c in h)
    lo = min(h)
    parent = h.index(lo)
    v = a[parent::n]
    if A is not None:
        assert a[1:] == a[:0:-1] and h.count(lo)==2
        assert lo//512 == {2:14832,5:9255,8:29556,14:17604,23:8208}[A]
    assert sum(v) == 512*(lo//512)
    print("A, N5min, parent(normalized), sorted lifts, N6min", A,lo//512,parent,sorted(v),min(a))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("assertions required")
    print(TAG, "outward-rounded renewal coefficients and shell contraction")
    renewal()
    print(TAG, "finite slope permutations, normalized maps and steering")
    for size in (9,25,49):
        controller(size)
        for param in ((2,5,8,14,23,None) if size==9 else (None,)):
            rotations(param,size,3 if size==9 else 2)
    print(TAG, "full-prefix conditional laws; None = asymmetric")
    for param in (2,5,8,14,23,None):
        mixtures(param)
    print(TAG, "PASS")
