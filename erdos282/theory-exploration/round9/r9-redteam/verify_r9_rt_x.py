# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""R9-RT-X. Independent exact checks, including detection of the error in (10)."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt, prod, comb


def square(n):
    return n >= 0 and isqrt(n)**2 == n


def plus(a, b):
    return tuple(x+y for x, y in zip(a, b, strict=True))


class Ring:
    """Finite Laurent sums. For A1, track an upper weight for *all* lost terms."""
    def __init__(self, size, weights=None):
        self.zero = (0,)*size
        self.weights = weights

    def weight(self, row):
        return sum(a*b for a, b in zip(row, self.weights, strict=True))

    def var(self, i, e=1):
        row = list(self.zero)
        row[i] = e
        return Sum(self, {tuple(row): 1})


class Sum:
    def __init__(self, ring, terms, lost=None):
        self.r = ring
        self.t = {m: c for m, c in terms.items() if c}
        if ring.weights:
            top = max([ring.weight(m) for m in self.t] + [lost if lost is not None else -10**9])
            # 162 units per power of n. No rounding of any retained coefficient.
            for m in list(self.t):
                w = ring.weight(m)
                if w < top-22*162:
                    del self.t[m]
                    lost = max(lost, w) if lost is not None else w
            self.top = top
        self.lost = lost

    def coerce(self, b):
        if isinstance(b, Sum):
            assert self.r is b.r
            return b
        return Sum(self.r, {self.r.zero: b})

    def combine(self, b, multiply):
        b = self.coerce(b)
        c = defaultdict(int)
        if multiply:
            for m, a in self.t.items():
                for j, v in b.t.items():
                    c[plus(m, j)] += a*v
        else:
            c.update(self.t)
            for m, v in b.t.items():
                c[m] += v
        bounds = [u.lost+(v.top if multiply else 0) for u, v in ((self,b),(b,self))
                  if u.lost is not None]
        return Sum(self.r, c, max(bounds, default=None))

    def __add__(self, b):
        return self.combine(b, False)

    __radd__ = __add__

    def __mul__(self, b):
        return self.combine(b, True)

    __rmul__ = __mul__

    def __sub__(self, b):
        return self + (-1)*b

    def __rsub__(self, b):
        return b + (-1)*self

    def __pow__(self, k):
        assert k >= 0
        z = self.coerce(1)
        for _ in range(k):
            z *= self
        return z

    def vanishes(self):
        assert not self.t and self.lost is None

    def leading(self):
        assert self.lost is None or self.lost < self.top
        (m,) = [m for m in self.t if self.r.weight(m) == self.top]
        assert m[-1] == 0
        return m[:-1], self.t[m]


def triples():
    x, y, a, K, W, L, s = map(Ring(7).var, range(7))
    u = K*y-4*a*W+x**4
    v = 2*s*a-K**2-x**6
    w = 2*s*x*y-W**3-L**2
    D = 4*x*(K**2+x**6)-K*W**2
    E = 2*x*x*D-s*K*W
    F = E*D-s*K*K*L*L
    cert = K*w-2*s*x*u-4*x*W*v
    (D*W-2*s*x**5-K*L**2-cert).vanishes()
    (E*W-2*x*x*K*L**2-s*D+4*s*x*K*K-2*x*x*cert).vanishes()
    (2*x*x*F-E**2-s*s*K*D+4*s*s*x*K**3-2*x*x*s*K*cert).vanishes()
    # No critical-growth sequence is needed for these residue controls.
    for s in (5, 17, 29, 41, 53, 65, 89):
        assert s % 12 == 5 and all(p % 4 == 1 for p in factor(s))
        for x, K, X, L in product(range(1, 13, 2), repeat=4):
            D = 4*x*(K*K+x**6)-K*X**4
            E = 2*x*x*D-s*K*X**2
            F = E*D-s*(K*L)**2
            assert (F+2032*s**4) % 4 == 2
            if s == 5 and (x, K, X, L) == (1, 3, 1, 3):
                assert (D, E, F) == (37, 59, 1778)
                assert D == 2*s+K*L**2 and E == 2*K*L**2+s*D-4*s*K**2
                assert 2*F == E*E+s*s*K*D-4*s*s*K**3
    # Degrees relative to x, deduced from n and m, not from the proposed bound.
    X = (Q(1,2)-Q(1,3))/2
    jump = Q(5,3)
    k = (Q(1,2)+X-jump/3)/X
    l, w = jump*k, 2*jump
    d = max(5, k+2*l)-w
    parts = tuple(t-w for t in (2+k+2*l, d, 1+2*k))
    assert (k,l,w,d) == (Q(1,3), Q(5,9), Q(10,3), Q(5,3))
    assert parts == (Q(1,9), -Q(5,3), -Q(5,3))
    assert 2*max(parts)-2 == -Q(16,9) and d+k == 2 and 3*k == 1
    # Cube the KD coefficient after dividing out s^2; Q^2/s=16.
    assert 2**3*4*16**3//4 == 32**3
    assert Q(32-4*4*16**2,2) == -2032
    print('B1: three polynomial certificates; split s=5..89; E exponents', parts)


def losses():
    # Log monomials: n, S_i, lambda_i, lambda_{i+1}, delta; constants suppressed.
    N, S, l, h, delta = map(Ring(5).var, range(5))
    M = Q(5,3)*N+l
    A = Q(3,2)*S+Q(1,2)*N
    e = 3*N-2*M
    ep = 3*M-2*(Q(5,3)*M+h)
    # e and e' have constant 1/2; x/y has constant 1/2.
    assert 2*(-Q(5,9)+Q(1,3)) == -Q(4,9)
    assert -Q(2,3)+Q(5,9)-Q(1,3) == -Q(4,9)
    U, V = (4*Q(1,2)/Q(1,2))**2, Q(1,2)/4
    j = 2*A+3*e+U*delta
    (j-3*S+6*l-16*delta).vanishes()
    assert U/3 == Q(16,3)
    X = Q(1,2)*(A+e)
    K = A+X+ep-V*delta
    log = 3*K-X
    (log-6*S+3*l+6*h+Q(3,8)*delta).vanishes()
    printed = 6*S-Q(11,3)*l-6*h-Q(3,8)*delta
    (log-printed-Q(2,3)*l).vanishes()
    assert (log-printed).t
    slope = 6-3
    assert slope*U/3-3*V > 0
    assert Q(1, slope+6) == Q(1,9) < Q(3,25)
    print('B2: (10) discrepancy +2 lambda_i/3; corrected liminf factor 1/9')


def factor(n):
    factors = {}
    p = 2
    while n > 1:
        if p*p > n:
            p = n
        while not n % p:
            n //= p
            factors[p] = factors.get(p, 0)+1
        p += 1
    return factors


def symbol(x, n):
    assert n % 2 == 1 and gcd(x,n) == 1
    return prod((1 if pow(x,p//2,p) == 1 else -1)**e for p,e in factor(n).items())


def lift(a, x, m, power):
    """Lift x^2=a modulo odd m to m^power, including composite m."""
    assert m % 2 and gcd(2*x,m) == 1 and (a-x*x) % m == 0
    d = m
    while d < m**power:
        x = (x+(a-x*x)*pow(2*x,-1,d)) % (d*d)
        d *= d
    assert (x*x-a) % m**power == 0
    return x


def skips():
    # Formal reciprocity in F_2: repeated variables cancel by symmetric difference.
    for size in range(1, 23):
        cross = set()
        for i in range(size):
            for j in range(size):
                if i != j:
                    cross ^= {tuple(sorted((i,j)))}
        assert not cross
        # (b/t)=(H/t)(2H/U)(b/U); multiply by (b/R), use (b/i)=(H/i).
        U = set(range(size))
        R = U-{0}
        assert (U ^ R) == {0} and ({size} ^ U ^ {0}) == R | {size}
    # Greedy traces: exact initial pair, nonsquare gap. At t test *local*
    # square data at every relevant place. Never label the last pair global.
    for a,b,word in [(428569,2047364,[5,17,53,773]),
                     (1826569,8734684,[5,17,61,1069]),
                     (5461213,27055064,[5,37,257,5317])]:
        A,B = a*a,b
        U,V = prod(word[:-1]),prod(word[1:])
        n,t = word[0],word[-1]
        assert square(a*n-b) and square(a*n+b)
        for i,r in enumerate(word):
            assert A*(r-1)**2 < B*B < A*r*r and gcd(r,B) == 1
            assert all(p%4 == 1 for p in factor(r))
            assert square(A) == (i < 2)
            if i == 3:
                break
            A,B = A*r*r-B*B,B*r
            assert gcd(A,B) == 1
        assert B == b*U and not square(A*t*t-B*B)
        assert (A*t*t-B*B) > 0 and gcd(A*t*t-B*B,B*t) == 1
        # Include a place detecting the gap even after projection: A_2
        # nonsquare, both A_t and A_{t+1} nonzero squares there.
        gap = ((a*n)**2-b*b)*word[1]**2-(b*n)**2
        probe = next(p for p in range(3,1000,2) if factor(p)=={p:1}
                     and gcd(p,B*t*gap*A*(A*t*t-B*B))==1 and symbol(gap,p)==-1
                     and symbol(A,p)==symbol(A*t*t-B*B,p)==1)
        assert probe>2
        signs = []
        for p,e in factor(B).items():
            if p == 2:
                assert (A-(a*U)**2) % (p**(2*e)) == 0
                assert (a*U*t-B)%8 == (a*U*t+B)%8 == 1
                continue
            if b%p == 0:
                # Determine the admissible sign from signed factors, not (11).
                ok = [s for s in (-1,1) if symbol(s*a*U*t,p) == 1]
                assert ok
                for s in ok:
                    assert (A-(s*a*U)**2) % p**(2*e) == 0
                    assert symbol(V,p) == symbol(s,p)
                    if p%4 == 1:
                        lift(V,next(i for i in range(p) if (i*i-V)%p == 0),p,2*e)
                signs.append((p,ok))
            else:
                r, = [r for r in word[:-1] if r%p == 0]
                assert (A+(B//r)**2) % (p**(2*e)) == 0
                roots = [y for y in range(p) if (y*y-A)%p == 0]
                assert len(roots) == 2
                for y in roots:
                    x = lift(A,y,p,2*e)
                    assert symbol(x*t-B,p) == symbol(x*t+B,p) == 1
                assert symbol(t,p) == symbol(2*b*(U//r),p)
        for p in factor(t):
            assert symbol(A,p) == symbol(-B,p) == symbol(B,p) == 1
        assert symbol(b,n) == symbol(B,t) == 1
        assert symbol(t,U) == symbol(2*b,U)
        assert symbol(b,V) == symbol(2,U)
        print('B2: greedy local endpoint', word, 'gap prime', probe, 'old signs', signs)


def odd_history():
    # H=2: force an ordinary length-nine word. V is an integer square,
    # so every odd prime of the large entry b can use the positive sign.
    primes = [17,13,5,29,37,41,53,61,73]
    n = primes[0]
    ns = [n]
    h,period = 0,1
    for p in primes:
        if p==n:
            r = 4
        else:
            # b/v^2=r^2-1. Arrange the signed factors at fresh places.
            def valid(r):
                diff = r*r-1
                if diff%p==0 or symbol(n*diff,p)!=1:
                    return False
                if p != primes[-1]:
                    return True
                rem = ((r*r+1)*pow(n*diff,-1,p))**2-sum(pow(j*j,-1,p) for j in ns)
                return rem%p and symbol(rem,p)==1
            r = next(x for x in range(2,p) if valid(x))
            cut = p*p
            while cut**2 < 4*ns[-1]**3:
                cut *= p*p
            ns.append(cut)
        h += period*((r-h)*pow(period,-1,p)%p)
        period *= p
    tail = sum(Q(n*n,j*j) for j in ns[1:])+Q(n*n,ns[-1]**4)
    v = 1 << (6*ns[-1].bit_length()+period.bit_length())
    center = sum(isqrt(int(v*v*w)) for w in (1+1/tail,1/tail))
    u = center-(center-h*v)%period
    if u%2==0:
        u += period
    a,b = (u*u+v*v)//n,u*u-v*v
    assert a*n==u*u+v*v and gcd(a,b)==1 and b%2
    assert a*n-b==2*v*v and a*n+b==2*u*u
    A,B = a*a,b
    flags = []
    for i,j in enumerate(ns):
        assert A*(j-1)**2 < B*B < A*j*j and gcd(j,B)==1
        flags.append(square(A))
        if i==8:
            break
        A,B = A*j*j-B*B,B*j
    assert flags[:2]==[True,True] and not any(flags[2:]) and A%8==1
    U,V = prod(ns[:-1]),prod(ns[1:])
    assert square(V) and gcd(V,b)==1 and (A-(a*U)**2)%(b*b)==0
    assert (a*U*ns[-1]-2*(u*isqrt(V))**2)%b==0
    assert (a*U*ns[-1]-2*(v*isqrt(V))**2)%b==0
    for p,j in zip(primes[:-1],ns[:-1]):
        assert (A+(B//j)**2)%(j*j)==0
        assert symbol(ns[-1],p)==symbol(4*(B//j),p)
        roots = [y for y in range(p) if (y*y-A)%p==0]
        assert len(roots)==2 and all(symbol(2*y*ns[-1],p)==1 for y in roots)
    assert symbol(A,primes[-1])==symbol(2*B,primes[-1])==1
    assert symbol(b,n)==symbol(2,n) and symbol(B,ns[-1])==symbol(2,ns[-1])
    assert symbol(b,V)==symbol(2,U)*symbol(2,V)
    print('B2: H=2, seven intervening cuts, global square flags',flags)


def determinant(rows):
    a = [list(map(Q,row)) for row in rows]
    d = 1
    for i in range(len(a)):
        j = next(j for j in range(i,len(a)) if a[j][i])
        if j != i:
            a[i],a[j] = a[j],a[i]
            d = -d
        d *= a[i][i]
        for j in range(i+1,len(a)):
            c = a[j][i]/a[i][i]
            a[j] = [x-c*y for x,y in zip(a[j],a[i])]
    return d


def embeddings():
    # Direct binomial jets of the four REAL states. The extra indeterminate
    # rho=e3/w accounts for the unknown final error; no Delta ratio is used.
    R = Ring(6, (243,162,270,450,750,-1000))
    beta,n,m,z,w,rho = map(R.var,range(6))
    roots = (n,m,z,w)
    b = [beta,beta*n,beta*n*m,beta*n*m*z]
    tail = 1+rho+rho**2+rho**3
    tail.lost = 4*rho.top
    a = [None]*3+[b[3]*R.var(4,-1)*tail]
    for i in (2,1,0):
        s = (roots[i]*R.var(i+2,-1)*tail)**2
        assert s.top < 0
        t = s.coerce(1)
        term = t
        j = 0
        while (j+1)*s.top >= -22*162:
            j += 1
            term = term*s*Q(3-2*j,2*j)
            t += term
        t.lost = max((j+1)*s.top, t.lost if t.lost is not None else -10**9)
        tail = t
        a[i] = b[i]*R.var(i+1,-1)*tail

    def block(sign):
        js = []
        for i in range(3):
            N,M = roots[i:i+2]
            v = a[i+1]
            d,E = a[i]*N-sign*b[i], a[i]*N+sign*b[i]
            f = 4*a[i]*M
            js.append(2*f*d*M-4*v*E*M+(a[i]*N)**2*N+3*b[i]**2*N)
            if i == 0:
                h = f*d**2-v**3
            if i == 1:
                P = f**3*d**2-3*f**2*v**3+3*f*d*E**3-v*E**4
        assert h.leading() == (((3,3,-1,-2,0),Q(1,2)) if sign==1
                               else ((3,-1,1,0,0),16))
        return js+[P-64*js[2]*h,P]

    Z = block(1)+block(-1)
    rows, coeff = zip(*(x.leading() for x in Z))
    assert rows == ((2,7,-6,0,0),(2,2,7,-6,0),(2,2,2,7,-6),
                    (5,9,-5,7,-6),(5,5,1,5,-6),(2,-1,2,0,0),
                    (2,2,-1,2,0),(2,2,2,-1,2),(5,1,3,-1,2),(5,5,-3,3,0))
    assert coeff == (Q(1,16),)*3+(Q(1,4),2,16,16,16,-16384,256)
    assert (determinant(rows[:5]),determinant(rows[5:])) == (-84,34)
    assert [v.top for v in Z] == [3*t for t in (0,0,0,-9,15,288,480,800,1079,855)]
    assert Q(Z[3].top+Z[8].top,162) == Q(535,27)
    A,B = Z[0]*Z[2]*Z[8], Z[3]*Z[5]*Z[7]
    c = (9,10,-1,6,-4)
    assert A.leading() == (c,-64) and B.leading() == (c,64)
    L = A+B
    new, value = L.leading()
    assert new == (9,6,9,-2,-2) and value == -192 and L.top == 3*1063
    print('A1: direct jets det -84,34; cubic', new, value)
    # Enumerate weak compositions, not sorted index tuples.
    def counts(degree, slots):
        if slots == 1:
            yield (degree,)
        else:
            for i in range(degree+1):
                for rest in counts(degree-i,slots-1):
                    yield (i,)+rest

    def image(alpha):
        return tuple(sum(t*y for t,y in zip(alpha,col)) for col in zip(*rows))

    old = defaultdict(set)
    basis = {}
    for k in range(5):
        group = list(counts(k,10))
        assert len(group) == comb(9+k,k)
        for alpha in group:
            row = image(alpha)
            old[row].add(alpha)
            swapped = alpha[5:]+alpha[:5]
            wt = lambda r: R.weight(r+(0,))
            assert wt(row)+wt(image(swapped)) >= 3*288*k
            if min(alpha[0], alpha[2], alpha[8]):
                row = plus(row,tuple(x-y for x,y in zip(new,c)))
            assert row not in basis
            basis[row] = alpha
    collisions = {frozenset(v) for v in old.values() if len(v)>1}
    left = (1,0,1,0,0,0,0,0,1,0)
    right = left[5:]+left[:5]
    assert collisions == {frozenset((plus(left,m),plus(right,m)))
                          for d in (0,1) for m in counts(d,10)}
    assert (len(old),len(basis)) == (990,1001) and 2*(L.top-27)>3*288*4
    print('A1: 1 cubic + 10 quartic collisions, all 1001 resolved')


def crt():
    # Independent representative: reduce on the first modulus first.
    for C,word in [(2,[83,2027,328331,1563648851,2106519463017227]),
                   (3,[19])]:
        if C == 3:
            while len(word)<5:
                r = word[-1]
                low, t = 0,r
                while t-low > 1:
                    h = (low+t)//2
                    if (h*h+C)**3 >= r**5:
                        t = h
                    else:
                        low = h
                while gcd(t*t+C,2310*prod(word)) > 1:
                    t += 1
                word.append(t*t+C)
        assert all(y**3 >= x**5 for x,y in zip(word,word[1:]))
        n = word[0]
        v = 2310 << 400
        target = sum(Q(n*n,r*r) for r in word[1:])+Q(n*n,word[-1]**4)
        def lower(z):
            return isqrt(C*v*v*z.numerator//z.denominator)
        limit = lower(target+1)+lower(target)
        period = 2310*prod(word)
        base = isqrt(n-C)*v % n
        u = base+n*((1-base)*pow(n,-1,period//n) % (period//n))
        u = limit-(limit-u)%period
        assert (u-1)%(period//n)==0 and u%n == base and u*u>C*v*v
        assert (u*u+C*v*v)%n == 0
        a,b = (u*u+C*v*v)//n,2*u*v
        assert gcd(a,C*b)==gcd(b*C,prod(word))==1
        assert (a*n)**2-C*b*b == (u*u-C*v*v)**2
        A,flags = a*a,[]
        for i,r in enumerate(word):
            past = prod(word[:i])
            B = C*(b*past)**2
            assert A*(r-1)**2 < B < A*r*r and gcd(A,B)==gcd(r,B)==1
            flags.append(square(A))
            if i == 1:
                assert A == (u*u-C*v*v)**2
            assert (A-(a*past)**2)%(C*b*b) == 0
            odd = C*b*b
            while odd%2 == 0:
                odd //= 2
            # The entire odd entry denominator, without factoring u.
            lift(A,a*past,odd,3)
            for p in (3,5,7,11):
                lift(A,a*past,p,12)
            assert A%8 == 1
            y = 1
            for j in range(3,16):
                y += (((A-y*y)>>j)&1)<<(j-1)
                assert (A-y*y)%(2**(j+1))==0
            for h in word[:i]:
                t = isqrt(h-C)
                assert t*t+C == h
                assert (A+C*(b*past//h)**2)%(h*h) == 0
                lift(A,t*(b*past//h),h,6)
            A = A*r*r-B
            assert A > 0 and gcd(A,B*r*r)==1
        assert flags[:2] == [True,True]
        if C == 2:
            assert flags[2:] == [False]*3
        print('A2:', C,word,flags)


def edge(a,b,n):
    assert gcd(a,b)==1
    g = gcd(n,b)
    q,l = n//g,b//g
    raw = (a*n)**2-b*b
    assert raw>0 and square(raw)
    c = gcd(isqrt(raw),b*n)
    successor = isqrt(raw)//c,b*n//c
    H = 1+l%2
    assert a*q%2 and gcd(a*q-l,a*q+l)==H
    assert (H*l)%2==0
    U2,V2 = H*(a*q+isqrt(raw)//g), H*(a*q-isqrt(raw)//g)
    assert U2%2==V2%2==0 and square(U2//2) and square(V2//2)
    U,V = isqrt(U2//2),isqrt(V2//2)
    assert U>V>0 and gcd(U,V)==1 and 2*U*V==H*l
    assert (U-V)**2*b==2*U*V*(a*n-b)
    u = gcd(g,isqrt(raw)//g)
    assert c == g*u and (U-V)%H==(U+V)%H==0
    if square(U*V):
        R,S = isqrt(U),isqrt(V)
        L,Y,Z = R-S,U+V,R*S
        assert L>0 and 2*Z == Y-L*L and H*b==2*g*Z*Z
        assert 2*H*a*q == 2*(R**4+S**4) == Y*Y+2*L*L*Y-L**4
        assert H*u*successor[0]%Y==0
        return successor,U*V,(H,g,u,L,Y,Z)
    return successor,U*V,None


def denominator():
    # Polynomial checks before any division or modular cancellation.
    Y,l,k,L,d,D,T = map(Ring(7).var,range(7))
    r = k*(Y-L**2)
    P = 2*d*d*l**4+4*d*l*l*r+r*r
    C = 2*d*d*l**4-4*d*l*l*L*L*k+L**4*k*k
    (P-C-Y*k*(4*d*l*l+k*(Y-2*L*L))).vanishes()
    F = T*T+2*L*L*T*D-L**4*D*D
    ((Y*Y+2*L*L*Y-L**4)*D*D-F-(D*Y-T)*(D*Y+T+2*L*L*D)).vanishes()
    cases = set()
    count = 0
    for big in range(2,41):
        for small in range(1,big):
            if gcd(big,small)>1:
                continue
            H = 2 if big%2 and small%2 else 1
            l = 2*big*small//H
            v = (big*big+small*small)//H
            for q in range(1,min(v,55)+1):
                if v%q:
                    continue
                a = v//q
                for g in range(1,24):
                    if g*q<2 or gcd(a,g)>1 or g*(v-l)>=a:
                        continue
                    _,j,data = edge(a,g*l,g*q)
                    assert (big-small)**2*(g*q-1)<2*j
                    assert j == big*small
                    cases.add((H,g>1,gcd(g,(big**2-small**2)//H)>1))
                    count += 1
    assert len(cases)==6
    for a,b,n,m in [(17,1080,135,328),(41,2880,320,153)]:
        (p,q),_,(H,g,u,L,Y,Z) = edge(a,b,n)
        _,_,(h,j,_,l,_,z) = edge(p,q,m)
        d = H*u*j
        k = isqrt(d*h*n)
        assert k*k==d*h*n and k*Z==z*d
        T = 2*H*u*(d*l*l)**2
        num = H*u*((k*L*L-2*d*l*l)**2-2*(d*l*l)**2)
        D = num//Y
        assert D*Y==num and (num-T)%k==0 and T>0
        bracket = (T+L*L*D)**2-2*(L*L*D)**2
        assert bracket and d*h*g*bracket%k==0
        print('C: non-greedy (k,D,T,bracket)',k,D,T,bracket)
    (a,b),first,_ = edge(881,7200,9)
    _,second,_ = edge(a,b,20)
    assert 881*8 < 7200 < 881*9 and a*19 < b < a*20
    assert (first,second)==(400,20)
    print('C: greedy edges',count, 'types',len(cases), 'ordinary bases',first,second)


def controls():
    assert (13**2-12**2)==5**2 and (5*1217-156,5*1217+156)==(77**2,79**2)
    assert (5+13)%9==0 and symbol(12,1217)==symbol(2,13)==symbol(1217,3)==-1
    # Work directly in y, not in the subsequent additive gap.
    for H in (1,2):
        pos = neg = 0
        for t in range(7,200,4):
            k = t**3
            x = 2*t*(t**8//2048)+H
            a = H*(k*k+x**6)//2
            f = 4*a//(H*H)
            y0 = -t+H*x*((k*t-x**4)*pow(k*H*x,-1,f)%f)
            start = f*(H*k*x**3//16)-x**4
            y = y0+f*H*x*(-((k*y0-start)//(f*H*x*k)))
            b = H*(y*y-x*x)//2
            n = b//a+1
            m = b*n//(H*x*y)+1
            assert gcd(a,b)==gcd(b,n)==1 and a*n-b==H*x*x
            assert (a*n)**2-b*b == (H*x*y)**2 and b*n%(H*x*y)
            assert 4*a*x*m==H*(k+y**3)
            assert 2*a==H*(k*k+x**6)
            pos += k**3>1024*x
            neg += k**3<1024*x
        assert pos+neg==49
        print('Local controls H,positive,negative:',H,pos,neg)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    # Inherited comparison only, R8-X (1).
    lam = Q(208,125)
    h = 1/(lam-1)-1
    u = Q(3,2)+h/3
    lower,upper = 4+u*(2*lam-6),4+lam*(2*u-6)
    assert lam*(2*lam-3)>2*h/3
    assert max(lam*upper,2*lam**2*(2*h/3-lam*(2*lam-3)),4*(1-lam)-lower)<lower
    assert 5*h+14-5*lam+lam*lam*(7-6*lam)==Q(-8472676,162109375)
    triples()
    losses()
    skips()
    odd_history()
    denominator()
    embeddings()
    crt()
    controls()
    print('R9-RT-X checks complete; (10) fails as printed.')
