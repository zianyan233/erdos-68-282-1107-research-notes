# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent, read-only audit. The subject runs only in the coverage test."""
import ast
import contextlib
import hashlib
import io
import runpy
import sys
from collections import namedtuple
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, isqrt, lcm, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "r14-X"
DOC, SRC = ROOT / "report.md", ROOT / "verify_r14_x.py"
PINS = ("83b4ad620dcca8a0a7d2f333b0ffcf02d738617fc334156d9f938da296485726",
        "e59338610221be8bee19f57c29d8ab3a4b472a7cee541759385befef07b50f35")
Cut = namedtuple("Cut", "x2 n M V g s t H2 U after runner paid")


def square(q):
    a = q.numerator*q.denominator
    return a >= 0 and isqrt(a)**2 == a


def root(q):
    assert square(q)
    return Q(isqrt(q.numerator*q.denominator), q.denominator)


def replay(seed, lift, count, layers=False):
    """Use the residual for the ceiling, never a predicted lift or root."""
    history = [seed, seed]
    rem = Q(lift, seed**2)
    rows = []
    runner, paid = seed, 1
    for _ in range(count):
        if not rem:
            break
        x2 = 1/rem
        lo = isqrt(x2.numerator//x2.denominator)
        n = lo + (lo**2 != x2)
        assert (n-1)**2 < x2 <= n**2
        M = lcm(*history)
        V = M*M*rem
        assert V.denominator == 1 and V > 0
        V = int(V)
        history.append(n)
        after = lcm(*history)
        g = gcd(n, M)
        s, t = after//n, after//M
        gap = n*n-x2
        rem -= Q(1, n*n)
        post = after**2*rem
        assert post.denominator == 1 and post >= 0 and (not post) == (not gap)
        U = int(post)
        assert s*g == M and t*g == n and gcd(s,t) == gcd(t,U) == 1
        assert U == V*t*t-s*s and gap*V == U*g*g
        if layers:
            # At each prime the minimum over one-deletion maxima is second largest.
            q = gcd(*(lcm(*(history[:i]+history[i+1:])) for i in range(len(history))))
            k, rest = divmod(prod(history), q*after)
            assert not rest and q == lcm(runner,g) and k == paid*gcd(runner,n)
            assert Q(after,q) == Q(M*t*gcd(runner,n), runner*g)
            runner, paid = q,k
        rows.append(Cut(x2,n,M,V,g,s,t,gap,U,after,runner,paid))
    return rows


def unit(a, b, A, exponent):
    """Binary exponentiation by multiplication matrices in Z[sqrt(A)]."""
    x,y = 1,0
    for bit in bin(exponent)[2:]:
        x,y = x*x+A*y*y, 2*x*y
        if bit == '1':
            x,y = x*a+A*y*b, x*b+y*a
    assert x*x-A*y*y == 1
    return x,y


def x4():
    strict = stops = ones = 0
    for b in range(1,71):
        for M in range(1,761):
            a,*tail = replay(M,b*b,2)
            if not tail:
                assert M%b == 0
                stops += 1
                continue
            strict += 1
            m = tail[0].n
            n = a.n
            if n == 1:
                ones += 1
                assert (m == 1) == (2*M*M <= b*b)
            else:
                assert m >= 2
            assert a.g < b and a.s >= n and a.U >= 2*a.s+1
            assert (a.U == 2*n+1) == (M == n*n and b == n+1)
            assert a.after**3 > 4*(m-1)**4
    assert replay(3,16,2)[1].n == replay(4,9,2)[1].n == 2
    assert replay(9,16,2)[1].n == 4 and 9**3 < 4*4**4
    x,y = replay(25,9,2)
    assert x.n == 9 and y.n == 23 and 9**3 < 4*22**4 < x.after**3
    for n in [*range(2,502),10**6,10**24]:
        a,b = replay(n*n,(n+1)**2,2)
        assert a.U == 2*n+1 and a.s == n and a.t == 1
        assert 4 < Q(a.after**3,(b.n-1)**4) < 4+Q(128,n)
    for b in range(2,63):
        for delta in (1,2):
            a,c = replay(b**3,b*b+delta,2)
            assert (a.n,a.g,a.U) == (b*b,b*b,delta) and bool(c.U) == (delta==2)
        for A,x,y in [(b*b-1,b,1),(b*b+1,2*b*b+1,2*b)]:
            T,v = unit(x,y,A,17)
            a,c = replay(A*v,A,2)
            assert (a.g,a.n,a.U,c.n,c.U) == (1,T,A,T*T,A)
    for r in range(1,9):
        T,y = unit(3,2,2,r+1)
        run = replay(2*y*2**r,2,r+2)
        assert len(run) == r+2 and all(c.U == 2 for c in run)
        assert [c.g for c in run[:-1]] == [2**i for i in reversed(range(r+1))]
    exits = 0
    for T0 in range(2,59):
        for h0 in range(1,2*T0):
            # Non-minimal clearing scale changes g but not roots or gaps.
            scale = 3 if T0%2 else 1
            V = T0*T0-1
            M = h0*V*scale
            V *= scale**2
            h,T = h0,T0
            for _ in range(20):
                a,c = replay(M,V,2)
                assert (a.n,a.H2) == (h*T,h*h)
                if h%2 == 0:
                    h,T = h//2,2*T*T-1
                elif h == 1:
                    h = T
                else:
                    b = (h-1)//2
                    j = gcd(c.n*c.n,a.n**2*(T*T-1))
                    assert j == gcd(b,T)**2*gcd((b+1)**2,T*T-1)
                    assert c.H2 == h*T*T+b*b and c.U*j >= c.H2
                    assert c.U*h**3 >= 16*T*T
                    assert not (square(c.H2) and c.n % root(c.H2) == 0)
                    if h == T:
                        assert j <= 2*(T+1) and 3*c.U >= T*T
                    exits += 1
                    break
                assert c.n == h*T and c.H2 == h*h
                M,V = c.M,c.V
            else:
                raise AssertionError("unexpected alignment length")
    print("X4 square strict/end/n=1:",strict,stops,ones,"integral exits:",exits)


# Polynomial coefficients in d, ascending. No interpolation or sampled fitting.
def trim(c):
    while len(c)>1 and not c[-1]:
        c.pop()
    return c


def add(*ps):
    c = [0]*max(map(len,ps))
    for p in ps:
        for i,a in enumerate(p):
            c[i] += a
    return trim(c)


def mul(*ps):
    c = [1]
    for p in ps:
        d = [0]*(len(c)+len(p)-1)
        for i,a in enumerate(c):
            for j,b in enumerate(p):
                d[i+j] += a*b
        c = d
    return trim(c)


def ev(c,x):
    y = 0
    for v in reversed(c):
        y = y*x+v
    return y


def polynomial_proof():
    # sqrt(1+(d-2)t)^2 = 1+(d-2)t fixes the series by convolution.
    h = [[1],[-1,Q(1,2)]]
    for n in range(2,6):
        h.append(mul([Q(-1,2)],add(*(mul(h[i],h[n-i]) for i in range(1,n)))))
    f = [0,-2,-1,2,1]
    shifted = [[comb(j,i)*f[j] for j in range(i,5)] for i in range(5)]
    def term(r):
        return add(*(mul(shifted[i],h[i-r]) for i in range(max(0,r),5)))
    cert = [term(-1)]
    B = []
    for k in (0,1,-1,2,-2):
        v = [0]
        for i in reversed(range(5)):
            v = add(mul(v,[k,-1]),term(i))
        cert.append(v)
        B.append(mul([k,-1],v,v))
    cert.extend(add(x,mul([-1],y)) for x,y in combinations(B,2))
    primes = (11,13,19,3,13,11,19,13,29,19,11,11,17,31,11,19)
    for idx,(c,p) in enumerate(zip(cert,primes,strict=True)):
        assert 1 <= len(c) <= 10 and any(c)
        for a in (-2,2):
            while ev(c,a) == 0:
                # Exact division from the constant term.
                out = []
                last = 0
                for x in c[:-1]:
                    last = Q(last-x,a)
                    out.append(last)
                assert mul(out,[-a,1]) == c
                c = out
        den = lcm(*(x.denominator for x in c))
        ints = [int(den*x) for x in c]
        v = [x//gcd(*ints) for x in ints]
        if not idx:
            assert v == [40,-28,70,63] or v == [-40,28,-70,-63]
        assert all(p%i for i in range(2,p))
        assert v[-1]%p and all(ev(v,r)%p for r in range(p))
    return len(cert)


def check_s(rows):
    a,b,c = rows[:3]
    H = root(a.H2)
    z = 2*a.n/H
    C = 2*b.n-2*a.n**2/H+H
    assert 0 < C < 1 and z>2 and C*(z+1)==H and not square(z+2)
    assert 4*b.n == C*z*(z-1)*(z+2)
    assert 4*b.H2 == C*C*z*z*(z+2)
    T2 = 4*b.n**2/b.H2
    assert T2 == (z+2)*(z-1)**2 and a.U*(z*z-4) == 4*a.s*a.s
    assert square(c.V*(z-2)) and square(c.V*b.V*(z+2))
    assert 64*c.x2 == (C*z*(z*z-1)*(z+2))**2*(z-2)
    D0 = (T2-2)/2
    assert b.H2*(D0**2-1) == 4*c.x2
    p = c.n
    norm = (4*p*p+4*c.x2)**2-16*p*p*b.H2*D0**2
    assert norm == 16*((p*p-c.x2)**2-p*p*b.H2)
    assert (norm*c.V**2*b.H2.denominator) % (c.g*c.g) == 0
    for x in rows[2:4]:
        q,r = x.s,x.t
        assert x.M%q == 0 and gcd(q,r)==1 and x.n == x.M//q*r
        assert q*q+x.U == x.V*r*r and x.U>0
        # Remove the radical from (6), including the negative-left case.
        diff = (x.M//q)*x.U-r*x.V
        assert diff<0 or diff**2 < x.V*q*q
    return z,C


def x3():
    count = 0
    for a in (2,6,10,14,18,22,74,102):
        A = a*a-1
        for k in range(3,34,2):
            T,y = unit(a,1,A,k)
            r = root(Q(T+1,a+1))
            assert r.denominator == 1 and T%4 == 2
            rows = replay((2*T+1)*A*y,4*A,4)
            assert check_s(rows) == (2*T,Q(1,2))
            assert rows[0].g == 2*T+1 and rows[1].g == T*(a+1)*r/2
            assert rows[0].U == A and rows[1].U == 2*(a-1)
            count += 1
    for D,V,z,C,posts in [
        (2385,12,52,Q(1,2),[3,2,8052377,13667206980786848]),
        (5630366,2583,576,Q(2,3),[287,574,574,574]),
        (15912,975,50,Q(2,5),[39,3,3,3])]:
        rows = replay(D,V,5)
        assert check_s(rows) == (z,C) and [x.U for x in rows[:4]] == posts
    print("X3 Pell prefixes:",count,"explicit S: 3 direct polynomial certificates:",polynomial_proof())


def local(a,b):
    """Compute exp(2G) for all primes at once using rational norm numerators."""
    S = a.after//a.g
    j = gcd(S,b.s)
    assert S == a.s*a.t and b.M%a.after == 0 and b.g%(S//j)==0
    assert j*b.g >= S and b.n*2*j*j*b.V > S*S and b.t*S <= b.n*j
    # For u=(1+r)/(1-r), r=x/n, use r^2 rather than s,t.
    x = a.x2/a.n**2
    y = b.x2/b.n**2
    A = 16*x/(1-x)**2
    B = 4*y/(1-y)
    assert A*a.U**2 == 16*a.V*S*S and B*b.U == 4*b.s*b.s
    common = gcd(A.numerator,B.numerator)
    assert (common*a.U**2*b.U)%(j*j) == 0
    assert (64*j*j*a.V)%common == 0
    assert a.U**2 % A.denominator == b.U % B.denominator == 0
    if square(x) and square(y):
        X = ((1+root(x))/(1-root(x)))**2
        Y = (1+root(y))/(1-root(y))
        assert gcd((X-1).numerator,(Y-1).numerator)**2 == common
        for i,k in product(range(1,4),repeat=2):
            v = X**i/Y**k
            assert v == 1 or common <= max(v.numerator,v.denominator)**2
    return j,common


def x2():
    counts = [0]*5
    matches = [0]*5
    for M in range(12,226):
        for V in range(2,51):
            if 49*V >= M*M:
                continue
            rows = replay(M,V,6)
            x = rows[0].x2
            for d,c in enumerate(rows[1:]):
                prev = rows[d]
                x = x*(x+prev.H2)/prev.H2
                assert x == c.x2
                if c.U:
                    local(rows[0],c)
                    counts[d] += 1
                    matches[d] += square(V*c.V)
    assert counts[:3] == [8801,8734,8714] and matches[:3] == [267,262,137]
    for D,V,d,J,C in [(12,2,1,6,72),(21,3,3,273,99372),(45,11,3,63,7938),
                      (48,25,1,24,9216),(15,2,2,165,108900),(17,3,3,85,1156)]:
        rows = replay(D,V,d+1,True)
        a,b = rows[0],rows[-1]
        assert square(a.V*b.V) and local(a,b) == (J,C)
        if D == 45:
            assert C%4 == 2  # half-integral dyadic common order
        if D == 15:
            assert b.s > a.g*J
        if D == 17:
            assert C < J*J  # cannot discard denominator costs
    for D,V,expected,J in [(182,203,[203,7,203],1),(17,3,[3,11,211,3675],85)]:
        rows = replay(D,V,len(expected),True)
        assert [a.V for a in rows] == expected
        assert all(not square(i*j) for i,j in combinations(expected[:-1],2))
        a,b = rows[0],rows[-1]
        S = a.s*a.t
        assert local(a,b)[0] == J and b.runner%(S//J) == 0
        assert (b.paid//rows[-2].paid)*J >= gcd(rows[-2].runner,S)
        assert prod(x.t for x in rows[1:-1])*a.g % (b.s//J) == 0
    # Two alternatives for e; include the range outside the stated budget.
    ratios = {(l,k) for l in range(1,514) for k in range(1,257)
              if gcd(l,k)==1 and 2*k-(2-l%2)<=l<=k+(2-l%2)}
    assert ratios == {(1,1),(2,1),(3,2),(4,3)}
    def trace(a,r):
        y = a.x2/a.n**2
        return 2*sum(comb(2*r,2*i)*y**i for i in range(r+1))/(1-y)**r
    for D,V,l,k in [(24,2,1,1),(16,2,2,1),(2385,12,3,2),(140,5,4,3)]:
        a,b = replay(D,V,2)
        assert trace(a,l) == trace(b,k)
        assert trace(a,l+1) != trace(b,k)
    # Test (12) on abstract log scales: no boundary costs, alpha=4Li,
    # nu=Lj=2^d Li, log J=Li, Li=1. This is NOT an orbit.
    def accepts(d,budget):
        high,low = sorted([4,2**d],reverse=True)
        return budget*low>high and 2*budget>high
    assert accepts(3,64) and not accepts(7,64) and not accepts(10,64)
    # Exact shift obstruction in 4.5, then compose with non-linear traces.
    R0,R = [2],[0,1]
    for _ in range(8):
        P = mul(add(R,[1]),add(R,[1]),add(mul(R,R),[-4]))
        A = add(mul(R,R),R,[-2])
        assert P == add(mul(A,A),mul([-4],R),[-8])
        assert 1 < len(R)<len(A)
        R0,R = R,add(mul([0,1],R),mul([-1],R0))
    print("X2 distances 1-5:",counts,"same class:",matches)
    print("X2 ramified 2,3 / rational / absorption / wrong reverse bound: checked")


def rank(word):
    pivots = {}
    for x in word:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def x1():
    hist = dict.fromkeys("SABC",0)
    for word in product((1,2,3,4,5,8,16),repeat=5):
        # Two independent descriptions of finite-window obstructions.
        eq = any(a==b for a,b in zip(word,word[1:]))
        test = ("S" if eq else "A" if len(set(word))<5 else
                "B" if rank(word)<5 else "C")
        sizes = set()
        for mask in range(1,32):
            s = 0
            for h,x in enumerate(word):
                if mask>>h & 1:
                    s ^= x
            if not s:
                sizes.add(mask.bit_count())
        assert (rank(word)==5) == (not sizes)
        assert test == ("S" if eq else "A" if 2 in sizes else "B" if sizes else "C")
        hist[test] += 1
    word = []
    for i in range(12):
        word.append(1)
        start = len(word)
        word += [1 << (start+j) for j in range(2**i)]
    for width in range(2,12):
        late = [i for i in range(len(word)-width+1) if rank(word[i:i+width])<width]
        assert all(i<50 for i in late) and word.count(1)==12
    assert rank([1,2,4,8,16]) == 5 and rank([1,2,3]) == 2
    assert rank([1,2,1,4,8,4]) == 4
    print("X1 finite S/A/B/C priority:",list(hist.values()),"sparse revisit control: checked")


def returns(rows, bound, peak):
    ends = [0]+[i for i,c in enumerate(rows,1) if 0<c.U<=bound]
    return [b for a,b in zip(ends,ends[1:]) if any(c.U>peak for c in rows[a:b-1])]


def ord2(x):
    return (x & -x).bit_length()-1


def guard_checks():
    sieve = bytearray([1])*1500
    for k in range(2,39):
        if sieve[k]:
            for j in range(k*k,1500,k):
                sieve[j] = 0
    squares = {p:{(-i*i)%p for i in range(1,p)} for p in range(3,1500) if sieve[p]}
    squares[4] = {3}
    def first(row):
        E = row.after//row.runner
        tests = [m for m in squares if E%(2 if m==4 else m)==0]
        assert 4 in tests or any(m%4==3 for m in tests)
        assert all(row.U % m in squares[m] for m in tests)
        return next((b for b in range(1,10001) if all(b%m in squares[m] for m in tests)),10001)
    seq = replay(31,11,20,True)
    minima = []
    for j,c in enumerate(seq,1):
        # Strong form (18) simultaneously for the tested prime powers.
        for p in [2]+[q for q in squares if q!=4]:
            E = c.after//c.runner
            if E%p:
                continue
            power = 1
            while E%p==0:
                power *= p
                E //= p
            winners = [d.n for d in seq[:j] if (c.after//d.n)%p]
            assert len(winners)==1 and (c.U+(c.after//winners[0])**2)%power**2 == 0
        minima.append(first(c))
        assert c.U>=minima[-1]>max(10,j) and not square(c.U)
    assert minima == [11]*2+[59]*2+[299]*5+[4259]*6+[2771,4259,10001,4259,4259]
    bad = replay(51,28,3,True)
    assert [c.after//c.runner for c in bad] == [10,370,37]
    assert [c.U for c in bad] == [199,12331,10] and all(first(c)>10 for c in bad[:2])
    stop = replay(117,77,6,True)
    assert [c.n for c in stop] == [14,44,396,11396,1333332]
    assert [c.U for c in stop] == [1403,8291,10,1,0]
    assert [ord2(c.after) for c in stop[:2]] == [1,2]
    assert returns(stop,1,10) == [4] and returns(stop,0,10) == []
    print("X5 guard: 20 cuts, step 15->16:",minima[14:16],"step 18 capped; both failures replayed")


def x5():
    hits = []
    for D,V in product(range(1,121),range(2,31)):
        if D*D>49*V:
            js = returns(replay(D,V,5),30,300)
            if len(js)>=2:
                hits.append((D,V,js))
    assert hits == [(56,30,[2,5])]
    a = replay(56,30,6,True)
    ledger = [(11,1,56,11,494,616,56,1),(28,28,22,1,10,616,56,28),
              (195,1,616,195,794,120120,56,28),(4263,21,5720,203,1546,24384360,168,196),
              (620165,13195,1848,47,10,1146064920,316680,1372)]
    assert [(r.n,r.g,r.s,r.t,r.U,r.after,r.runner,r.paid) for r in a[:5]] == ledger
    assert a[-1].U==42474 and all(c.H2>0 and ord2(c.after)==3 for c in a)
    assert returns(a,30,494) == [5] and returns(a,9,300) == []
    assert Q(30,56**2)-sum(Q(1,c.n**2) for c in a[:5]) == Q(10,1146064920**2)
    print("X5 unique hit:",hits,"lifts:",[30]+[c.U for c in a])
    b = replay(95,81,6,True)
    assert returns(b,81,700)==[2,5] and [ord2(c.after) for c in b[:5]] == [0,1,2,2,2]
    assert [c.U for c in b] == [776,79,7971,30536699,23,37617902]
    assert b[1][-3:] == (2090,95,19) and b[4][-3:] == (681411060,123310,3610)
    c = replay(472,38,4,True)
    assert [x.U for x in c] == [2518,2637414,38,1468582] and c[2][-3:] == (26349400,129800,59)
    d = replay(5355,43,6,True)
    assert [x.U for x in d] == [26002,7,7,7,7,103082258168984955935720010719767]
    assert d[1][-3:] == (17500140,101745,357) and [root(x.H2) for x in d[2:5]] == [3268,1634,817]
    for p,e in [(2,1),(19,3),(43,2)]:
        assert d[-1].paid%p**e==0 and d[-1].paid%p**(e+1)
    options = {t for n in (1,2,3) for t in combinations_with_replacement((0,1,4),n)
               if 1 in t and sum(t)%8==6}
    assert options == {(1,1,4)}
    for h in range(3,8):
        k = 2**h
        x,y = unit(8,3,7,2*h+1)
        assert x>=k**4 and y%2
        ell = next(l for l in range(1,k*k,2) if ((7*l*y)**2+7)%(k*k)==0)
        D = 7*ell*y
        run = replay(D,(D*D+7)//(k*k),h+2)
        assert run[0].n==k and all(c.U==7 for c in run)
        assert [root(c.H2) for c in run[1:]] == [ell*2**i for i in reversed(range(h+1))]
    guard_checks()


def coverage():
    """Instrument the pinned subject separately, not as an oracle for replay."""
    code = SRC.read_text(encoding="utf-8")
    report = DOC.read_text(encoding="utf-8").splitlines()
    assert [i for i,s in enumerate(report,1) if "EffectiveSubspace" in s or "Vojta" in s] == [508,509]
    assert "CONDITIONAL" in report[508] and "Vojta" not in code and "EffectiveSubspace" not in code
    tree = ast.parse(code)
    assert {n.module for n in ast.walk(tree) if isinstance(n,ast.ImportFrom)} == {
        "math","fractions","itertools","typing"}
    funcs = {n.name for n in ast.walk(tree) if isinstance(n,ast.FunctionDef)}
    checks = {n.lineno for n in ast.walk(tree) if isinstance(n,ast.Assert)}
    stmts = {n.lineno for n in ast.walk(tree) if isinstance(n,ast.stmt)}
    lines,calls = set(),set()
    name = str(SRC)
    def trace(frame,event,arg):
        if frame.f_code.co_filename != name:
            return None
        if event=="call":
            calls.add(frame.f_code.co_name)
        if event=="line":
            lines.add(frame.f_lineno)
        return trace
    out,err = io.StringIO(),io.StringIO()
    old = sys.gettrace()
    try:
        with contextlib.redirect_stdout(out),contextlib.redirect_stderr(err):
            sys.settrace(trace)
            runpy.run_path(name,run_name="__main__")
    finally:
        sys.settrace(old)
    assert not err.getvalue() and out.getvalue()=="\n".join(report[533:571])+"\n"
    assert not funcs-calls and not checks-lines
    assert stmts-lines == {410}, sorted(stmts-lines)
    print("Subject coverage: functions",len(funcs),"assert starts",len(checks),
          "unreached statement starts",sorted(stmts-lines))
    print("Subject stdout: 38 lines identical; stderr empty")


if __name__ == "__main__":
    if not __debug__ or not sys.dont_write_bytecode:
        raise RuntimeError("Use python3 -B without optimization")
    for path,pin in zip((DOC,SRC),PINS):
        if hashlib.sha256(path.read_bytes()).hexdigest()!=pin:
            raise ValueError("audited input changed: "+str(path))
    x4()
    x3()
    x2()
    x1()
    x5()
    coverage()
    print("R14-RT-X PASS (finite checks only)")
