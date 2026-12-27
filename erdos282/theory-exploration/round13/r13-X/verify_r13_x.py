# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact finite controls for R13-X. No theorem depends on search coverage."""
from collections import Counter, namedtuple
from fractions import Fraction as Q
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("run with assertions enabled")

Row = namedtuple("Row", "M V n g t s N U")


def square(x):
    return x >= 0 and isqrt(x)**2 == x


def order(x, p):
    assert x > 0
    j = 0
    while x % p == 0:
        x //= p
        j += 1
    return j


def step(M, V, fractions=False):
    assert M > 0 and V > 0 and M*M > 49*V
    n = 1 + isqrt((M*M-1)//V)
    g = gcd(M, n)
    t, s = n//g, M//g
    N, U = M*t, t*t*V - s*s
    assert n >= 8 and (n-1)**2*V < M*M <= n*n*V
    assert N//n == s and N % M == N % n == 0 and gcd(t, s) == 1
    assert (U == 0) == (V*n*n == M*M)
    assert U >= 0 and gcd(t, U) == 1
    if U:
        assert n**3*U < 4*N*N and n <= M
        assert g*g*U < 2*n*V
        assert N*N*V == M*M*(s*s+U)
    if fractions:
        R = Q(V, M*M)
        assert Q(1, n*n) <= R < Q(1, (n-1)**2)
        assert R-Q(1, n*n) == Q(U, N*N)
    return Row(M, V, n, g, t, s, N, U)


def orbit(M, V, length):
    for _ in range(length):
        row = step(M, V, M.bit_length() < 512)
        yield row
        if not row.U:
            return
        M, V = row.N, row.U


def gap(r):
    assert square(r.V*r.U) and r.U
    return Q(r.g*isqrt(r.V*r.U), r.V)


def error(r, v):
    h = gap(r)
    return 2*v.n - 2*r.n**2/h + h  # twice the rounding error


def tr(r):
    return 2+Q(4*r.s*r.s, r.U)


def power_trace(z, k):
    a, b = 2, z
    for _ in range(k):
        a, b = b, z*b-a
    return a


def class_pair(r, v):
    h = gap(r)
    F = error(r, v)
    assert h*h == r.n*r.n-Q(r.M*r.M, r.V)
    assert (2*v.n-F)**2 - h*h == 4*Q(v.M*v.M, v.V)
    assert Q(v.n*v.n*v.V-v.M*v.M, v.V) == F*v.n+(h*h-F*F)/4
    den = h.denominator * F.denominator
    assert (v.V*((F*den)**2-(h*den)**2)) % v.g == 0
    if not F:
        assert h.denominator == 1 and h % 2 == 0
        assert gap(v) == h/2 and tr(v) == power_trace(tr(r), 2)
    elif F == h:
        assert gap(v) == r.n and tr(v) == tr(r)
    return F


def gcd_check(r, v):
    J = gcd(r.t*r.s, v.s)
    assert v.s % J == 0 and r.g % (v.s//J) == 0
    dx = Q(16*r.V*(r.s*r.t)**2, r.U**2)
    dy = Q(4*v.s**2, v.U)
    assert dx == tr(r)**2-4 and dy == tr(v)-2
    assert (r.U*r.U*v.U*dx) % (J*J) == 0
    assert (r.U*r.U*v.U*dy) % (J*J) == 0


def cells():
    cnt = Counter()
    for M in range(8, 481):
        for V in range(1, 1+min(120, (M*M-1)//49)):
            r = step(M, V, True)
            if not r.U:
                cnt["end"] += 1
                continue
            cnt["strict"] += 1
            n, s, t, g, U = r.n, r.s, r.t, r.g, r.U
            b = isqrt(V)
            if square(V):
                k = t*b-s
                assert 0 < k*g < b and t*b >= n+1 and s >= n
                assert U == k*(2*s+k) >= 2*n+1
                assert (U == 2*n+1) == (M == n*n and b == n+1)
                cnt["sq"] += 1
                cnt["sharp"] += int(U == 2*n+1)
            else:
                for j in (b, b+1):
                    assert (s == j*t and t == 1) or abs(U-(V-j*j)*t*t) >= 2*j*t-1
                if V % U == 0 and square(V//U) and all(U % (p*p) for p in range(2, isqrt(U)+1)):
                    assert s % U == 0 and t*t*(V//U)-U*(s//U)**2 == 1
                    cnt["pell"] += 1
            for p in (2, 3, 5, 7):
                if t % p == 0:
                    assert U % p and (U+s*s) % p**(2*order(t, p)) == 0
            v = step(r.N, U)
            if v.U:
                gcd_check(r, v)
                cnt["gcd"] += 1
                if square(V*U):
                    F = class_pair(r, v)
                    cnt["gap"] += 1
                    cnt["double"] += int(F == 0)
                    cnt["repeat"] += int(F == gap(r))
    print("cells", sorted(cnt.items()))


def powers():
    N, tau = 128, Q(1, 10**10)
    r = (N+1)**2-1
    assert 16*N+(2*r+1)*N*6*tau-Q(r, 5) < -1
    assert 3*(r+1)*N*6*tau < Q(1, 10)
    eta = Q(1, 10**12)
    assert 27*eta < tau
    assert Q(5,64)+64*6*tau < Q(1,5)
    assert (10*128+2)*2*tau < 1
    assert 244*tau < Q(1,2) and 12*tau < Q(1,3)
    assert 1+4*4+4*54+4 <= 240
    ratios = sorted((a,b) for b in range(1,129) for a in range(1,257)
                    if gcd(a,b) == 1 and a-gcd(a,2*b) <= min(b,2*a-2*b))
    assert ratios == [(1,1), (2,1), (3,2), (4,3)]
    examples = [(24,2), (16,2), (2385,12), (140,5)]
    for (a,b), (M,V) in zip(ratios, examples):
        u,v = list(orbit(M,V,2))
        assert power_trace(tr(u),a) == power_trace(tr(v),b)
        F = class_pair(u,v)
        z = 2*u.n/gap(u)
        if a == 3:
            assert gap(u) == F*(z+1)
            assert Q(v.g*v.g*v.U, v.V) == F**2*(z+2)*z**2/4
        if a == 4:
            assert gap(u) == 7*F and gap(v) == F*(7*7-1)/2
    for i in range(3,60):
        for a in (Q(i),Q(2*i+1,2)):
            z = a*a-2
            for p,q,h,j in [(4,3,z,(z*z-1)/2),(3,2,z+1,a*z/2)]:
                n = h*power_trace(a,q)/2
                m = j*power_trace(a,p)/2
                assert 2*m-2*n*n/h+h == 1
                assert j*j == m*m-(n*n/h)**2+n*n
    print("power ratios", ratios, "witnesses", examples)


def odd_exit():
    trials = 0
    for k in range(6,55):
        M, V = 4*k*k-4, 4*k*k-4  # 1/((2k)^2-4), first gap 2
        r,v,w = list(orbit(M,V,3))
        assert gap(r) == 2 and error(r,v) == 0
        assert gap(v) == 1 and error(v,w) == 1 and gap(w) == v.n
        x = step(w.N,w.U)
        assert v.n % 2 and x.n == v.n**3-(v.n-1)//2 and error(w,x) == 1
        assert x.U > 0
        trials += 1
    rows = list(orbit(192,2,6))
    assert [r.V for r in rows] == [2]*6
    assert [gap(r) for r in rows[:4]] == [8,4,2,1]
    assert rows[-1].U == 3145168096063177073439746
    print("odd exits", trials, "192 exit", rows[-1].U)


def exit_factors():
    # T^2 and K^2-F^2, up to factors from the small parameters.
    # For S test the two linear factors z+2, z-1; for T test z^2-2.
    for z in range(3, 43):
        for e in range(1, 8):
            for f in range(1, 8):
                b = e*e*(z+2)*z*z-f*f
                assert (b+f*f) % (z+2) == (b+f*f-3*e*e) % (z-1) == 0
                assert 3*e*e != f*f
                c = e*e*(z*z-1)**2-f*f
                assert (c-e*e+f*f) % (z*z-2) == 0
                assert (e*e == f*f) == (e == f)
    print("exit factor tests", 40*7*7)


def refill(h):
    k = 1 << h
    a, y = 8, 3
    while a < k**4:
        a, y = 127*a+336*y, 48*a+127*y
    assert y % 2 and a*a-7*y*y == 1
    l = 1
    for e in range(3, 2*h):
        if ((7*l*y)**2+7) % (1 << (e+1)):
            l += 1 << (e-1)
    D = 7*l*y
    assert 1 <= l < k*k and (D*D+7) % (k*k) == 0
    V = (D*D+7)//(k*k)
    rows = list(orbit(D,V,h+2))
    assert rows[0].n == k and rows[0].t == k and rows[0].U == 7
    assert len(rows) == h+2
    orders = [order(D,2)]*2 + [order(r.n,2) for r in rows]
    for j,r in enumerate(rows[1:]):
        assert r.g == l*(k >> j) and (r.s,r.t) == (7*y,a)
        assert r.V == r.U == 7
        a,y = 2*a*a-1,2*a*y
    price = sum(sorted(orders)[:-2])
    assert price >= sum((h-j+1)//2 for j in range(2,h))
    return D,V,price


def return_replay():
    # Two actual returns, not independent fits to successive cells.
    rows = list(orbit(5355,43,24))
    assert len(rows) == 24 and rows[-1].U
    assert [r.V for r in rows[:7]] == [43,26002,7,7,7,7,103082258168984955935720010719767]
    assert [r.n for r in rows[:6]] == [817,27132,6614432,13387608734,
                                        109686699886580017,14726036881283565133674287078809]
    assert [r.t for r in rows[:3]] == [817,4,2024]
    assert [gap(r) for r in rows[2:5]] == [3268,1634,817]
    assert error(rows[2],rows[3]) == error(rows[3],rows[4]) == 0
    assert error(rows[4],rows[5]) == 1
    prices = []
    for p in (2,19,43):
        orders = [order(5355,p)]*2
        for r in rows[:6]:
            orders.append(order(r.n,p))
            assert max(orders) == order(r.N,p)
        prices.append(sum(sorted(orders)[:-2]))
    assert prices == [1,3,2]
    last = rows[-1]
    print("return 5355 K6 orders", prices, "bits n23/M24/V24",
          last.n.bit_length(), last.N.bit_length(), last.U.bit_length())
    rows = list(orbit(472,38,4))
    assert [r.V for r in rows] == [38,2518,2637414,38] and rows[2].t == 1
    print("return 472 lifts", [r.V for r in rows])


def guard(r):
    # Includes 2 via mod 4; odd witnesses persist at primes dividing s.
    return {p for p in (2,3,7,11,19,23,31,43,47,59,67,71,79,83,103,107,127)
            if r.M % p == 0 and
            (r.V % 4 in (2,3) if p == 2 else pow(r.V,(p-1)//2,p) == p-1)}


def search():
    hist = Counter()
    for q in range(50,1025):
        for a in range(1, (q-1)//49+1):
            if gcd(q,a) != 1:
                continue
            for i,r in enumerate(orbit(q,a*q,9)):
                if not r.U:
                    hist[i] += 1
                    break
            else:
                hist[9] += 1
    assert hist == {0:25,1:19,2:12,3:7,4:1,9:6441}
    print("stop index (9 = survived 9)",sorted(hist.items()))
    for n in (8,12,120):
        seq = list(orbit(n*n,(n+1)**2,4))
        print("sharp",n,"roots",[r.n for r in seq],"post",[r.U for r in seq])
        assert seq[0].U == 2*n+1
        if n == 12:
            assert [r.V for r in seq] == [169,25,289,1393]
        else:
            assert seq[-1].U == 0
    failed = list(orbit(162,162,4))
    assert all(map(guard,failed[:3])) and not guard(failed[-1]) and not failed[-1].U
    print("guard fails",[(r.n,r.V,sorted(guard(r))) for r in failed])
    for M,V in [(50,50),(144,169)]:
        rows = list(orbit(M,V,24))
        assert len(rows) == 24 and rows[-1].U
        for r,v in zip(rows, rows[1:]):
            keep = {p for p in guard(r) if r.s % p == 0}
            arrivals = {p for p in (2,3,7,11,19,23,31,43,47) if r.t % p == 0}
            assert keep | arrivals <= guard(v)
        changes = sum(not square(r.V*r.U) for r in rows)
        hits = [j for j,r in enumerate(rows) if not guard(r)]
        if M == 50:
            assert not hits
        print("fixed", (M,V), "guard misses", hits, "changes",changes,
              "bits n23/M24/V24", *(x.bit_length() for x in (rows[-1].n,rows[-1].N,rows[-1].U)))


def mod5():
    edges = set()
    for a in (1,4):
        for b in (1,4):
            for c in (1,4):
                if a*b*c % 5 == 1:
                    for t in (2,3):
                        u = (a+b+c)*pow(1-t,-1,5) % 5
                        edges.add((u,u*t % 5))
    assert edges == {(1,2),(1,3),(2,4),(3,4)}
    print("X12 +",sorted(edges))


if __name__ == "__main__":
    cells()
    powers()
    odd_exit()
    exit_factors()
    print("refill (h,D,V,dyadic price)", [(h,*refill(h)) for h in (3,4,6,8)])
    mod5()
    return_replay()
    search()
    print("[EXACT COMPUTATION] R13-X PASS")
