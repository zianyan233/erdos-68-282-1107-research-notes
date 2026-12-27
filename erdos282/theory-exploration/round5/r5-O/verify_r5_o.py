# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Exact finite checks for R5-O. No project imports or file I/O."""
import math
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm, prod, isqrt

if not __debug__:
    raise RuntimeError("assertions required")


def vp(n, p):
    assert n
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def div(x, y):
    q, r = divmod(x, y)
    assert not r
    return q


def res(x, m):
    return x.numerator * pow(x.denominator, -1, m) % m


def crt(x, m, y, n):
    return x + m * ((y-x)*pow(m, -1, n) % n)


def good(x):
    while (q := gcd(x, 2*3*559)) > 1:
        x //= q
    return x


def trace(a, b, limit=20):
    out = []
    for _ in range(limit):
        assert b % 2 and gcd(a, b) == 1 and b > 3*a
        n = ((b+a-1)//a) | 1
        d = a*n-b
        assert 0 <= d < 2*a and (not out or n > out[-1][2])
        if not d:
            assert a == 1 and n == b
            return out
        g = gcd(d, b*n)
        assert g == gcd(d, b*b)
        out.append((a, b, n, d, g))
        a, b = d//g, b*n//g
    return out


def jets(s, N):
    # Rows: phase, coefficient of X, ..., coefficient of X^N.
    z = [F(0), F(1)] + [F(0)]*(N-1)
    data = []
    A = T = F(0)
    for u in s:
        assert z[2] == A and z[3] == A*A-T
        data.append([u]+z[1:])
        z = [z[j]+sum(z[i]*z[j-i] for i in range(1, j))/u
             for j in range(N+1)]
        A += 1/u
        T += 1/u**2
    return list(zip(*data))


def dot(w, v):
    return sum(x*y for x, y in zip(w, v))


def reduce_rows(vs):
    # Exact row echelon; pivots need not be increasing.
    basis = []
    for v in vs:
        v = list(map(F, v))
        for i, b in basis:
            v = [x-v[i]*y for x, y in zip(v, b)]
        if any(v):
            i = next(i for i, x in enumerate(v) if x)
            basis.append((i, [x/v[i] for x in v]))
    return basis


def probes(J):
    cols = []
    for r in range(3, 6):
        U = reduce_rows(J[:r])
        E = reduce_rows(J[:r+1])
        if len(E) == len(U):
            continue
        w = [F(0)]*len(J[0])
        w[E[-1][0]] = 1
        for i, b in U[::-1]:
            w[i] = -dot(w, b)
        m = lcm(*(x.denominator for x in w))
        w = [int(m*x) for x in w]
        assert all(dot(w, v) == 0 for v in J[:r]) and dot(w, J[r])
        cols.append((r, w))
    assert len(cols) >= 2
    return cols[:2]


def det(rows):
    if not rows:
        return 1
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in rows[1:]])
               for i, x in enumerate(rows[0]) if x)


def audit(rows):
    count = loss = twins = active = 0
    for k in range(len(rows)):
        for end in range(k+2, len(rows)+1):
            block = rows[k:end]
            a, B, n, d, g = block[0]
            s = [F(v[3], v[0]) for v in block]
            j = gcd(B, lcm(*(v[4] for v in block[:-1])))
            D = B//j
            x = F(B, a)
            J = jets(s, 8)
            t = len(s)
            for i, row in enumerate(block):
                v = row[2]-s[i]
                part = x
                for m in range(2, 9):
                    assert res(v-part, D**m) == 0
                    part += J[m][i]*x**m
            for h in range(k+1):
                M = lcm(*(v[1] for v in rows[h:k+1]))
                G = prod(v[4] for v in rows[h:k])
                assert G % (M//B)**2 == 0 and M == D*(j*M//B)
                assert lcm(*(v[4] for v in rows[h:end-1])) % (M//D) == 0
                count += 1
                loss += M > B
            if t != 7:
                continue
            L = jets(s[1:], 8)
            assert det([list(v) for v in L[1:7]]) > 0
            assert F(rows[k+1][1], rows[k+1][0]) == B*F(n, d)
            leads = []
            ws = probes(L)
            for r, w in ws:
                S = dot(w, [v[2] for v in block[1:]])
                assert S and S % D**r == 0
                for T, b, start, X in [(J, B, 1, x), (L, rows[k+1][1], 0, B*F(n,d))]:
                    D0 = b//gcd(b, lcm(*(v[4] for v in block[1-start:-1])))
                    for m in range(1, 6):
                        y = sum(dot(w, T[q][start:])*X**q for q in range(3, 3+m))
                        assert res(F(S, D0**3)-y/D0**3, D0**m) == 0
                coeff = [dot(w, L[m])/((a*d)**m) for m in range(r, 6)]
                scale = lcm(*(u.denominator for u in coeff))
                leads.append(abs(int(scale*coeff[0])))
                assert res(S-sum(u*(B*a*n)**i for i, u in enumerate(coeff, r)), D**6) == 0
            # A wrong digit cannot pass the two comparisons when the bound applies.
            r, m = (v[0] for v in ws)
            assert gcd(r, m) == 1
            D1 = rows[k+1][1]//gcd(rows[k+1][1],lcm(*(v[4] for v in block[1:-1])))
            assert D1 % D == 0
            h = 5 if (r,m) == (3,5) else r
            K = j**6*prod(leads)*d**h
            K2 = K*j**6*leads[0]*r*d**(r-1)
            g_star = math.gcd(K, B)
            active += int(2 * a * g_star * K2 < B**2)
            for fake in (n-2, n+2, n+D**6*(a*d)**6*lcm(*(v[3] for v in block))**6):
                z, W = a*fake, B+d
                assert z != W
                if all(res(sum(dot(w, L[q])*(F(B*z, a*d)**q-F(B*W, a*d)**q)
                               for q in range(r0, 6)), D**6) == 0 for r0, w in ws):
                    assert K*(z-W) % B == g_star*K2*(z-W) % (B*B) == 0
                    assert g_star*K2*abs(z-W) >= B*B
            twins += 1
    return count, loss, twins, active


def audit_regression():
    # R5-RT: all labels are one, so D = B, D' = BZ and both clearers are one.
    B, Z = 98911, 99225
    W = B + 1
    delta = Z - W
    assert delta == 313
    b = B*Z
    ns = []
    for _ in range(6):
        ns.append(b + 1)
        b *= b + 1
    L = jets([F(1)]*6, 5)

    def diff(j):
        return [(-1)**(j-i)*math.comb(j, i) if i <= j else 0 for i in range(6)]

    for N, c in ((5, 49140), (6, 87882108)):
        w = [x+c*y for x, y in zip(diff(2), diff(3))]
        v = [x+B*y for x, y in zip(diff(5), diff(N-2))]
        for probe, order, lead in ((w, 3, 2), (v, N-1, math.factorial(N-2)*B)):
            assert gcd(*probe) == 1
            coeff = [dot(probe, row) for row in L[:N]]
            assert not any(coeff[:order]) and coeff[order] == lead
            S = dot(probe, ns)
            for X, D in ((B*Z, B*Z), (B*W, B)):
                assert (S-sum(u*X**q for q, u in enumerate(coeff))) % D**N == 0
        K = 2 * math.factorial(N-2) * B
        K2 = K * 2 * 3
        g_star = math.gcd(K, B)
        assert 0 < K2 * delta < B**2
        assert (g_star * K2 * delta) % (B**2) == 0


def high():
    for a, b in ((395,3719), (19636,373095), (157,1137), (3751,71289),
                 (14,183), (2,15), (190636,72925081345317786266665605839134679291871626739206856131296269)):
        rows = trace(a, b, 7 if a == 190636 else 16)
        if a == 395:
            assert max(v[0] for v in rows) == 5024
        if a == 19636:
            assert all(v[4] > 1 for v in rows)
        if a == 190636:
            assert [v[4] for v in rows] == [1,3,1,503,1,27,3]
        print("head, fees, (cohorts, historical losses, overlaps, active)", a,
              [v[4] for v in rows], audit(rows))
    # Additional synthetic rank and positivity controls.
    for s in ([F(1)]*6, [F(1, i) for i in range(1,7)], [F(43,26),F(78,43)]*3):
        J = jets(s, 8)
        for t in range(1, 7):
            for I in combinations(range(6), t):
                assert det([[v[i] for i in I] for v in J[1:t+1]]) > 0
        probes(J)


WORD = [(26,43,1), (43,78,3)]
S5 = [F(d,a) for a,d,g in WORD]


def root(a, p, k):
    x = next(i for i in range(p) if (i*i-a) % p == 0)
    q = p
    for _ in range(1,k):
        x += q*((a-x*x)//q * pow(2*x,-1,p) % p)
        q *= p
    assert (x*x-a) % q == 0
    return x


def seed(turns):
    k = turns+3
    q = 559**k
    b = crt((-43+13*root(-12,13,k)) % 13**k, 13**k,
            (-43+root(-2028,43,k)) % 43**k, 43**k)
    b = crt(b, q, 63, 108)
    assert b % 4 == 3 and vp(b,3) == 2
    return b


def pair(ns, i):
    return ns[i]-ns[i+1]-ns[i+2]+ns[i+3]


def replay(B, turns, R):
    q = R*4*559*(26*129)**turns
    x = B
    ns = []
    for a,d,g in WORD*turns:
        n = div(x+d, a)
        assert n % 2 and gcd(x,a) == 1 and gcd(x*n,d) == g
        q = div(q, a*g)
        x = div(x*n,g) % q
        assert gcd(x,d//g) == 1 and q % R == 0
        ns.append(n % R)
    return ns


def turns():
    for m in (7,13,20):
        B = seed(m)
        D = B//3
        R = B**8
        ns = replay(B, m, R)
        assert D > 9*m*m*3877 and D*D > 2*m*1118
        sets = [{0}]+[set() for _ in range(m)]
        for i,n in enumerate(ns):
            for j in range(min(m,i+1),0,-1):
                sets[j].update((z+n) % D**3 for z in sets[j-1])
        assert len(sets[m]) == (m**3+2*m+3)//3
        J = jets(S5*m, 7)
        for i in range(2*m-3):
            S = pair(ns,i)
            assert S % D**3 == 0
            Q = S//D**3
            for u in range(1,6):
                y = sum(pair(v,i)*F(B,26)**q for q,v in enumerate(J) if 3 <= q < 3+u)
                assert res(Q-y/D**3, D**u) == 0
        def long_pair(v, i):
            return v[i]-v[i+1]-v[i+6]+v[i+7]
        for i in (2,4):
            assert long_pair(ns,i) % B**3 == 0
        assert long_pair(J[3],2) == long_pair(J[3],4) > 0
        assert long_pair(J[4],2) < long_pair(J[4],4)
        assert (long_pair(ns,2)-long_pair(ns,4)) % D**4 == 0
        assert (long_pair(ns,2)-long_pair(ns,4)) % D**5
        assert pair(J[3],0) == pair(J[3],4) > 0
        assert pair(J[4],4) > pair(J[4],0)
        assert (pair(ns,4)-pair(ns,0)) % D**4 == 0
        assert (pair(ns,4)-pair(ns,0)) % D**5
        for i in range(m-6):
            assert (ns[2*i]-2*ns[2*i+6]+ns[2*i+12]) % B**3 == 0
        print("turns, middle, tested quotient powers", m,len(sets[m]),5)

    for b in (seed(13), 1279823121495, 798826915100096307):
        rows = trace(26,b,8)
        assert all(v[0] == WORD[i%2][0] for i,v in enumerate(rows[:6]))
        ns = [v[2] for v in rows]
        qs = [div(pair(ns,i), (rows[i][1]//3)**3) for i in range(3)]
        R = (b+43)**2+2028
        assert good(gcd(*qs[:2])) == good(R)
        assert good(R) == good(gcd(*qs))
        assert good(R) > 1 and gcd(good(R), b) == gcd(b,3877)
        n = ns[0]
        assert R == 26**2*(n*n+3)
        print("R bits, persistent good gcd bits",R.bit_length(),good(R).bit_length())
        if b == seed(13):
            print("genuine finite overlap audit",audit(rows))


def switched():
    for k,b in enumerate((3855159,1113371775,1279823121495),1):
        X = trace(26,b,2*k+1)[-1][1]
        z = F(X)
        ns = []
        for a,d,g in (WORD*3)[:5]:
            q = (z+d)/a
            n = q.numerator
            assert gcd(a*n-z.numerator,z.numerator*n) == g
            ns.append(n)
            z *= q/g
        diff = ns[0]-2*ns[2]+ns[4]
        assert vp(diff,3) == 2 and diff % (X//3)**3
        assert any(pair(ns,i) % (X//3)**3 for i in (0,1))
        assert 26*ns[0]-X == 12*X+559
        print("switch, v3(second difference)",k,vp(diff,3))


def pseudo(length=8):
    # One fixed finite sample of the infinite construction. Moduli by age.
    B = 9*5**100
    bs, ns, birth = [], [], []
    H = 3**10
    for i in range(length):
        a,d,g = WORD[i%2]
        bs.append(B)
        birth.append(B//9 if i == 0 else div(B, bs[-2]))
        assert gcd(B,2*559*3877) == 1 and vp(B,3) == 2
        r, mod = crt(1,2,(B+d)*pow(a,-1,H) % H,H), 2*H
        if i < 2:
            r = crt(r,mod,i+1,5)
            mod *= 5
        for h in range(i-1):
            age = i-h
            U = birth[h]
            if age == 2:
                y, q = ns[h], U**2
            else:
                q = U**5
                J = jets((S5*length)[h:i+1],4)
                X = F(bs[h],WORD[h%2][0])
                y = ns[h+age%2]+(age//2)*(ns[h+2]-ns[h])
                y += res(sum((v[-1]-v[age%2]-(age//2)*v[2])*X**m
                             for m,v in enumerate(J) if m in (3,4)),q)
            r = crt(r,mod,y,q)
            mod *= q
        L = B//isqrt(isqrt(isqrt(isqrt(B))))
        n = r+((B+L-a*r+a*mod-1)//(a*mod))*mod
        while True:
            assert B+L <= a*n < B+2*L
            if (gcd(n//g,B*559*3877) == 1 and (not i or gcd(n-ns[-1],birth[i-1]) == 1)
                    and (i < 2 or
                    gcd(div(n-ns[i-2],(bs[i-2]//9)**2),bs[i-2]//9) == 1)):
                break
            n += mod
        assert n % 2 and a*n-B > 2*a and gcd(a*n-B,B*n) == g
        assert not ns or n > 2*ns[-1]
        ns.append(n)
        B *= div(n,g)

    failed = []
    for k in range(length-2):
        B = bs[k]
        D = B//3
        a = WORD[k%2][0]
        assert gcd(ns[k+1]-ns[k],B//9) == 1
        J = jets((S5*length)[k:length],4)
        for i in range(k,length-2):
            assert (ns[i+2]-ns[i]-ns[k+2]+ns[k]) % D**3 == 0
            assert gcd(ns[i+2]-ns[i],(B//9)**3) == (B//9)**2
        for i in range(k,length-3):
            y = sum(pair(J[q],i-k)*F(B,a)**q for q in (3,4))
            assert res(pair(ns,i)-y,birth[k]**5) == 0
            assert pair(ns,i) % D**3 == 0
            if i == k and res(pair(ns,i)-y,D**4):
                failed.append(k)
        if k+4 < length:
            assert vp(ns[k]-2*ns[k+2]+ns[k+4],3) == 4
        sums = {}
        t = length-k
        for I in combinations(range(t),t//2):
            sig = (sum(i%2 for i in I),sum(i//2 for i in I))
            v = sum(ns[k+i] for i in I) % D**3
            assert sums.setdefault(sig,v) == v
        assert len(set(sums.values())) == len(sums)
    q0,q1 = [div(pair(ns,i),(bs[i]//3)**3) for i in (0,1)]
    measured = good(gcd(q0,q1))
    expected = good((bs[0]+43)**2+2028)
    assert measured != expected
    print("pseudo good gcd, predicted bits",measured,expected.bit_length())
    assert 0 not in failed and 1 in failed
    print("pseudo rows, fourth-order failures at starts",length,failed)


if __name__ == "__main__":
    audit_regression()
    high()
    turns()
    switched()
    pseudo()
    print("[EXACT COMPUTATION] PASS")
