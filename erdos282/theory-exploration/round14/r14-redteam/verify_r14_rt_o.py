# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Task 088. Standalone arithmetic; audit the pinned program separately at the end."""
import ast
import contextlib
import hashlib
import io
import sys
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, isqrt, lcm, prod
from pathlib import Path

if not __debug__ or not sys.dont_write_bytecode:
    raise SystemExit("Use python3 -B without optimization")

D = Path(__file__).resolve().parents[1] / "r14-O"
REPORT, CODE = D / "report.md", D / "verify_r14_o.py"
HASH = ["56b30d1fe33528170140c1f3144c4941a4fe948031a7c7f77f6c684832f34c5d",
        "73259628ccf9031be340df0fda3ed9811757ae9ebe8b41a1bb352f58718675c0"]
a = (8, 11, 16, 13, 16, 11, 8, 13) * 6
M, A, B = 2197, 123904, 63081551245
alphabet = {0: (4, 11), 4: (6, 9)}


def val(z, p):
    assert z
    n = 0
    while z % p == 0:
        z //= p
        n += 1
    return n


def mod(x, m):
    return x.numerator * pow(x.denominator, -1, m) % m


def orbit(x, i, n):
    yield x
    for j in range(i, i+n):
        x = Q(x*(x+a[j+1]), a[j])
        yield x


def local(x, i, n, m):
    # Reserve the remaining divisor parts supported on m.
    precision = m
    parts = []
    for h in a[i:i+n]:
        u = h
        while gcd(u, m) != 1:
            u //= gcd(u, m)
        parts.append((h//u, u))
        precision *= h//u
    for r, (loss, unit) in zip(a[i+1:], parts):
        t = x*(x+r) % precision
        assert t % loss == 0
        precision //= loss
        x = t//loss * pow(unit, -1, precision) % precision
    return x


def words(i, n):
    # Start at the symbol closest to the END. Solve the inverse problem
    # by the affine slope of the block on each simple input disk.
    if n == 0:
        return {(): 0}
    out = {}
    m = 13**(n-1)
    for b in alphabet[i]:
        y = local(b, i, 4, m)
        slope = (local(b+13, i, 4, 13)-local(b, i, 4, 13)) % 13
        for w, target in words(4-i, n-1).items():
            x = b
            for j in range(n-1):
                err = target-local(x, i, 4, m)
                assert not err % (13**j)
                x += 13**(j+1)*(err//13**j * pow(slope, -1, 13) % 13)
            assert local(x, i, 4, m) == target
            out[(b,)+w] = x
    assert len(set(out.values())) == 2**n
    return out


def chart():
    for p, i, n, good in [(13, 0, 4, [4, 11]), (13, 4, 4, [6, 9]),
                          (11, 0, 2, [2, 9]), (11, 2, 4, [4, 5]),
                          (11, 6, 4, [1, 3, 6, 8])]:
        classes = {k: [] for k in ("lost", "simple", "singular", "caught")}
        for d in range(p):
            pre = [mod(x, p) for x in orbit(d, i, n-1)]
            if not pre[-1]:
                kind = "caught"
            elif (pre[-1]+a[i+n]) % p:
                kind = "lost"
            elif all((2*x+a[i+j+1]) % p for j, x in enumerate(pre)):
                kind = "simple"
            else:
                kind = "singular"
            classes[kind].append(d)
            lifts = [list(orbit(x, i, n))[-1] for x in range(d, p*p, p)]
            if kind == "lost":
                assert all(not x.denominator % p for x in lifts)
                continue
            exits = {mod(x, p) for x in lifts}
            if kind == "simple":
                assert len(exits) == p and all(pre)
                if (p, i) == (11, 2):
                    assert pre[2] == 9
                if p == 13:
                    assert pre[1:] == ([1, 11, 10] if i == 0 else [8, 1, 5])
            if kind == "singular":
                assert exits == {7}
            if kind == "caught" and p == 13:
                assert exits == {0}
        assert classes["simple"] == good
        assert classes["singular"] == ([10] if (p, i) == (11, 6) else [])
        if p == 13:
            assert classes["caught"] == [0, 2, 5, 10] and len(classes["lost"]) == 7
    assert [x for x in range(1, 16, 2) if (x+11) % 16 == 8] == [13]
    for j in (1, 3, 5, 7):
        r = a[j+1]
        disks = [x for x in range(1, r, 2) if mod(list(orbit(x, j, 1))[-1], 2*r)
                 == (r-a[j+2]) % (2*r)]
        assert disks == ([7, 9] if r == 16 else [1, 7])
        for x in disks:
            assert {local(x+r*h, j, 2, 32) for h in range(16)} == set(range(1, 32, 2))
    print("Charts: 13 forks 2/4/7 twice, 11 singular exits {7}, dyadic disks OK")


def capture():
    # Normalize at ANY phase, iterate the integral coordinate modulo a high power.
    q = 13**21
    coeff = [mod(Q(13*a[i], a[i+1]), q) for i in range(8)]

    def laps(y, i, n):
        for j in range(8*n):
            y = (y + coeff[(i+j) % 8]*y*y) % q
        return y

    delays = []
    for i in range(8):
        for y in range(1, 13):
            z, lag = y, 0
            while z % 13 and lag < 8:
                z, lag = laps(z, i, 1), lag+1
            assert not z % 13
            if i == 0:
                delays.append(lag)
        for h, s in product((1, 2, 5), (1, 2, 13, 26, 169, 2197)):
            y = 7*13**h
            t = laps(y, i, s)
            assert val(t, 13) == h and val(t-y, 13) == 2*h+val(s, 13)
            if i == 4:
                assert factor(208*y, 208*t) == 1
    assert delays == [5, 4, 5, 1, 4, 2, 2, 3, 3, 2, 2, 4]
    assert factor(208, 208*laps(1, 4, 1)) != 1  # premature w=1 test
    assert local(13, 3, 1, 13) == 3  # isolated head entry can lose its only digit
    for i in (0, 4):
        for depth in (0, 1, 2, 5, 12, 40):
            x = 5
            for j in reversed(range(depth)):
                phase = (i+4*j) % 8
                b = alphabet[phase][j % 2]
                m = 13**(depth-j)
                z = b
                for l in range(depth-j):
                    matches = [u for u in range(z, 13**(l+2), 13**(l+1))
                               if local(u, phase, 4, 13**(l+1)) == x % 13**(l+1)]
                    z, = matches
                assert local(z, phase, 4, m) == x
                x = z
            for j in range(depth):
                phase = (i+4*j) % 8
                assert x % 13 in alphabet[phase]
                x = local(x, phase, 4, 13**(depth-j))
            assert x == 5 and local(x, (i+4*depth) % 8, 4, 13) == 0
    print("P: 8 phases; delayed forks through 40; w=1 transient; shifts through 2197 OK")


def factor(x, y):
    return mod(Q(11*(x+y+11), (x+11)**2), M)


def graph_check():
    data = words(4, 3)
    assert {v: w for w, v in data.items()} == {
        126: (9,4,9), 838: (6,11,6), 971: (9,4,6), 1215: (6,4,6),
        1348: (9,11,6), 2060: (6,4,9), 2190: (6,11,9), 2193: (9,11,9)}
    # Exhaust all starts, including the rejected and captured ones.
    for i in (0, 4):
        counts = Counter()
        for x in range(M):
            for j in range(3):
                start = (i+4*j) % 8
                u = list(orbit(x, start, 4))[-1]
                if not u.denominator % 13:
                    counts[j, "reject"] += 1
                    break
                if not x % 13 or not mod(list(orbit(x, start, 3))[-1], 13):
                    counts[j, "P"] += 1
                    break
                x = mod(u, 13**(2-j))
            else:
                counts["continue"] += 1
        assert counts["continue"] == 8
        for j in range(3):
            assert counts[j, "reject"] == 7*2**j*13**(2-j)
            assert counts[j, "P"] == 4*2**j*13**(2-j)
    # Realized transitions, not edges guessed by symbol agreement.
    edges = {}
    for w, z in words(4, 5).items():
        x, y = z % M, local(z, 4, 8, M)
        assert (x, y) == (data[w[:3]], data[w[2:]])
        t = factor(x, y)
        assert t % 13 == (2 if x % 13 == y % 13 else 0)
        edges[x, y] = t
    assert len(edges) == 32
    assert Counter(val(t, 13) if t else 3 for t in edges.values()) == {0:16,1:8,2:4,3:4}
    # Transitive closure: keep edges on paths from cycles to cycles, including bridges.
    core = {}
    V = set(data.values())
    for d in range(M):
        if d % 13 == 0:
            continue
        E = {(x,y) for (x,y), t in edges.items() if not t or
             (t//13**val(t, 13)-d) % (M//13**val(t, 13)) == 0}
        reach = set(E)
        for z in V:
            reach |= {(x,y) for x in V if (x,z) in reach for y in V if (z,y) in reach}
        loops = {z for z in V if (z,z) in reach}
        if loops:
            core[d] = sorted((x,y) for x,y in E if any((z,x) in reach for z in loops)
                             and any((y,z) in reach for z in loops))
    assert core == {678:[(1215,1215)], 1276:[(838,838)], 2030:[(126,126)],
                    2056:[(126,1348),(1348,2060),(2060,126)], 2108:[(2193,2193)]}
    # One digit would permit unrestricted alternative middle symbols with outer digit 6.
    assert sum(x%13 == y%13 == 6 and t%13 == 2 for (x,y),t in edges.items()) == 8
    print("U: 8 states / 32 realized edges / 2028 units; cycle-to-cycle cores", sorted(core))
    print("Edge orders (3 means >=3):", [sum((val(t,13) if t else 3)==j
                                             for t in edges.values()) for j in range(4)])


def combine(*conditions):
    x, scale = 0, 1
    for b, q in conditions:
        x += scale*((b-x)*pow(scale, -1, q) % q)
        scale *= q
    return x


def positions():
    assert A == 2**10*121 and prod(a[:8]) == 16*169*A
    assert [B//(176*A**k) % A for k in range(3)] == [87536, 2892, 0]
    assert B % 16 == 13 and B % 11 in (2,9)
    for j in range(18):
        x = local(B, 0, j, 22*a[j])
        assert gcd(x, 22) == 1 and (x+a[j+1]) % a[j] == 0
        assert gcd((x+a[j+1])//a[j], 22) == 1
    Z = {w: x for j in range(5) for w,x in words(0,j).items()}
    C, digit, t, u = {}, {}, {}, {}
    for k in range(4):
        L = 176*A**k
        for w,z in Z.items():
            j = len(w)
            q = 13**j
            m = L*q
            mods = [16*1024**k, 11*121**k] + ([q] if j else [])
            ids = [combine(*[(int(h==p), h) for h in mods]) for p in mods]
            assert (sum(ids)-1)%m == 0 and all((x*x-x)%m == 0 for x in ids)
            assert all(x*y % m == 0 for x,y in combinations(ids,2))
            c = C[k,w] = combine((z,q),(B,L))
            assert (B*sum(ids[:2])+(ids[2]*z if j else 0)) % m == c
            d = digit[k,w] = c//L
            assert d == (z-B%L)*pow(L,-1,q)%q
            assert c-B == L*(d-B//L)
            assert c-m*((2*c+m)//(2*m)) == (c+m//2)%m-m//2
            if j:
                prev = C[k,w[:-1]]
                carry = (prev-Z[w[:-1]])//(q//13)
                t[k,w] = (z//(q//13)-carry)*pow(L,-1,13)%13
                assert c == prev + m//13*t[k,w]
            if k:
                u[k,w] = c//(m//A)
                assert c == C[k-1,w]+m//A*u[k,w]
                assert A*d + B//(L//A)%A == digit[k-1,w]+q*u[k,w]
                if j:
                    assert u[k,w[:-1]]+A*t[k,w] == t[k-1,w]+13*u[k,w]
    pair = 176*A**2
    assert [C[2,(11,9,11,s)] for s in (6,9)] == [17808862127330701, B]
    assert Z[4,6,4,6] == 5802 and B%13**4 == 12985
    assert A % 169 == 27
    for w,z in words(0,4).items():
        e = min(val(B-z,13),4)
        d = digit[2,w]
        if e == 4:
            assert not d
            continue
        period = 13**(3-e)
        track = [(z-B)*pow(pair,-1,13**4)*pow(A,-n,13**4) % 13**4
                 for n in range(period+1)]
        assert track[-1] == d and len(set(track)) == period
        assert set(track) == set(range(d%13**(e+1),13**4,13**(e+1)))
    for k,j in [(1,2),(2,4)]:
        m = 176*A**k*13**j
        small = m//(169*A)
        for w in words(0,j):
            c = C[k,w]
            ref = list(orbit(c,0,8))
            assert all(x.denominator==1 for x in ref)
            out = combine((int(ref[-1]),176*A**(k-1)),(Z[w[2:]],13**(j-2)))
            K, r = divmod(int(ref[-1]),small)
            assert r == out
            if c == B:
                assert (K.bit_length(),K%1000003) == (8305,155096)
                assert 255*32 < int(ref[-1]).bit_length() < 256*B.bit_length()
            for h in (-19,-1,1,13,19):
                alt = list(orbit(c+m*h,0,8))
                assert all(x.denominator==1 for x in alt)
                sec = prod(alt[l]+ref[l]+a[l+1] for l in range(8))/16
                assert sec.denominator == 1 and gcd(int(sec),286)==1
                assert alt[-1] == out+small*(K+h*sec)
    print("O1: 124 CRT centers; both carry orders; 100 signed lap tests; rotation 2197 OK")


def exterior():
    assert sum(Q(a[i],a[i+1]) for i in range(8)) == Q(2439,286)
    # For s=1 a covering set of bad primes is given by the support of this integer.
    bad = 286*2439
    for j in range(8):
        z = Q(-a[j+1],2)
        delta = list(orbit(z,j,8))[-1]-z
        assert delta and delta.numerator % 127
        bad *= abs(delta.numerator)*delta.denominator
    assert bad % 127
    assert local(18,4,8,127) == 18
    assert words(0,6)[4,6,11,6,4,9] == 2234067
    for z,seed,xx,yy,c in [(0,173501631439000885794189,0,0,1),
                           (2234067,113184371841396790007181,838,2060,743)]:
        assert combine((55,127**2),(z,13**6),(B,2701987414016)) == seed
        b = list(orbit(seed,0,13))
        assert all(x.denominator==1 and gcd(x.numerator,22)==1 for x in b)
        assert all(bool(x%13)==bool(z) for x in b)
        x,y = b[4],b[12]
        assert (x%M,y%M,factor(x,y)) == (xx,yy,c)
        assert x%127==98 and (x+y+11)%127**2==1651 and (y-x)%127
        assert val(int(b[13]-b[5]),127)==1
        raw = 11*(y+x+11)/(x+11)**2
        assert raw == Q(11,16)*((b[13]-b[5])/b[5]**2)/((y-x)/x**2)
        assert val(raw.denominator,2)==8 and val(raw.numerator,11)==1
        # Extract the WHOLE exterior product twice: from the monic polynomial
        # value by leading coefficient and from (8); no factorization oracle.
        lc = prod(Q(1,a[4+j])**(2**(7-j)) for j in range(8))
        e = (list(orbit(-x-11,4,8))[-1]+x+11)/(x+11)**2/lc
        def outside(v):
            n = v.numerator
            rest = v.denominator
            while rest > 1:
                h = gcd(rest,286)
                assert h != 1
                rest //= h
            while (h := gcd(n,bad)) != 1:
                n //= h
            return n
        assert outside(e)==outside(raw) and val(outside(e),127)==1
    # Critical disks including a nonzero stabilized excluded valuation.
    critical = []
    for p in range(3,400,2):
        if 286%p==0 or any(p%j==0 for j in range(2,isqrt(p)+1)):
            continue
        x = -11*pow(2,-1,p)%p
        if local(x,4,8,p)==x:
            for j in range(1,6):
                y = local(x,4,8,p**7)
                assert (y-x)%p**j == 0
                x = y
            assert (2*x+11)%p==0 and (2*x+11)%p**6
            critical.append(p)
    assert critical
    print("O2: both 127^1 replays, full exterior extraction; critical primes <400", critical)


def greedy(h, b, nrows):
    rows = []
    for j in range(nrows):
        assert b>3*h and gcd(b,h)==1 and b%2
        n = 2*((b+h-1)//(2*h))+1
        r = h*n-b
        if not r:
            assert h==1
            break
        assert 0<r<2*h and (n-2)*h<b
        y = Q(h,b)-Q(1,n)
        fee = r//y.numerator
        assert fee == gcd(b*b,r) and n*n%fee==0 and b*n==fee*y.denominator
        rows.append((h,b,n,r,fee))
        h,b = y.numerator,y.denominator
    return rows


def identities(rows):
    for i,(h,b,n,r,g) in enumerate(rows[:-1]):
        h1,b1,n1,r1,_ = rows[i+1]
        assert h*(n*n//g)+r1==h1*(n+n1) and not (b*b+h*g*r1)%r
        dd = (2*b+r)**2
        u,v = -r*r,4*h*g
        for j in range(i+1,len(rows)):
            H,B,_,R,G = rows[j]
            assert (v*B-u)%dd==0
            if j+1<len(rows):
                assert (u*u+H*G*rows[j+1][3]*v*v)%gcd(dd,R)==0
            u,v = u*(u+R*v)%dd,H*G*v*v%dd


def fees():
    witnesses = {}
    tests = 0
    for h in range(2,46):
        for b in range(3*h+1,3*h+61):
            if not b%2 or gcd(h,b)!=1:
                continue
            R = greedy(h,b,6)
            identities(R)
            for l,(hl,bl,*_) in enumerate(R):
                for T in range(l+1,len(R)):
                    G = prod(r[4] for r in R[l:T])
                    k = bl**2//gcd(G,bl**2)
                    tests += 1
                    for j in range(l,T+1):
                        H,B,n,r,_ = R[j]
                        assert gcd(H,k)==1 and B*B%k==0
                        assert (B*hl-bl*H)%k == (n*H*hl-bl*H-r*hl)%k == 0
                        if (B*hl-bl*H)%(bl*bl):
                            witnesses.setdefault("fee",(h,b,l,j))
                        if G>1 and k>1 and (B*hl-bl*H)%(3*k):
                            witnesses.setdefault("extra",(h,b,l,j))
                    for u,v in combinations(R[l:T+1],2):
                        same = (u[2]-v[2])%k==0
                        assert same == ((u[0]*v[3]-v[0]*u[3])%k==0)
                        if k>2*u[0]*v[0]:
                            assert same == ((u[0],u[3])==(v[0],v[3]))
    assert len(witnesses)==2
    print("O3: fee windows",tests,"negative controls",witnesses)


def high_check(h,seed,groups):
    R = greedy(h[0],seed,8)
    assert len(R)==8 and [x[0] for x in R]==h[:8] and all(x[4]==1 for x in R)
    assert all(x>42 and (x-a[i])%143==0 for i,x in enumerate(h))
    assert all(gcd(x,y)==1 and y<2*x for x,y in zip(h,h[1:]))
    identities(R)
    slots = [z for _,b,n,r,g in R for z in (n,2*b+r)]
    used = set()
    for i,S in enumerate(groups):
        assert len(S)==5 and prod(S)>2**32*100000
        for p in S:
            assert p>=1009 and p not in used and all(p%j for j in range(2,isqrt(p)+1))
            assert [j for j,x in enumerate(slots) if not x%p]==[i]
            used.add(p)
            if i%2 or i>=14:
                continue
            l = i//2+1
            pp = p**val(R[l][1],p)
            m = p*pp*pp
            y = [mod(Q(b,H),m) for H,b,_,_,_ in R]
            for j,k in combinations(range(l,8),2):
                s = sum(Q(x[0],x[3]) for x in R[j:k])
                assert (y[k]-y[j]-y[l]**2*mod(s,m))%m==0
                assert ((y[k]-y[j])%m==0)==(s.numerator%p==0)
    assert len(used)==80
    # Compare the exact ratios for all four shifts, including same-row.
    for i,(H,b,n,r,g) in enumerate(R):
        c = Q(1)
        for j in range(i,8):
            if j>i:
                c = c*c/(R[j-1][0]*R[j-1][4])
            for theta,eta in product((Q(1),Q(1,2)),repeat=2):
                if j==i and theta==eta:
                    continue
                d = j-i
                z = (R[j][1]+eta*R[j][3])/(c*(b+theta*r)**(2**d))-1
                assert 0<abs(z)<Q(1,2**100)
                if not d:
                    lead = (eta-theta)*r/b
                elif theta==1:
                    lead = Q(-r,2*b)
                else:
                    num = -r*r+(4*eta if d==1 else 2)*H*g*R[i+1][3]
                    assert num%H
                    lead = Q(num,8*b*b)
                assert abs(z-2**d*lead)<2**d*abs(lead)/2
    # Repeated 2 actually occurs on the derivative side.
    assert [i for i,x in enumerate(slots) if x%2==0]==[3,7,11,15]
    assert all(slots[i]%4==2 for i in [3,7,11,15])


def new_prefix(h,seed):
    # Reuse only a finite active address, then impose the defect-zero rule.
    # Taking the full stripped defect rather than its radical also works.
    active = 2*3*11*13*17
    stride = active*prod(h[:4])
    defect = 1
    for i in range(3):
        c = Q(-h[i+1]**2,4*h[i])
        for t in range(i+1,4):
            for d in (1,2):
                z = (d*c+h[t+1]).numerator
                assert z
                defect *= abs(z)
            c = c*(c+h[t+1])/h[t]
    while (f := gcd(defect,active)) > 1:
        defect //= f
    assert defect>1
    b = combine((0,defect),(seed,stride))+defect*stride
    assert b != seed
    R = greedy(h[0],b,4)
    assert len(R)==4 and all(x[3]==h[i+1] and x[4]==1 for i,x in enumerate(R))
    slots = [t for _,B,n,r,_ in R for t in (n,2*B+r)]
    allslots = prod(slots)
    for x in slots:
        assert gcd(x,defect)==1
        assert gcd(x,active)==gcd(x,allslots//x)==gcd(x,2)


def switch():
    K = lcm(60,196*197)
    tab = {}
    assert all(197%k for k in range(2,15))
    for initial,u in [(93,0),(165,0),(195,17),(195,13),(195,0)]:
        # Evaluate actual (28) residues with nonzero offsets, also mod 197^2.
        q = 197**2
        h = []
        for i in range(9):
            if i%2:
                H = pow(a[i],1+K*(i+1),q)*pow(17,K*(i+2),q)
            else:
                H = a[i]*pow(2,K*(i+1)+(60*u if i==2 else 0),q)*pow(3,K*(i+2),q)
            h.append(H%q)
            assert h[-1] == a[i]*pow(2,60*u if i==2 else 0,q)%q
        b = initial
        marks = []
        for j in range(8):
            n = (b+h[j+1])*pow(h[j],-1,q)%q
            assert b*n%197
            if (2*b+h[j+1])%197==0:
                marks.append(j)
                if b==93:
                    assert (2*b+h[j+1])%q==197
            b = b*n%q
        tab[initial,u] = b%197,marks
    assert [tab[x] for x in [(93,0),(165,0),(195,17),(195,13)]] == [
        (165,[0]),(195,[]),(195,[]),(165,[])]
    assert tab[195,0]!=(195,[])
    for w in (0,1,2,197,10000):
        b = 93
        states = []
        for u in [0,0]+[17]*w+[13]:
            b = tab[b,u][0]
            states.append(b)
        assert states.index(165,1)==w+2
    for p in (3,11,13):
        assert K%(p-1)==0
    assert pow(2,8,17)==1 and K%2==0
    print("197: switch incl. depth one; waits 0,1,2,197,10000; wrong-offset control OK")


def audit():
    src = CODE.read_text(encoding="utf-8")
    paper = REPORT.read_text(encoding="utf-8")
    tree = ast.parse(src)
    assert [x.module for x in ast.walk(tree) if isinstance(x,ast.ImportFrom)]==["itertools","math"]
    assert not any(isinstance(x,ast.Import) for x in ast.walk(tree))
    assert "EffectiveSubspace" not in src+paper
    assert [j for j,s in enumerate(paper.splitlines(),1) if "ES " in s]==[18,510]
    hit, called, replays = set(),set(),[]
    def trace(f,event,arg):
        if f.f_code.co_filename != str(CODE):
            return None
        if event=="line":
            hit.add(f.f_lineno)
        if event=="call":
            called.add(f.f_code.co_name)
        if event=="return" and f.f_code.co_name=="high" and "bs" in f.f_locals:
            r = f.f_locals
            replays.append((r["a"],r["bs"][0],r["groups"]))
        return trace
    out,err = io.StringIO(),io.StringIO()
    with contextlib.redirect_stdout(out),contextlib.redirect_stderr(err):
        sys.settrace(trace)
        try:
            exec(compile(src,str(CODE),"exec"),{"__name__":"__main__"})
        finally:
            sys.settrace(None)
    assert not err.getvalue() and out.getvalue()==paper.split("~~~text\n")[-1].split("~~~")[0]
    defs = {x.name for x in ast.walk(tree) if isinstance(x,ast.FunctionDef)}
    missed = sorted({x.lineno for x in ast.walk(tree) if isinstance(x,ast.stmt)}-hit)
    assertions = {x.lineno for x in ast.walk(tree) if isinstance(x,ast.Assert)}
    assert defs <= called and not assertions-hit and not set(missed)-{8,9}
    print("Author trace: functions",len(defs),"assert lines",len(assertions),"only guard may be unhit")
    assert len(replays)==2
    assert replays[0][0][:4]==replays[0][0][8:]
    assert all(x<y for x,y in zip(replays[1][0],replays[1][0][1:]))
    for replay in replays:
        high_check(*replay)
        new_prefix(*replay[:2])
    print("Fresh defect-zero prefixes: 2 x 4 rows; whole-product overlaps divide 2")
    print("Author stdout exact; both seeds rechecked, 160 private primes; repeated 2 in D1,D3,D5,D7")


def main():
    assert [hashlib.sha256(p.read_bytes()).hexdigest() for p in (REPORT,CODE)]==HASH
    chart()
    capture()
    graph_check()
    exterior()
    positions()
    fees()
    switch()
    audit()
    print("PASS: finite checks only; no infinite ordinary orbit inferred.")


if __name__ == "__main__":
    main()
