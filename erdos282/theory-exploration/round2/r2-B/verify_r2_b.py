# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""[EXACT COMPUTATION] Finite checks, not an infinite escape test.
Raw polynomial returns, restricted local trees and genuine fresh replays
are different operations below. No files, network, floats or archived imports.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, gcd, prod

if not __debug__:
    raise RuntimeError("assertions must be enabled")


def say(*args):
    print("[EXACT COMPUTATION]", *args)


words = [
    (8,11,16,13,16,11,8,13),
    (19,20,29,20,19,34,25,34),
    (16,19,32,29,26,23,34,29),
    (23,24,25,36,23,30,37,30),
    (24,35,36,37,40,27,32,37),
    (26,43),
]
ps = [13,29,29,37,37,43]


def rows(w):
    return [(a,c,3 if a==43 else 1) for a,c in zip(w,w[1:]+w[:1])]

A = words[0]
P = 2**10 * 11**2 * 13**2
assert P == 20939776 == 512 * 40898
CFACT = [
    {2:550,11:68,13:17}, {2:165,5:84,17:5,19:136,29:32},
    {2:682,13:8,17:2,19:64,23:4,29:17}, {2:229,3:101,5:69,23:136,37:2},
    {2:482,3:204,5:72,7:64,37:17}, {2:2,3:1,13:2,43:1}
]
# [EXACT COMPUTATION] Local starting balls, from the authorized survivor log.
seeds = [
    [(2,13,13),(11,108,3),(13,271,3)],
    [(2,13,4),(5,68,5),(17,1378,3),(19,417,3),(29,185,2)],
    [(2,637,12),(13,71,2),(17,111,2),(19,20,2),(23,1,1),(29,141,3)],
    [(2,23,6),(3,10,6),(5,54,5),(23,2161,3),(37,77,2)],
    [(2,5,12),(3,202,7),(5,21,2),(7,12,2),(37,3828,3)],
    [(2,3,2),(3,0,1),(13,113,2),(43,123,2)]
]


def crt(mods, res):
    z = 0
    m = 1
    for q, r in zip(mods, res):
        z += m * ((r-z) * pow(m, -1, q) % q)
        m *= q
    return z


def poly(w):
    # [EXACT COMPUTATION] Raw rational return polynomial, ascending coefficients.
    u, C = [0, 1], 1
    for a, c, g in rows(w):
        v = u[:]
        v[0] += g*c*C
        h = [0]*(2*len(u)-1)
        for i, x in enumerate(u):
            for j, y in enumerate(v):
                h[i+j] += x*y
        u, C = h, a*g*C*C
    return u, C


def raw(w, x):
    x = F(x)
    for a, c, g in rows(w):
        x = x*(x+g*c)/(a*g)
    return x


def fresh(w, b, n):
    # [EXACT COMPUTATION] Independent greedy choices with deletion and exact gcd.
    used, scale, ds = set(), 1, []
    for a, c, g in rows(w)*n:
        assert b > 2*a and b % 2 and gcd(a,b) == 1
        d = (b+a-1)//a
        d += 1 - d % 2
        while d in used:
            d += 2
        assert not ds or d > ds[-1]
        r = a*d-b
        assert r == g*c and 0 < r < 2*a and gcd(r,b*d) == g
        b = b*d//g
        assert b % 2 and gcd(b,c) == 1
        ds.append(d)
        used.add(d)
        scale *= g
    return b, ds, scale


def small_log(x):
    # [PROVED — PAPER] atanh series and positive geometric tail, 1 <= x <= 2.
    assert 1 <= x <= 2
    u = (x-1)/(x+1) if isinstance(x, F) else F(x-1,x+1)
    k = 27
    lo = 2*sum(u**(2*i+1)/(2*i+1) for i in range(k))
    return lo, lo + 2*u**(2*k+1)/((2*k+1)*(1-u*u))


L2, U2 = small_log(2)


def logint(x):
    assert isinstance(x,int) and x > 0
    k = x.bit_length()-1
    shift = max(0,k-48)
    top = x >> shift
    den = 1 << (k-shift)
    lo = small_log(F(top,den))[0]
    hi = small_log(F(top+int(x != (top << shift)),den))[1]
    return k*L2+lo, k*U2+hi


def test_words():
    for i, (w, spec) in enumerate(zip(words, seeds)):
        h, C = poly(w)
        d = 2**len(w)
        assert len(h)-1 == d == (256 if i<5 else 4)
        assert h[0] == 0 and h[1] == C and h[-1] == 1
        assert C == prod(p**e for p,e in CFACT[i].items())
        assert C == prod((a*g)**(2**(len(w)-j-1))
                         for j,(a,c,g) in enumerate(rows(w)))
        assert all(0 < c*g < 2*a and gcd(a,c*g)==1 for a,c,g in rows(w))
        assert [g for a,c,g in rows(w)] == ([1]*8 if i<5 else [1,3])
        b = crt([p**e for p,x,e in spec], [x for p,x,e in spec])
        y, ds, scale = fresh(w,b,1)
        assert scale == (1 if i<5 else 3)
        for x in (b, -7, 2):
            u = 0
            for t in reversed(h):
                u = x*u+t
            assert F(u,C) == raw(w,x)
        assert raw(w,b) == y
        # [EXACT COMPUTATION] Enclose the real growth parameter, not future legality.
        M = max(a*g for a,c,g in rows(w))
        R = max(c*g for a,c,g in rows(w))
        assert y > b > M and C <= M**(d-1)
        l, u = logint(b)
        lc, uc = logint(C)
        ly, uy = logint(y)
        lo = l-uc/(d-1)
        hi = u-lc/(d-1)+F(R,b)
        lo1 = (ly-uc/(d-1))/d
        hi1 = (uy-lc/(d-1)+F(R,1 << (y.bit_length()-1)))/d
        assert 0 < lo <= hi and max(lo,lo1) <= min(hi,hi1)
        assert y >= b**d//C and y*C <= (b+R)**d
        # [EXACT COMPUTATION] Rational bracket for 1/log d and sample lambda.
        assert F(18033,100000) < 1/(8*U2) <= 1/(8*L2) < F(18034,100000)
        assert logint(d) == (len(w)*L2,len(w)*U2)
        say("word",i,"degree",d,"scale",scale,"seed",b,
            "lambda x 10^6 enclosed",lo1*10**6//1,hi1*10**6//1+1)
    assert F(11,336)*F(221,1243)*F(4,11) == F(221,104412)
    x, ds = 3533, []
    for a,c,g in rows(A)[:3]:
        assert (x+c)%a == 0
        ds.append((x+c)//a)
        x *= ds[-1]
    assert ds == [443,142285,13918309808] and x%(13*2288)==0
    say("raw 3533 enters the lattice; third label even",ds[-1])


def v(n,p):
    assert n
    t = 0
    while n%p == 0:
        n //= p
        t += 1
    return t


def local(w,p,x,k,strict=False,ret=False):
    # [EXACT COMPUTATION] Finite local domains. 'strict' also tests all endpoints.
    R = (rows(w)*((k+len(w)-1)//len(w)))[:k]
    mod = p**(4+sum(v(a*g,p) for a,c,g in R))
    x %= mod
    for a,c,g in R:
        if x%p==0 and (strict or p==2 or a%p==0):
            return False
        pa = p**v(a,p)
        q = p**v(a*g,p)
        if (x+g*c)%pa or (p==2 and (x+g*c)%(2*pa)!=pa):
            return False
        z = x*(x+g*c)
        if z%q:
            return False
        mod //= q
        x = z//q * pow(a*g//q,-1,mod) % mod
        if x%p==0 and (strict or p==2 or c%p==0):
            return False
    return x if ret else True


def extend(w,p,S,m,j,k):
    return {x+m*t for x in S for t in range(p**j) if local(w,p,x+m*t,k)}


def minimal(S,m,p):
    assert S and m%p==0
    assert any((x+m//p)%m not in S for x in S)


def tree_A(p,n,extra=False):
    # [EXACT COMPUTATION] Consume the block precisions, replay all rows from input.
    S,m = {0},1
    if p==2:
        blocks = [(4,1)] + [(j,3+2*i) for i,j in
                            enumerate(([3,3,2,2]*n)[:4*n-1+int(extra)])]
    else:
        assert not extra
        blocks = [(1,i+1) for i in range(8*n) if A[i%8]==p]
    for j,k in blocks:
        S = extend(A,p,S,m,j,k)
        m *= p**j
    assert all(local(A,p,x,8*n+int(extra)) for x in S)
    minimal(S,m,p)
    return S,m


def test_A():
    cache = []
    for n in (1,2,3):
        D = [tree_A(p,n) for p in (2,11,13)]
        sets = [s for s,m in D]
        mods = [m for s,m in D]
        assert mods == [2**(10*n+2),11**(2*n),13**(2*n)]
        assert list(map(len,sets)) == [16**n//2,8**n//2,4**n]
        Q,H = prod(mods),prod(map(len,sets))
        assert Q == 4*P**n and H == 512**n//4
        assert F(H,Q) == F(1,16*40898**n)
        S2,m2 = tree_A(2,n,True)
        assert m2 == 16*1024**n and len(S2)==16**n
        assert Counter(x%mods[0] for x in S2)==Counter({x:2 for x in sets[0]})
        for p,(s,m) in zip((2,11,13),D):
            if n==1:
                assert s == {x for x in range(m) if local(A,p,x,8)}
            if n>=2:
                old,mo = prev[p]
                assert Counter(x%mo for x in s)==Counter({x:len(s)//len(old) for x in old})
            if p!=2:
                stricter = {x+m*t for x in s for t in range(p)
                            if local(A,p,x+m*t,8*n,strict=True)}
                assert Counter(x%m for x in stricter)==Counter({x:7 if p==11 else 12 for x in s})
                minimal(stricter,m*p,p)
        prev = dict(zip((2,11,13),D))
        say("A depth",n,"Q",Q,"local sizes",list(map(len,sets)),"CRT",H,
            "strict CRT",84*H,"dyadic one more",m2,len(S2))
        if n<=2:
            T = {crt(mods,t) for t in product(*sets)}
            assert len(T)==H and min(T)==[121229,24292165005][n-1]
            assert all(all(z%m in s for s,m in D) for z in T)
            cache.append((T,Q))
            if n==2:
                T1,Q1 = cache[0]
                assert Counter(z%Q1 for z in T)==Counter({x:512 for x in T1})
                for z in sorted(T)[:12]:
                    y = fresh(A,z,1)[0]
                    assert y%Q1 in T1 and raw(A,z)==y
                assert not local(A,11,min(T),16,strict=True)
    T,Q = cache[0]
    x = min(T)
    y = fresh(A,x,1)[0]
    assert (y+11)%16 != 8
    assert all(local(A,p,x,8) for p in (2,11,13))
    assert any(not local(A,11,z,8,strict=True) for z in T)
    say("A minima",*[min(t) for t,q in cache],"first terminal residue mod 16",y%16)
    return T,Q


def test_five():
    w = words[5]
    for n in (1,2,3):
        all_sets = []
        for p in (2,3,13,43):
            S,m = {0},1
            if p<=3:
                m = 4 if p==2 else 3
                S = {x for x in range(m) if local(w,p,x,2*n)}
                assert S == ({3} if p==2 else {0,2})
                assert all(local(w,p,x,2*n)==(x%m in S) for x in range(m**3))
            else:
                for j in range(n):
                    S = extend(w,p,S,m,1,2*j+(1 if p==13 else 2))
                    m *= p
                assert len(S)==2**(n-int(p==13))
                if p==13:
                    old = S
                    S = extend(w,p,S,m,1,2*n)
                    assert Counter(x%m for x in S)==Counter({x:12 for x in old})
                    m *= p
            minimal(S,m,p)
            all_sets.append((S,m))
        assert prod(m for S,m in all_sets)==156*559**n
        assert prod(len(S) for S,m in all_sets)==12*4**n
        for res in product(*(S for S,m in all_sets)):
            M = 156*559**n
            b = crt([m for S,m in all_sets],res)
            assert fresh(w,b+M,n)[2]==3**n
        say("index 5",n,"Q",156*559**n,"CRT",12*4**n)


def block(w,p,s):
    # [EXACT COMPUTATION] p times the block ending in the next p-division.
    r = rows(w)
    out = []
    for x in range(1,p):
        z,D = x,1
        for t in range(s,s+len(w)):
            a,c,g = r[t%len(w)]
            D = D*(2*z+c*g)%p
            if a==p:
                if z and (z+c*g)%p==0:
                    out.append((x,D*pow(g,-1,p)%p))
                break
            z = z*(z+c*g)*pow(a*g,-1,p)%p
            D = D*pow(a*g,-1,p)%p
    return out


def test_blocks():
    tables = [
        {0:[4,11],4:[6,9]}, {0:[11,12,26,27],3:[14,25]},
        {0:[14,25],4:[9,26]}, {0:[3,10,16,23,27,34],7:[1,3,11,13,19,21,25,26,30,32]},
        {0:[17,22],4:[4,6,13,34]}, {0:[6,37]}
    ]
    for i,(w,p,T) in enumerate(zip(words,ps,tables)):
        for s,expected in T.items():
            pairs = block(w,p,s)
            assert [x for x,d in pairs if d] == expected
            assert [x for x,d in pairs if not d] == ([5] if i==2 and s==0 else [])
    assert {local(words[2],29,5+29*t,4,ret=True)%29 for t in range(29)}=={14}
    assert 14 not in tables[2][4]
    for s,expected in [(0,[2,9]),(2,[4,5]),(6,[1,3,6,8])]:
        pairs = block(A,11,s)
        assert [x for x,d in pairs if d]==expected
        assert [x for x,d in pairs if not d]==([10] if s==6 else [])
    rot = A[6:]+A[:6]
    assert {local(rot,11,10+11*t,4,ret=True)%11 for t in range(11)}=={7}
    assert [x for x in range(11) if local(rot,11,x,2,True)]==[1,2,3,6,7,8,10]
    assert [x for x in range(16) if local(A,2,x,1)]==[13]
    for s,j in zip((1,3,5,7),(3,3,2,2)):
        rot = A[s:]+A[:s]
        R = [x for x in range(2**(j+1)) if local(rot,2,x,2)]
        assert R == ([7,9] if j==3 else [1,7])
        for x in R:
            assert {local(rot,2,x+2**(j+1)*t,2,ret=True)%16 for t in range(8)}==set(range(1,16,2))
    say("regular block tables 0-5; excluded critical outputs 7 and 14")


def test_schedules():
    # [EXACT COMPUTATION] Nonstationary examples f=x(x-r)/3^(e+d), d=v_3(r).
    types = [(1,1),(3,2),(2,1),(3,2),(1,1)]
    M = 3**12

    def lift(word,y):
        slope = 1
        for r,e,bit in reversed(word):
            d = v(r,3)
            h = 3**e
            z = bit*r
            u = (2*z-r)//3**d
            t = 0
            for _ in range(13):
                t = (y-3**(e-d)*t*t)*pow(u,-1,M)%M
            x = z+h*t
            assert (x*(x-r)-3**(e+d)*y)%(M*3**(e+d))==0
            slope = slope*pow((2*x-r)//3**d,-1,M)%M
            y = x
        return y,slope

    def allwords(tt):
        return [list(zip([r for r,e in tt],[e for r,e in tt],bits))
                for bits in product(range(2),repeat=len(tt))]

    W = allwords(types)
    q = 3**sum(e for r,e in types)
    S = [lift(w,0)[0]%q for w in W]
    assert len(set(S))==32
    assert prod(3**(e-v(r,3)+(v(types[i+1][0],3) if i+1<len(types) else 0))
                for i,(r,e) in enumerate(types))==q
    for t in (0,1,2):
        for h in allwords(types[:t]):
            B = allwords(types[t:t+2])
            sig = set()
            for w in B:
                u = pow(lift(h+w,0)[1],-1,M)
                sig.add(tuple(lift(h+w,x)[1]*u%M for x in range(9)))
            assert len(sig)>=2  # [EXACT COMPUTATION] four words, torsion bound two.
    for w in W:
        J = w[-3:]
        scale = 3**sum(e for r,e,b in J)
        for x in (0,1,2,4,7):
            a = lift(w,x)[1]*pow(lift(w,0)[1],-1,M)
            b = lift(J,x)[1]*pow(lift(J,0)[1],-1,M)
            assert (a-b)%scale==0
    # [EXACT COMPUTATION] Weighted graph phases at inverse lags 0..5.
    for w in W[:4]:
        lags = [w[len(w)-j:] for j in range(len(w)+1)]
        for coeff in ([1,-1,0,0,0,0],[3,0,0,0,0,1],[1,2,1,2,1,2]):
            phi = []
            for x in range(27):
                val = 0
                for a,J in zip(coeff,lags):
                    scale = 3**sum(e for r,e,b in J)
                    val += a*((lift(J,x)[0]-lift(J,0)[0])//scale)
                phi.append(val%M)
            assert phi[0]==0 and any(phi)
    # [EXACT COMPUTATION] Fixed graph y=f(x)=x(x-1)/3; normalization
    # [EXACT COMPUTATION] of x^2+y gives 4*x^2-x at one extra digit.
    for x in S:
        y = x*(x-1)//3
        assert 3*y==x*(x-1)
        assert (3*(x*x+y)-(4*x*x-x))%3**6==0
    assert gcd(4,-1)==1
    # [EXACT COMPUTATION] Polynomial stripping: leading norms grow after normalization.
    degree, norm = 1, F(1,9)
    for r,e in types[::-1]:
        norm *= F(3**((e+v(r,3))*degree),3**e)
        degree *= 2
    assert degree==32 and norm>1
    # [EXACT COMPUTATION] Resonant graph characters at three time separations.
    def pairs(V,n):
        return sum(t*t for t in Counter(x%n for x in V).values())

    Y = [lift(w,0)[0]%81 for w in allwords([(1,1)]*4)]
    for m,expected in [(1,F(1,32)),(3,F(37,4096)),(5,F(141,65536))]:
        q = 3**sum(e for r,e in types[:m])
        Z = [(lift(w,y)[0]%(q*81),y) for w in allwords(types[:m]) for y in Y]
        assert len({x for x,y in Z})==len(Z)
        for x,y in Z:
            mod = q*81
            for r,e in types[:m]:
                d = v(r,3)
                mod //= 3**e
                assert x*(x-r)%3**(e+d)==0
                x = x*(x-r)//3**(e+d)%mod
            assert mod==81 and x==y
        for sign in (-1,1):
            V = [x+sign*q*y for x,y in Z]
            # [PROVED — PAPER] Primitive mean square by subtracting conductors.
            assert F(3*pairs(V,q*81)-pairs(V,q*27),2*len(V)**2)==expected
        say("resonant graph primitive mean square",m,expected)
    say("mixed guards, delayed digits, normalized graph phases and stripping passed")


def energy(S,m):
    counts = Counter((x+y)%m for x in S for y in S)
    return sum(t*t for t in counts.values())


def test_hybrid():
    p,r = 13,33
    B = F(p*p*sum(comb(2*r,r+i)*comb(2*r,r+j)
                  for i in range(-r,r+1) for j in range(-r,r+1)
                  if (p*i+2*j)%(p*p)==0),16**r)
    assert B == F(562385637059379684769356452933629117185,2**128)
    lp,up = logint(13)
    a,Ahi = L2/up,U2/lp
    l1,u1 = logint(4*B.denominator)
    l2,u2 = logint(B.numerator)
    d,D = (l1-u2)/(12*r*up),(u1-l2)/(12*r*lp)
    beta = F(2,5)
    old_lo = (a-D)/(1-D)
    new_hi = Ahi-d*(1-beta)/(1-beta/2)
    assert 0 < d < D < a < Ahi < F(1,2)
    assert new_hi < F(269586,10**6) < F(269602,10**6) < old_lo
    assert d/(1-beta/2)>0 and D/(1-beta/2)<1
    for n in (1,2):
        S,m = tree_A(13,n)
        A2,q = tree_A(2,1)
        R = min(2**(3+n*2),q)
        T = {x%R for x in A2}
        I = [x for x in S if 16<x<=m*3//4]
        freq = Counter(x%R for x in I)
        # [EXACT COMPUTATION] Parseval across secondary frequencies and CS.
        variance = R*sum(x*x for x in freq.values())-len(I)**2
        diff = R*sum(freq[t] for t in T)-len(T)*len(I)
        assert diff**2 <= len(T)*(R-len(T))*variance
        for j in range(2*n+1):
            q0 = 13**j
            u = F(R*q0,m)
            sq = sum(min(F(1),u/min(k,R-k))**2 for k in range(1,R))
            assert sq<=6*u
        say("hybrid",m,R,"center hits",sum(freq[t] for t in T),"dispersion numerator",variance)
    say("hybrid upper < 269586/1000000 < 269602/1000000 < single transfer")


def test_signed_band():
    # [EXACT COMPUTATION] Small actual signed Fourier sums, using rational bounds.
    S,m = tree_A(13,1)
    I = (17,18)
    H,X = len(S),len(I)
    B = m//(4*X)
    assert (m,H,B)==(169,4,21)
    # [PROVED — PAPER] Machin identity by tangent doubling, alternating arctan.
    t = F(1,5)
    for _ in range(2):
        assert 0<t<1
        t = 2*t/(1-t*t)
    assert t==F(120,119)
    assert (t-F(1,239))/(1+t*F(1,239))==1

    def atanlo(q):
        return sum(F((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(8))

    pi0 = 16*atanlo(5)-4*atanlo(239)
    assert F(314159,10**5) < pi0-F(4,17*239**17)
    assert pi0+F(16,17*5**17) < F(314160,10**5)
    # [PROVED — PAPER] Cosine is 1-Lipschitz; Taylor remainder <= 4^20/20!.
    err = F(1,10**5)+F(4**20,prod(range(1,21)))
    table = []
    for j in range(m):
        x = F(2*min(j,m-j)*314159,m*10**5)
        term = val = F(1)
        for k in range(1,10):
            term *= -x*x/((2*k)*(2*k-1))
            val += term
        table.append(val)

    def value(h,a,b):
        return sum(table[h*(x-y)%m] for x in a for y in b)

    signed = sum(value(h,S,I) for h in range(m))/m
    assert abs(signed-len(set(I)&S))<=err*H*X<F(1,1000)
    sq = [value(h,S,S)/H**2 for h in range(B)]
    fejer = 1+2*sum((1-F(h,B))*(sq[h]-err) for h in range(1,B))
    assert fejer>=F(B,H)
    primitive = 2*sum(sq[h]-err for h in range(1,B) if h%13)
    assert primitive>=F(B,2*H)
    assert all(value(h,I,I)-X**2*err>=F(X**2,4) for h in range(1,B))
    say("13-tree small-band Fejer, primitive energy and signed inversion passed")


def test_barrier(T,Q):
    assert energy([1,3,6,8],11)==36
    for m in (4,8,11,13):
        assert energy([0,1],m)==6
    for n in (1,2):
        joint4 = F(1)
        for p in (2,11,13):
            S,m = tree_A(p,n)
            assert len({x%(m//p) for x in S})*({2:1,11:2,13:2}[p])==len(S)
            joint4 *= F(energy(S,m),len(S)**4)
        H = 512**n//4
        assert joint4 <= F(3,4)**(9*n-2)/H
        if n==1:
            assert joint4==F(energy(T,Q),len(T)**4)
        say("joint fourth probability",n,joint4,"cap",F(3,4)**(9*n-2)/H)
    assert F(121,8)**31>F(4,3)**(9*32)
    assert F(4,3)**9>10
    # [EXACT COMPUTATION] Fejer high-conductor budget and Holder lower bound.
    for n in (64,128):
        H,Q = 512**n//4, 4*P**n
        X,u = 10**n,n//32
        B = Q//(4*X)
        loss = sum(t**(n-u) for t in (F(1,64),F(8,121),F(4,169)))
        assert Q*loss <= F(B,2) and B*8*X >= Q
        divisor_count = (10*n+3)*(2*n+1)**2
        cutoff = F(B,2*H*divisor_count)
        assert cutoff>=1 and divisor_count*(cutoff//1)<=F(B,2*H)
        second = F(B,2*H)
        fourth = F(Q,H)*F(3,4)**(9*n-2)
        lower_sq = F(H*X,2*Q)**2*second**3/fourth
        assert lower_sq>=F(4,3)**(9*n-2)/(16384*X)
    # [EXACT COMPUTATION] Linked windows and threshold growth with exact powers.
    for d in (4,256):
        for t in range(1,8):
            N = d**t
            assert sum(1 for j in range(t+3) if 2*d**j <= 3*N)==t+1
            assert sum(1 for j in range(t+3) if 2*d**(j+1) <= 3*N)==t
    say("short-band and overlap budgets passed at exact test scales")


if __name__ == "__main__":
    test_words()
    T,Q = test_A()
    test_five()
    test_blocks()
    test_schedules()
    test_hybrid()
    test_signed_band()
    test_barrier(T,Q)
    say("PASS; no assertion of all-time greedy survival or exclusion")
