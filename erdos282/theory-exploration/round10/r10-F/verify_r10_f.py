# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""[EXACT COMPUTATION] Finite certificates and examples only. Run with python3 -B."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial, gcd, lcm
from struct import Struct

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

TAG = "[EXACT COMPUTATION]"
SIGNS = (-1, 1)
PAIRS = tuple(product(SIGNS, repeat=2))
UNITS = (1, 2, 4, 5, 7, 8)
RATES = {2: 2861, 3: 2044, 4: 1603, 5: 1359}
# [EXACT COMPUTATION] Rows indexed by 2r, then by cubic half-difference c.
# [EXACT COMPUTATION] Each tuple: (--,-+,+-,++), oldest of the two signs first.
WEIGHTS = {
    2: [(200,200,200,200), (199,199,200,198), (200,199,197,196),
        (197,199,198,200), (194,196,197,200)],
    3: [(200,200,200,200), (197,197,200,197), (200,196,194,191),
        (195,198,197,200), (191,194,195,200)],
    4: [(200,200,200,200), (196,197,200,197), (200,195,194,190),
        (195,198,196,200), (191,194,194,200)],
    5: [(200,200,200,200), (197,198,200,198), (200,196,195,191),
        (196,199,197,200), (193,196,195,200)]
}


def atoms(d, c, t, s, b):
    """[PROVED — PAPER] Five-place reduced phase from the report."""
    a, g = s*(c+t), s*c+2
    u = 9*d
    for x, z, w, y, v in product(SIGNS, repeat=5):
        value = (w+x*z+u*(y+x*z*w+x*w+a*x*z)
                 + u*u*(v+(z*w+x*z+x)*y+g*z*w+(a+2*g-4)*x*w+b*x*z))
        yield (x+1)//2, (z+1)//2, value % 729, (s*y, s*v)


# [PROVED — PAPER] Even total weight fits; no coefficient carries.
W = 64
L = W*729
MASK = (1 << L)-1
STEP = W*81
CUT = (1 << STEP)-1
UN = Struct('<729Q').unpack
US = Struct('<81Q').unpack


def power(A, f, r):
    """[EXACT COMPUTATION] Ordered sums, keeping both margins and cyclic phase."""
    p = {(0, 0): 1}
    for _ in range(r):
        q = {}
        for x, y, k, w in A:
            a = f[w]
            for (i, j), v in p.items():
                key = i+x, j+y
                q[key] = q.get(key, 0) + ((a*v) << (k*W))
        p = {k: (v & MASK)+(v >> L) for k, v in q.items()}
    return p


def energy(p, r):
    """[EXACT COMPUTATION] Primitive projection: take the difference, not two maxima."""
    N = M = 0
    for h in p.values():
        z = UN(h.to_bytes(729*8, 'little'))
        N += sum(map(int.__mul__, z, z))
        f = h+(h >> STEP)+(h >> (2*STEP))
        f = (f+(f >> (3*STEP))+(f >> (6*STEP))) & CUT
        t = US(f.to_bytes(81*8, 'little'))
        M += sum(map(int.__mul__, t, t))
    return F(9**4*(9*N-M), 2**(10*r))


def shell(A, f, r):
    return energy(power(A, f, r), r) + (F(max(f.values())**10, 120) if r == 5 else 0)


def ceil(x):
    return -(-x.numerator // x.denominator)


def certificate():
    """[EXACT COMPUTATION] Uniform endpoint test, plus strict flat-weight failures."""
    assert (32*200)**5 < 2**64
    assert F(9**5*2400, 2**30)*F(252,1024)**2 < F(1,120)
    assert RATES[4]*RATES[5] < 1476**2
    assert RATES[2]**2 < 9*10**6 and RATES[2]*RATES[3] < 9*10**6
    for r, rate in RATES.items():
        k, lam = 2*r, F(rate, 1000)
        top, arg = F(0), None
        count = 0
        for c, values in enumerate(WEIGHTS[r]):
            assert len(values) == 4 and min(values) > 0 and max(values) <= 200
            f = dict(zip(PAIRS, values))
            for d, (t, s), b in product(UNITS, PAIRS, range(9)):
                A = list(atoms(d, c, t, s, b))
                cost = shell(A, f, r)
                avg = F(f[s,-1]+f[s,1], 2)
                ratio = (avg**k/lam + cost/lam**5) / f[t,s]**k
                if ratio > top:
                    top, arg = ratio, (c, d, t, s, b)
                count += 1
        assert count == 1080 and top < 1
        print(TAG, 'k', k, 'tests', count, 'ceil(1e9*ratio)', ceil(10**9*top),
              'arg(c,d,t,s,b)', arg, flush=True)
    flat = dict.fromkeys(PAIRS, 1)
    A = list(atoms(1, 2, -1, -1, 0))
    for r in (4, 5):
        E = energy(power(A, flat, r), r)
        lam = F(RATES[r], 1000)
        assert E > (lam-1)*lam**4
        print(TAG, 'flat k', 2*r, 'd=1 shell', E)



def jets(d, c, t, s, lead, offset, quart):
    """[EXACT COMPUTATION] Independent direct evaluation of a 3-sign past and 32 atoms."""
    u = 9*d
    past = (lead, t, s)
    M = 9**(5+len(past))

    def branch(a, x):
        z = u*x
        return (a+z+a*z*z*pow(2,-1,M)+(offset+a*c)*z**3
                +(quart+2*a)*z**4+(7-a)*z**5) % M

    def der(a, x):
        z = u*x
        return (1+a*z+3*(offset+a*c)*z*z+4*(quart+2*a)*z**3
                +5*(7-a)*z**4) % M

    def word(w, x):
        slope = 1
        for a in reversed(w):
            slope = slope * der(a, x) % M
            x = branch(a, x)
        return x, slope

    zero, slope = word(past, 0)
    inv = pow(d**len(past)*slope, -1, 9**5)
    table = {}
    for bits in product(SIGNS, repeat=5):
        x = word(tuple(s*z for z in bits), 0)[0]
        h = word(past, x)[0]-zero
        assert h % (9**len(past)) == 0
        table[bits] = s*(h//(9**len(past)))*inv % 9**5
    # [EXACT COMPUTATION] Remove pure first and second signs using three base values, not four.
    def reduce3(a, mod):
        def ref(i, j):
            return a[i,j,1,1,1]
        return {v:(z-ref(v[0],1)-ref(1,v[1])+ref(1,1)) % mod for v,z in a.items()}
    actual = reduce3(table, 9**5)
    assert all(z % 81 == 0 for z in actual.values())
    red = {v:(z//81)*pow(d*d,-1,729) % 729 for v,z in actual.items()}
    # [EXACT COMPUTATION] Unit factor 1+u^2 L, from the pure third sign.
    wdiff = (red[1,1,1,1,1]-red[1,1,-1,1,1])*pow(2,-1,729) % 729
    # [EXACT COMPUTATION] At fixed x,z,y the third sign also occurs in the higher interactions.
    out = []
    for b in range(9):
        data = list(atoms(d,c,t,s,b))
        pred = reduce3(dict(zip(product(SIGNS,repeat=5), (v[2] for v in data))),729)
        delta = (pred[1,1,1,1,1]-pred[1,1,-1,1,1])*pow(2,-1,729) % 729
        scale = wdiff*pow(delta,-1,729) % 729
        if scale % 81 == 1 and all((red[v]-scale*x) % 729 == 0 for v,x in pred.items()):
            out.append(b)
    assert len(out) == 1
    return out[0]


def check_jets():
    """[EXACT COMPUTATION] Independent jet and packed arithmetic controls."""
    for j, (d, c, (t,s)) in enumerate(product(UNITS,range(5),PAIRS)):
        jets(d+9*(j%9), c+9*j, t, s, SIGNS[j%2], 2*j+1, 3*j)
    hit = [q for q in range(9) if jets(1,2,-1,-1,1,3,q) == 0]
    assert len(hit) == 1
    assert hit == [8]
    print(TAG, 'direct jet tests 120; flat witness quart', hit)
    A = list(atoms(4, 2, 1, -1, 3))
    f = dict(zip(PAIRS, WEIGHTS[3][2]))
    z = Counter()
    for a,b,c in product(A, repeat=3):
        z[a[0]+b[0]+c[0],a[1]+b[1]+c[1],(a[2]+b[2]+c[2])%729] += f[a[3]]*f[b[3]]*f[c[3]]
    p = power(A, f, 3)
    actual = {(i,j,k):v for (i,j),h in p.items()
              for k,v in enumerate(UN(h.to_bytes(729*8, 'little'))) if v}
    assert actual == dict(z)
    y = Counter()
    for (i,j,k),v in z.items():
        y[i,j,k%81] += v
    assert energy(p, 3) == F(9**4*(9*sum(v*v for v in z.values())
                                  -sum(v*v for v in y.values())),2**30)


def tree_control():
    """[EXACT COMPUTATION] Independent rotations on a tree; exact finite check."""
    # [EXACT COMPUTATION] Units 1 mod 9 acting on the two possible valuations of a shell at depth 2.
    G = list(range(1,81,9))
    H = [h for h in range(81) if h%9]
    a = [{h:(h*h+(j+1)*h+2*j+1)%7 for h in H} for j in range(3)]

    def edge(i,j,r):
        return sum(a[i][h]*a[j][h*r%81] for h in H)

    total = sum(edge(0,1,r)*edge(1,2,s*pow(r,-1,81)%81) for r,s in product(G,repeat=2))
    sep = 1
    for i,j in [(0,1),(1,2)]:
        h = sum(edge(i,j,r) for r in G)
        assert h <= 3*sum(a[i].values())*sum(a[j].values())
        sep *= h
    assert total == sep
    print(TAG, 'tree product sum', total)


def mul(a, b, mask):
    """[EXACT COMPUTATION] Truncated multiplication over F_2."""
    s = 0
    while b:
        if b & 1:
            s ^= a
        a <<= 1
        b >>= 1
    return s & mask


def square(a):
    return sum(1 << (2*i) for i in range(a.bit_length()) if (a >> i)&1)


def walsh(v):
    j = 1
    while j < len(v):
        for i in range(0,len(v),2*j):
            for k in range(i,i+j):
                v[k], v[k+j] = v[k]+v[k+j], v[k]-v[k+j]
        j *= 2
    return v


def equal_char():
    """[EXACT COMPUTATION] All primitive tests for two scalar polynomial images."""
    # [EXACT COMPUTATION] E biased with digit mean sign 1/2. Sum E analytically, not by sampling.
    for n in range(1,10):
        m = n//2
        mask = (1 << m)-1
        cubes = [mul(mul(x,x,mask),x,mask) for x in range(mask+1)]
        good, bad = [0]*(1<<n), [0]*(1<<n)
        for x,y,z in product(cubes,repeat=3):
            P = square(mul(x,y,mask))
            Q = square(mul(x,z,mask))
            good[((P << 1) ^ (Q << 2)) % (1<<n)] += 1
            bad[((P << 1) ^ (P << 2)) % (1<<n)] += 1
        for vals in (good,bad):
            walsh(vals)
        if n >= 3 and n % 2:
            h = 3 << (n-2)
            assert bad[h] == 1 << (3*m)
            assert F(bad[h],1 << (3*m+h.bit_count())) == F(1,4)
        B = max(F(abs(good[h]),1 << (3*m+h.bit_count()))
                for h in range(1 << (n-1),1 << n))
        if n==9:
            assert B == F(1, 8)
            print(TAG, 'scalar cubics B9', B, 'duplicate-channel witness', F(1,4))
    # [EXACT COMPUTATION] The simple inseparable interleaver is an additive bijection at every depth.
    for m in range(1,6):
        assert len({square(x) ^ (square(y) << 1)
                    for x,y in product(range(1<<m), repeat=2)}) == 1 << (2*m)
    # [EXACT COMPUTATION] Four-term signed collision not a permutation.
    assert 1+4 == 2+3 and not (Counter([1,4]) == Counter([2,3]))


def arithmetic():
    """[EXACT COMPUTATION] Same-phase differences and a square-greedy prefix."""
    heads = (8,11,16,13,16,11,8,13,8)
    def lap(y):
        x = F(y,8)
        for a,b in zip(heads,heads[1:]):
            x += F(a,b)*x*x
        return 8*x

    C = sum(F(a,b) for a,b in zip(heads,heads[1:]))/8
    # [EXACT COMPUTATION] Modular iteration only, not a claim that these test residues are greedy starts.
    p = 17
    def mod(x,m):
        return x.numerator*pow(x.denominator,-1,m) % m

    for order in range(1,7):
        M = p**(order+2)
        y = [p]
        for j in range(order):
            y.append(mod(lap(y[-1]),M))
        for j in range(order):
            y = [(b-a)%M for a,b in zip(y,y[1:])]
        assert y[0] == mod(factorial(order)*C**order*p**(order+1),M)
    # [EXACT COMPUTATION] Four-step branch and secant-numerator controls.
    for i, expected in ((0, [(4,9),(11,4)]),(4, [(6,8),(9,5)])):
        hit = []
        for a in range(1,13):
            z, g = a, 1
            for j in range(i,i+3):
                g = g*(2*z+heads[j+1]) % 13
                z = z*(z+heads[j+1])*pow(heads[j],-1,13) % 13
            if (z+heads[i+4]) % 13 == 0:
                hit.append((a, g*(2*z+heads[i+4]) % 13))
        assert hit == expected
    # [EXACT COMPUTATION] One finite genuine lap on O.
    b0 = b = 24292165005
    for a,z in zip(heads,heads[1:]):
        n = -(-b//a)
        n += (1-n%2)
        assert gcd(a,b)==1 and a*n-b==z and gcd(z,b*b)==1
        b *= n
    assert (b-b0) % (b0*b0) == 0
    assert (b0%13,b%13)==(4,11)
    assert C == F(2439, 2288)
    assert b.bit_length() == 7984
    print(TAG, 'O coefficient', C, 'orders 1..6; ordinary lap bits', b.bit_length())
    assert F(3,10) == F(1,4)+F(1,25)+F(1,100)
    seed = F(3,11)
    r, D = seed, seed.denominator
    roots = []
    for _ in range(4):
        n = 1
        while n*n*r < 1:
            n += 1
        roots.append(n)
        r -= F(1,n*n)
        assert r>0
        D = lcm(D,n*n)
        assert (D*r).denominator == 1 and 0 < D*r
    assert roots == [2, 7, 21, 140]
    assert D * r == 1
    print(TAG, 'X roots', roots, 'D', D, 'D*r', D*r)
    X = roots[-3:]
    # [EXACT COMPUTATION] Squarefree sieve for small numerators.
    assert not any(2*i*i % 3 == 1 for i in range(3))
    assert D % 11 == 0 and D % 121 and D == 11*420**2
    assert (3*420**2) % 11 == 1
    # [EXACT COMPUTATION] For this window the exact two-sum diagonal at modulus larger than the range.
    assert all(b > 2*a for a,b in zip(X,X[1:]))
    M = 2*X[-1]+1
    bins = Counter((a+b)%M for a,b in product(X,repeat=2))
    assert sum(z*z for z in bins.values()) == 2*len(X)**2-len(X)


if __name__ == '__main__':
    check_jets()
    tree_control()
    equal_char()
    arithmetic()
    certificate()
    print(TAG, 'PASS')
