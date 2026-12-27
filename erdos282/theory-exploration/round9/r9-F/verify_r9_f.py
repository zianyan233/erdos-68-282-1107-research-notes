# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""R9-F: deterministic integer/rational certificates. Run python3 -B, no I/O except stdout."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt

if not __debug__:
    raise RuntimeError("Run without -O")

TAG = "[EXACT COMPUTATION]"
S = 10**9
C = S*S
RATES = {6: 2240, 8: 1823, 9: 1675, 10: 1550, 18: 1027}


def ceil(x):
    return -(-x.numerator // x.denominator)


def trig():
    """Error < 1 in units C. Reduce even the squared-modulus cosines to [0,pi/2]."""
    def atan(q, n):
        return sum(F((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(n))

    lo = 16*atan(5, 24) - 4*atan(239, 9)
    hi = 16*atan(5, 25) - 4*atan(239, 8)
    assert 3 < lo < hi < F(22, 7)

    def cosine(x, n):
        v = total = F(1)
        for i in range(1, n):
            v *= -x*x / ((2*i-1)*(2*i))
            total += v
        return total

    tab = []
    for i in range(41):
        a = C*cosine(hi*i/81, 16)
        b = C*cosine(lo*i/81, 17)
        nearest = (a + F(1, 2)) // 1
        assert 0 <= nearest <= C and nearest-1 < a <= b < nearest+1
        tab.append(nearest)
    absolute = tab + tab[:0:-1]
    twice = []
    for j in range(81):
        u = 2*min(j, 81-j)
        twice.append(tab[u] if u <= 40 else -tab[81-u])
    return absolute, twice


ABS, REAL = trig()
# h+sigma*s+s*z, storing z=+ in slots 0..8 and z=- in 9..17.
# Order of the four real weights: (--), (-+), (+-), (++).
COORD = [tuple((h+sig*s+s*z) % 9 + (9 if z < 0 else 0)
               for s, z in product((-1, 1), repeat=2))
         for sig in (1, -1) for h in range(9)]


def twists(g):
    # Conjugation pairs (t,v) with (-t,-v), including the wrap.
    for t in range(5):
        for v in range(9 if t else 5):
            pattern = []
            for h in range(9):
                u = (9*v + 9*t*h + t*g) % 81
                pattern.append((REAL[9*t], REAL[u], REAL[(u+9*t) % 81],
                                REAL[(u-9*t) % 81]))
            yield pattern*2, 1 if t == v == 0 else 2


def products(f):
    for i, j, r, s in COORD:
        a, b, c, d = f[i], f[j], f[r], f[s]
        yield ((a*a+b*b+c*c+d*d)*C, 2*(a*b+c*d), 2*(a*c+b*d), 2*a*d, 2*b*c)


def evolve(data, pattern):
    out = []
    for (base, x, y, z, w), (u, v, r, s) in zip(data, pattern):
        sq = base + x*u + y*v + z*r + w*s
        out.append(isqrt(max(0, sq) // (16*C)))
    return out


def certificate(g, k):
    # Entries of each vector returned by choose are upper sums at
    # (depth, incoming sign). Common factor S**(-k) is kept outside.
    depth = 4 if k == 18 else 2
    num, den = RATES[k], 1000
    scale = S**k
    patterns = tuple(twists(g))
    assert sum(w for _, w in patterns) == 81
    prices = [den**(2*j) * num**(2*(depth-j)) for j in range(depth+1)]
    nvisits = 0

    def choose(f, j):
        nonlocal nvisits
        nvisits += 1
        # Initial product rounded once, then at most two units of error per twist.
        err = 2 + 2*j
        powers = [(x+err)**k for x in f]
        left, right = sum(powers[:9]), sum(powers[9:])
        stop = [0]*(2*depth+2)
        stop[2*j:2*j+2] = left, right
        price = prices[j]*(left + right)
        if j == depth or max(powers)*10**8 < scale:
            return price, stop
        data = tuple(products(f))
        cont = [0]*len(stop)
        cost = 0
        for pattern, multiplicity in patterns:
            value, vec = choose(evolve(data, pattern), j+1)
            cost += multiplicity*value
            if cost >= price:
                return price, stop
            for i, x in enumerate(vec):
                cont[i] += multiplicity*x
        return cost, cont

    totals = [0]*(2*depth+2)
    for l in range(1, 5):
        # One translate orbit if l is a unit, three if l=3.
        for v in range(3 if l == 3 else 1):
            f = [ABS[9*l]*ABS[(9*v+9*l*h+l*g) % 81] // (C*S) for h in range(9)]
            _, vec = choose(f*2, 0)
            for i, x in enumerate(vec):
                totals[i] += (2 if l == 3 else 6)*x  # denominator 3
    B = [F(max(totals[2*j:2*j+2]), 3*scale) for j in range(depth+1)]
    rate = F(num, den)
    bill = sum(b / rate**(2*j+1) for j, b in enumerate(B))
    assert bill < rate-1, (g, k, B, bill)
    return bill, nvisits


def transfer():
    for k, r in RATES.items():
        ans = [certificate(g, k) for g in (1, 2, 4, 5, 7, 8)]
        print(TAG, "k", k, "rate/1000 numerator", r, "ceil(1e6 bill)",
              [ceil(x*10**6) for x, _ in ans], "nodes", sum(n for _, n in ans), flush=True)
    A = {k: F(r, 1000) for k, r in RATES.items()}
    for u in range(6):
        # For five active ratios 1/2 would be too weak. Keep four signs.
        one = F(comb(4, 2), 16) if u >= 4 else (F(1, 2) if u else F(1))
        assert one <= (A[6]/9)*2**(6-u)
        assert F(3, 8) <= one <= F(2, 9)*2**(6-u)
    assert F(1, 2) > 2*A[6]/9  # crude v=5 bound fails even at 2.240
    rho = (A[6]/9)*A[10]**2*A[18]**18
    assert rho < 1 < F(5, 16)*A[10]**2*A[18]**18
    print(TAG, "20-shell rho", rho, "ceil(1e6 rho)", ceil(rho*10**6))


def dyadic():
    # Positive lifts in Z_2[pi], pi**e=2. An int packs pi-adic binary digits.
    # Addition/multiplication use e interleaved ordinary binary integers.
    seen = []
    for e in (1, 2, 3, 4, 7, 11):
        n = 2*e+7
        mod = 1 << n

        def add(x, y):
            while y:
                x, y = x ^ y, ((x & y) << e) % mod
            return x

        def mul(x, y):
            acc = 0
            while y:
                if y & 1:
                    acc = add(acc, x)
                x, y = (2*x) % mod, y >> 1
            return acc

        def val(x):
            return (x & -x).bit_length()-1 if x else n

        def neg(x):
            return mul(x, sum(1 << i for i in range(0, n, e)))

        assert add(1, 1) == 1 << e and add(1, neg(1)) == 0
        roots = []
        for b in (0, 1):
            # Solve w*w-w=pi, equivalently w=w*w-pi.
            w = b
            for _ in range(n):
                w = add(mul(w, w), neg(2))
            assert w % 2 == b and add(mul(w, w), neg(w)) == 2
            roots.append(w)
        assert add(*roots) == 1
        d0 = neg(1)
        d1 = add(add(roots[0], roots[0]), d0)
        pair = (val(add(d1, neg(d0))), val(add(d1, d0)))
        assert pair == (e+1, e)
        seen.append((e, *pair))
    print(TAG, "dyadic (e, difference, sum) orders", seen)


def hybrid():
    def qmul(x, j):
        a, b, c, d = x
        z = ((-b, a, d, -c), (-c, -d, a, b), (-d, c, -b, a))[j]
        return tuple(s+2*t for s, t in zip(x, z))

    # Affine graph (r,r^2,r^3), Vandermonde.
    assert (1*2*3*1*2*1) % 17 == 12
    assert all(2*(a-b) % 17 for a in range(4) for b in range(a))
    words = [(1, 0, 0, 0)]
    pairs = worst = 0
    for l in range(1, 6):
        words = [qmul(x, j) for x in words for j in range(3)]
        for i, x in enumerate(words):
            for y in words[:i]:
                delta = sum((a-b)**2 for a, b in zip(x, y))
                assert 0 < delta <= 4*5**l < 17**(l+1)
                v = 0
                while delta % 17 == 0:
                    delta //= 17
                    v += 1
                worst = max(worst, v)
                pairs += 1
    print(TAG, "hybrid projection quaternion pairs", pairs, "max order", worst)


def geometry():
    # Squared numerator of the Fourier coefficient on (x,x^2)
    # computed as a formal histogram of differences, not via cosines.
    p = 5
    num = 0
    for n in range(1, 4):
        m = p**n
        for a, b in product(range(m), repeat=2):
            if a % p == b % p == 0:
                continue
            # The x sum vanishes unless m divides 2*b*h.
            poly = [0]*m
            for h in range(m):
                if (2*b*h) % m == 0:
                    poly[(a*h+b*h*h) % m] += m
            poly[0] -= m if b % p else 0
            assert all(poly[i] == poly[(i+m//p) % m] for i in range(m))
            num += 1
    # Finite signed rotations far outside the small-coordinate estimate;
    # the grid tree is injective at finite levels.
    digits = ((0, 0), (1, 400), (249, 3))
    pts = {(0, 0)}
    for r in range(1, 7):
        m = 19**r
        nxt = set()
        for x, y in pts:
            for (a, b), (s, t) in zip(digits, ((x, y), (-y, x), (-x, -y))):
                nxt.add(((a+19*s) % m, (b+19*t) % m))
        pts = nxt
        assert len(pts) == 3**r
    print(TAG, "parabola primitive tests", num, "rotation centers", len(pts))


def carry():
    # Check integer wrap in a two-column twisted constraint, the separated
    # numerator of its phase and the two scalar h updates.
    total = wraps = 0
    for g in (1, 2, 4, 5, 7, 8):
        u = (9*pow(g, -1, 81)) % 729
        for k in (8, 9, 10):
            hs = [(3*i+i*i+g) % 9 for i in range(k)]
            sig = [1 if i % 3 else -1 for i in range(k)]
            for bits in product((0, 1), repeat=k):
                r = sum(bits)
                j = r % 9
                signs = [2*x-1 for x in bits]
                t = 2*j-k + u*(5-k)
                def phi(i, x):
                    return ((1+u*hs[i])*x + sig[i]*u*pow(2, -1, 729)*x*x) % 729
                rem = (t-sum(phi(i, x) for i, x in enumerate(signs))) % 729
                assert rem % 9 == 0
                jp = (k+rem//9*g)*5 % 9
                b = (5+sum(hs)-sum(sig)*5)*5 % 9
                shift = sum(a*x for a, x in zip(hs, bits))
                assert jp == (b-shift-g*(r-j)//9) % 9
                # Check phase identity including t-frequency and v-frequency.
                v, tau = (r+g) % 9, (shift+1) % 9
                rz = (3*r+shift) % (k+1)
                pref = -9*v*j - 9*tau*b - tau*g*j
                sep = pref+sum((9*v+9*tau*h+tau*g)*x for h, x in zip(hs, bits))+9*tau*rz
                assert (sep-9*tau*(rz-jp)) % 81 == 0
                wraps += r >= 9
                total += 1
    for h in range(9):
        for sig in (-1, 1):
            for i, (s, z) in enumerate(product((-1, 1), repeat=2)):
                first = (h+sig*s) % 9
                assert COORD[h+(sig < 0)*9][i] == (first+s*z) % 9+(z < 0)*9
    print(TAG, "compatible first columns", total, "integer wraps", wraps)



def packet():
    # Six actual derivative ratios, independently evaluated on the whole
    # 108-letter prefix and on the windows. Asymmetric cubic at every unit g.
    m, R = 6, 3
    mod = 9**m
    depth = m-R
    small = 9**depth
    tails = list(product((-1, 1), repeat=depth))
    delays = (1, 2, 1, 3, 2, 1)
    half = pow(2, -1, mod)

    def log9(q):
        assert q % 9 == 1
        a = q-1
        total = 0
        # j >= 2*m implies 2*j-v_3(j) >= 2*m.
        for j in range(1, 2*m):
            u, s = j, 1
            while u % 3 == 0:
                u //= 3
                s *= 3
            total += (-1)**(j+1)*(a**j//s)*pow(u, -1, mod)
        return total % mod

    def ratios(x, y):
        return x*pow(y, -1, mod) % mod

    def bits(seed):
        return tuple(1 if seed >> j & 1 else -1 for j in range(m))

    peaks = []
    for g in (1, 2, 4, 5, 7, 8):
        u = 9*pow(g, -1, mod) % mod

        def word(w, x=0):
            jac = 1
            for s in reversed(w):
                y = x*u % mod
                c = 1 if s == 1 else 2
                jac = jac*(1+s*y+3*c*y*y) % mod
                x = (s+y+half*s*y*y+c*y**3) % mod
            return x, jac

        def whole(w):
            x, j = word(w)
            return (1+18*x)*j % mod

        for r in range(len(tails)):
            paths = [bits(31+g)]*2
            pred = 1
            testlog = 0
            for i, delay in enumerate(delays):
                guard = bits(g+13*i)
                hid = bits(25*i+g)
                alt = hid[:-delay]+(-hid[-delay],)+hid[m-delay+1:]
                v = bits(19*i+7*r+g)
                left, right = guard+hid, guard+alt
                paths[0] += left+v
                paths[1] += right+v
                x = word(v)[0]
                ratio = ratios(word(left, x)[1], word(right, x)[1])
                pred = pred*ratio % mod
                testlog += log9(ratio)
            actual = ratios(*(whole(w) for w in paths))
            assert pred == actual and testlog % mod == log9(actual)

        density = Counter({0: 1})
        holder = 1
        for i, delay in enumerate(delays):
            hid = bits(25*i+g)
            alt = hid[:-delay]+(-hid[-delay],)+hid[m-delay+1:]
            guard = bits(g+13*i)
            first = bits(7*i+g)[:R-delay]
            logs = []
            for tail in tails:
                x = word(first+tail)[0]
                logs.append(log9(ratios(word(guard+hid, x)[1], word(guard+alt, x)[1])))
            assert all((y-logs[0]) % 9**R == 0 for y in logs)
            vals = [((y-logs[0])//9**R) % small for y in logs]
            assert len(set(vals)) == len(tails)
            triples = Counter((x+y+z) % small for x, y, z in product(vals, repeat=3))
            holder *= sum(a*a for a in triples.values())
            out = Counter()
            for x, a in density.items():
                for y in vals:
                    out[(x+y) % small] += a
            density = out
        peak = max(density.values())
        assert peak**6 <= holder and sum(density.values()) == len(tails)**6
        peaks.append(peak)
    print(TAG, "48 guarded slope products; six-lane peaks out of", len(tails)**6, peaks)

def product_bits(x, y, mask):
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        y >>= 1
    return z & mask


def cube(x, mask):
    return product_bits(product_bits(x, x, mask), x, mask)


def walsh(a):
    t = 1
    while t < len(a):
        for i in range(0, len(a), 2*t):
            for j in range(i, i+t):
                x, y = a[j], a[j+t]
                a[j], a[j+t] = x+y, x-y
        t *= 2


def entry_switch():
    # (19), m=3. For fixed low B and Z the first term is known.
    for N in (12, 13):
        r = N//2
        low, b0 = N-r, r//3
        assert b0 == 2 and r <= low
        # Every h_N=1 gives a triangular map on the high cube bits.
        for h in range(1 << N, 2 << N):
            pivots = [(h >> (i+1)).bit_length()-1 for i in reversed(range(r))]
            assert pivots == list(range(low, N))
        mask = (1 << N)-1
        total = 0
        for prefix in range(1 << low):
            counts = Counter(cube(prefix | (t << low), mask) >> low
                             for t in range(1 << r))
            peak = max(counts.values())
            if prefix % (1 << b0):
                b = (prefix & -prefix).bit_length()-1
                assert peak <= 1 << (2*b) <= 1 << (r-b0)
            total += peak
        assert 2*total <= 1 << N
        print(TAG, "(19) N", N, "pivots", pivots, "fiber upper bound", F(total, 1 << N))


def nonlinear():
    # Alphabet a,b,c,e. Underlying branches are conjugated by Y=B+t Z^3.
    # Enumerate the full measure vs. independently built nonlinear fibers.
    checked = 0
    for n in range(1, 5):
        M = 1 << n
        mask, top = M-1, M//2
        for shear in (False, True):
            ys = [(b, z, b ^ ((cube(z, mask) << 1) & mask))
                  for b, z in product(range(M), repeat=2)]
            lookup = []
            for x in range(M):
                for b, z, y in ys:
                    q = x & b & z
                    gate = 0
                    for r in range(1, n):
                        gate ^= (q << r) & mask
                    if shear:
                        gate ^= (product_bits(x, cube(b, mask), mask) << 1) & mask
                    lookup.append((x + M*(y + M*z), gate))
            vmax = {}
            for h in range(top, M):
                freq = Counter()
                for y, z in product(range(M), repeat=2):
                    b = y ^ ((cube(z, mask) << 1) & mask)
                    row = 0
                    for i in range(n):
                        tail = h >> (i+1)
                        val = (tail.bit_count() & (b >> i) & (z >> i) & 1)
                        if shear:
                            val ^= (tail & cube(b, mask)).bit_count() & 1
                        row += val << i
                    freq[row] += 1
                vmax[h] = F(max(freq.values()), M*M)
            for reads in range(M):
                probs = [3**(reads & ~e).bit_count()*2**(n-reads.bit_count()) for e in range(M)]
                hist = [0]*(M**4)
                for i, gate in lookup:
                    for e, w in enumerate(probs):
                        hist[i + M**3*(gate ^ e)] += w
                walsh(hist)
                assert hist[0] == M**3*4**n
                actual = max(abs(z) for z in hist[top*M**3:])
                assert all(z == 0 for i, z in enumerate(hist[:top*M**3])
                           if i & (top*(1+M+M*M)))
                ans = max((F(v, 2**h.bit_count()) for h, v in vmax.items()
                           if h & ~reads == 0), default=F(0))
                assert F(actual, hist[0]) == ans
                if not shear and reads & top:
                    j = (reads ^ top).bit_length()-1
                    predicted = F(1, 2)*F(3, 4)**(n-1)
                    if j >= 0:
                        predicted = max(predicted, F(1, 4)*F(3, 4)**(n-1-j))
                    assert ans == predicted
                checked += 1
    print(TAG, "cubic-shear Walsh vs nonlinear fiber maxima", checked)


if __name__ == "__main__":
    dyadic()
    hybrid()
    geometry()
    carry()
    packet()
    nonlinear()
    entry_switch()
    transfer()

