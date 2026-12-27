# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent finite challenges for R11-X. No input files or output files."""
from fractions import Fraction as Q
from itertools import combinations, product, permutations
from math import ceil, floor, gcd, isqrt, lcm, prod


def term(n):
    return Q(1, n**2)


def gap(n):
    return Q(2*n-1, (n*(n-1))**2)


def val(x, p):
    assert x
    if isinstance(x, Q):
        return val(x.numerator, p) - val(x.denominator, p)
    return next(i for i in range(abs(x).bit_length()+1) if x % p**(i+1))


def factors(a):
    assert a > 0
    p = 2
    while p*p <= a:
        if not a % p:
            e = val(a, p)
            yield p, e
            a //= p**e
        p += 1 if p == 2 else 2
    if a > 1:
        yield a, 1


def squarepart(a):
    return prod(p**(e//2) for p, e in factors(a))


def tails(word):
    out = [Q(0)]
    for n in reversed(word):
        assert out[-1] < gap(n)
        out.append(out[-1]+term(n))
    return out[::-1]


def orbit(x, length):
    # Compare squares with the integer ceiling of the reciprocal.
    a, b = x.as_integer_ratio()
    ns, rs = [], []
    while a and len(ns) < length:
        z = (b+a-1)//a
        n = isqrt(z)
        n += n*n < z
        assert (n-1)**2*a < b <= n*n*a
        assert not ns or n > ns[-1]
        ns.append(n)
        rs.append(Q(a, b))
        a, b = a*n*n-b, b*n*n
    return ns, rs


def ranks(D, past):
    # Order statistics as lcm of all k-wise gcds, not an online update.
    return tuple(lcm(D, *(gcd(*c) for c in combinations(past, k)))
                 for k in (1, 2, 3))


def grid(lo, hi, g):
    # Integer index interval, excluding BOTH ends (even integral endpoints).
    a, b = floor(lo*g*g)+1, ceil(hi*g*g)-1
    return max(0, b-a+1), Q(a, g*g)


def windows(ns, rs, scale):
    end = len(ns)-2
    two, three, b, err, v = [], [], [], [], []
    for i in range(end):
        z = scale[i]*(rs[i]-rs[i+2])
        two.append(ceil(z))
        z3 = z + scale[i]*term(ns[i+2])
        three.append(floor(z3+Q(1, 2)))
        b.append(scale[i]*rs[i+2])
        err.append(two[i]-z)
        v.append(scale[i]*rs[i]-two[i])
        assert v[i] == b[i]-err[i] and 0 <= err[i] < 1
        if scale[i]*rs[i+3] < Q(1, 2) and v[i].denominator == 1:
            assert three[i] == scale[i]*rs[i]
    defects, ok, counted = [], [], 0
    for i in range(end-1):
        A, B = scale[i:i+2]
        m, c = B//A, B//ns[i]**2
        assert B == A*m == c*ns[i]**2
        h = two[i+1]+c-m*two[i]
        assert h == m*v[i]-v[i+1] == B*term(ns[i+2])+err[i+1]-m*err[i]
        assert h > -m
        residue = (two[i+1]+c) % m == 0
        assert residue == (h % m == 0)
        if residue or m*err[i] < 1:
            assert h >= 0
        defects.append(h)
        ok.append(residue)
        if max(b[i:i+2]) < 1 and v[i].denominator == 1:
            counted += 1
            assert v[i] == v[i+1] == 0 and residue
            assert (m*err[i] < 1) == (m*b[i] < 1)
        w = isqrt(B)
        if w*w == B:
            assert (m*b[i] < 1) == (w < ns[i+2])
        a = A*rs[i]-three[i]
        a1 = B*rs[i+1]-three[i+1]
        assert m*a-a1 == three[i+1]-m*three[i]+c
        if m*abs(a)+abs(a1) < 1:
            assert a1 == m*a
    for i in range(end):
        # Never silently throw away the right-hand boundary of a finite run.
        rhs = sum(Q(h, scale[j+1]) for j,h in enumerate(defects[i:], i))
        assert v[i] == scale[i]*(rhs+v[-1]/scale[end-1])
        if all(ok[i:]) and v[-1] >= 0:
            assert v[i] >= 0
            if b[i] < 1 and i < end-1:
                assert defects[i] == 0
    return counted, defects, v


def hostile_windows():
    ns = [8, 32, 256, 4096, 1 << 18, 1 << 27, 1 << 41]
    r = tails(ns)
    for seed in (1, 3, 32, 256, 1 << 27, 1 << 41):
        A = [lcm(seed, *ns[:i])**2 for i in range(len(ns)+1)]
        windows(ns, r, [seed*prod(ns[:i])**2 for i in range(len(ns)+1)])
        _, h, v = windows(ns, r, A)
        if seed == 32:
            assert A[0] == A[1] == A[2] and A[0]*r[2] < 1
            assert h[0] == 1 and v[1] < 0 and h[2] % (A[3]//A[2])
        if seed == 1 << 41:
            assert len(set(A)) == 1 and max(h) > 0  # early huge tails
    # Perturb an exact finite plateau with bounded rounding errors.
    for ratios in product((1, 2, 4), repeat=4):
        for w in (Q(1, 8), Q(-1, 8)):
            for m in ratios[::-1]:
                options = [(w+k)/m for k in range(-2, 3) if abs(w+k) <= Q(3, 4)]
                assert options == [w/m]
                w = options[0]
    a = [4]
    while len(a) < 15:
        a.append(ceil(Q(3*a[-1], 2)))
    ns = [2**e for e in a]
    tails(ns)
    for i in range(1, len(ns)-2):
        n, u, w = ns[i:i+3]
        M = ns[i-1]
        assert term(u-1) < gap(n) and n*n*M*M < w*w
        for k in (2, 3):
            z = sum(term(s) for s in ns[i:i+k])*M*M
            assert 0 < z < Q(1, 2)
            assert (n//M)**2*z == 1+Q(n*n, u*u)+(Q(n*n, w*w) if k==3 else 0)
    print("A1/A2/B1: repeated plateaus, finite carry trap, backwards propagation, power boundary")


def block_norms():
    for k in range(1, 5):
        for row in product(range(8), repeat=k):
            if any(x % 2 for x in row):
                assert sum(x*x for x in row) % 8
    for p in (3, 7, 11, 19):
        assert all((x*x+1) % p for x in range(p))
    # Track all possible odd square roots rather than lifting one chosen bit.
    roots = {1}
    for s in range(1, 49):
        N = 2**s
        roots = {z for y in roots for z in (y, y+N//2) if not (z*z+7) % N}
        if s < 3:
            continue
        assert len(roots) == 4
        ns = []
        for t in (2*pow(max(roots), -1, N), 2, 2, 2, 1):
            low = ns[-1]**2 if ns else 8
            ns.append(t+2*N*ceil(Q(low-t, 2*N)))
        L = lcm(*ns)
        row = [L//n for n in ns]
        assert val(L, 2) == gcd(*row) == 1 and sum(t*t for t in row) % N == 0
        assert orbit(tails(ns)[0], 6)[0] == ns and len(set(ns)) == 5
    for start in range(6):
        for logs in product(range(5), repeat=4):
            z = start
            for t in logs:
                nxt = max(z, t)
                if nxt > t:
                    assert nxt == z and nxt-t <= z
                z = nxt
    coeff = [(3, 4), (2, 3), (1, 2)]*6
    v = Q(1)
    drift = 0
    for d,m in coeff:
        v *= Q(m, d)
        drift += val(m, 2)-val(d, 2)
        assert val(v, 2) == drift
    assert drift == 12
    print("A3: primitive mod 8, inert pairs, variable coefficients, greedy five terms s=3..48")


def slots():
    for orders in product(range(5), repeat=6):
        seed, *row = orders
        E, K, H = [], [], []
        for i in range(6):
            a,b,c = sorted([seed]*3+row[:i], reverse=True)[:3]
            layers = [2*(seed >= j)+sum(x >= j for x in row[:i]) for j in range(1,5)]
            E.append(layers.count(1))
            K.append(sum(max(0, x-2) for x in layers))
            H.append(b)
            assert a-b == E[i] and 2*b+E[i]+K[i] == 2*seed+sum(row[:i])
            if i:
                assert c <= H[i-1] <= b and K[i] >= K[i-1]
                assert max(0, row[i-1]-max([seed]+row[:i-1])) <= E[i]
                for j in range(i):
                    assert row[i-1] <= E[j]+E[i]+K[i]+sum(row[j:i-1])
    for a in range(8):
        for w in range(26):
            eta = 1-Q(a,8)
            count,_ = grid(Q(a,8), Q(a+w,8), 1)
            assert (count >= 2) == (Q(w,8) > 1+eta)
            assert count == max(0, ceil(Q(w,8)-eta))
    print("B2/B3: 15625 prime histories, all cut pairs, integral offsets and open ties")


def mismatch():
    x, y = Q(1,147), Q(20932,3076983)
    ns = [13,34,221,3509]
    assert orbit(x,4)[0] == ns[:3]+[5359] and orbit(y,4)[0] == ns
    pr = sum(map(term, ns[:2]))
    s = pr+term(221)
    M,H,J = ranks(21,ns[:3])
    assert ranks(21,ns[:2]) == (9282,21,21) and (M,H,J) == (9282,4641,21)
    assert grid(pr+term(221), pr+min(term(220),gap(34)), 21) == (1,x)
    lo, hi = s+term(3509), s+min(term(3508),gap(221))
    assert grid(lo,hi,H) == (1,y) and grid(lo,hi,J)[0] == 0
    assert H**2*gap(221) == Q(194481,48400) and grid(s,s+gap(221),H)[0] >= 2
    assert (M*M*(x-pr),M*M*(x-s),M*M*(y-s)) == (1767,3,7)
    assert H*H*(y-x) == 1 and M*M*(y-x) == 4 and (M//221)**2 == 1764
    assert ceil(M*M*(lo-pr)) == 1771
    W = 147*(13*34)**2
    assert 5358**2 < W == 28718508 < 5359**2 and W*(x-s) == 1
    for i,n in enumerate(ns):
        assert s+Q(1,3509**2-1)-sum(map(term,ns[:i])) < term(n-1)
    # First realizable follower need not put its ENTIRE cell inside.
    assert term(15) < gap(8) < term(14)
    print("B4: grid counts 1/1/0, lifts 1767 -> 3 vs 7, ceiling 1771, strip equality")


def crt_check(r, past, M, H):
    A, B = r.as_integer_ratio()
    E = M//H
    U = M*M*r
    assert U.denominator == 1 and B % E**2 == 0 and gcd(E,int(U)) == 1
    if E == 1 or max(A,B) >= 2**28:
        return 0
    a, b = squarepart(A), squarepart(B)
    S, T = A//a**2, B//b**2
    z = a*M//(T*b)
    assert M % (T*b) == 0 and A*T <= U == S*T*z*z
    # Incrementally merge the prime-power residues (including p=2).
    w, mod = 0, 1
    for p,e in factors(E):
        power = p**(2*e)
        leader, = [M//n for n in past if M//n % p]
        assert (U+leader**2) % power == 0
        w += mod*((leader-w*z)*pow(mod*z,-1,power) % power)
        mod *= power
    assert mod == E*E and (w*w+S*T) % mod == 0 and gcd(w,E) == 1
    return 1


def seeds(Y):
    return {Q(p,q) for q in range(1,Y+1) for p in range(1,q//49+1) if 49*p < q}


def rational_runs():
    cuts = crts = decodes = blocks = 0
    for x in seeds(301):
        D = x.denominator
        ns, rs = orbit(x,8)
        cuts += len(ns)
        ranks_at = [ranks(D, ns[:i]) for i in range(len(ns)+1)]
        P = [prod(ns[:i]) for i in range(len(ns)+1)]
        for F in ([D*p*p for p in P], [m*m for m,_,_ in ranks_at]):
            if len(ns) >= 4:
                decodes += windows(ns, rs+[rs[-1]-term(ns[-1])], F)[0]
        for i,(n,r) in enumerate(zip(ns,rs)):
            M,H,J = ranks_at[i]
            N,G,L = ranks_at[i+1]
            assert (N,G,L) == (lcm(M,n), lcm(H,gcd(n,M)), lcm(J,gcd(n,H)))
            assert H % L == 0 and (N//G) % (N//M) == 0
            K = D**2*P[i]//(M*H)
            assert K*M*H == D**2*P[i]
            s = x-r
            crts += crt_check(r, ns[:i], M, H)
            if r > term(n):
                hi = term(n-1)
                if i:
                    hi = min(hi,gap(ns[i-1]))
                for g in (J,H):
                    how, first = grid(s+term(n),s+hi,g)
                    idx = (x-first)*g*g
                    assert idx.denominator == 1 and 0 <= idx < how
                    U = M*M*(first-s)
                    assert (U+M*M*s) % (M//g)**2 == 0
                    if g*g*gap(n) <= 1:
                        assert first == x and how == 1
            for j in range(i+1,len(ns)):
                B,h,_ = ranks_at[j]
                K1 = D**2*P[j]//(B*h)
                assert K1 % K == 0
                assert ((M//H)*(B//h)*K1*prod(ns[i:j-1])) % ns[j-1] == 0
                if j-i <= 4:
                    blocks += 1
                    C = lcm(*ns[i:j])
                    S = C*C*(r-rs[j])
                    assert S.denominator == 1 and val(S,2) <= 2
                    assert (B//M)**2*(M*M*r)-B*B*rs[j] == S*(B//C)**2
    counts = (cuts, crts, decodes, blocks)
    assert counts == (4352,1110,5047,11904), counts
    print("Rational cuts / CRT / clear windows / blocks:",counts)


def links():
    count = drops = 0
    for q in range(50,191):
        ns,r = orbit(Q(1,q),9)
        for i,j in combinations(range(len(ns)),2):
            if j-i > 4:
                continue
            count += 1
            A, B = prod(ns[:i]), prod(ns[i:j])
            T, U = q*A*r[i], q*A*B*r[j]
            for D in (1, q):
                M,H,_ = ranks(D,ns[:i])
                K = D**2*A//(M*H)
                V = M*M*q*r[i]
                assert V.denominator == 1 and T*D**2*(M//H) == V*K
                assert (D**2*(M//H)) % T.denominator == 0
            debit = q*A*B*sum(map(term,ns[i:j]))
            assert B*T-U == debit
            for p in (2,3,5,7,11,13,17,19):
                if val(U,p) < val(T,p) < 0:
                    drops += 1
                    b, u = val(A,p), val(B,p)
                    e = max(val(n,p) for n in ns[i:j])
                    assert val(U,p) == val(debit,p) >= val(q,p)+b+u-2*e
                    assert 2*e > b+u and u >= e > b
    assert (count,drops) == (3424,168)
    # Exact adversarial order model: minimal upgrades and large seed floors.
    for seed in (0,8,300):
        powers = []
        for k in range(14):
            powers.append(1+sum(powers))
            if k >= 2:
                rem = sorted([seed,seed]+powers)[:-2]
                assert sum(rem) >= powers[-3] == 2**(k-2)
    # A common rational base need NOT be an integer without the order step.
    alpha = Q(3,2)
    for d in range(1,9):
        L = lcm(*range(1,9))
        assert (alpha**d)**(L//d) == alpha**L and val(alpha**d,2) == -d
    print("B6: links / negative drops:",count,drops,"; minimal upgrades and noninteger rate")


def radical_floor(num, den, k):
    # Greedy bit setting; certify both sides independently of approximations.
    x = 0
    for bit in reversed(range(num.bit_length()//k+1)):
        t = x | (1 << bit)
        if den*t**k <= num:
            x = t
    assert den*x**k <= num < den*(x+1)**k
    return x


def triples():
    for m in (3,5,7):
        mod = 5 if m == 5 else 8
        units = [a for a in range(mod) if gcd(a,mod)==1]
        for row in product(units,repeat=3):
            coeff, S = prod(row)**2-m, sum(x*x for x in row)
            if m == 5:
                assert (coeff*S) % 5
            else:
                assert val(coeff,2) == 1 and S % 4 == 3
                for odd in (1,3):
                    forced = [t for t in (1,3) if (coeff*t-2*S*odd) % 8 == 0]
                    assert forced == [3*odd*pow((1-m)//2,-1,4) % 4]
                    assert (forced[0]*m) % 4 not in forced
    # kappa^6=1/2. Also test strict rounding UP independently of report floors.
    for strict in (False,True):
        D = T = 2**160
        used, ns = D, []
        for _ in range(3):
            xyz = []
            for e,h,w in ((3,3,24),(21,-3,24),(33,-7,24)):
                # factor^24 = T^e * 2^h (a has kappa^(-18) = 2^3)
                base = radical_floor(T**e << max(h,0), 1 << max(-h,0), w)
                t = base+strict
                while t % 16 != 1 or gcd(t,used) != 1:
                    t += 1
                assert (t-base)**16 <= T
                if strict:
                    assert t > base
                used *= t
                xyz.append(t)
            a,b,c = xyz
            ns += [a*b,a*c,b*c]
            assert lcm(*ns[-3:]) == a*b*c
            assert sum(map(term,ns[-3:]))*(a*b*c)**2 == a*a+b*b+c*c
            T = radical_floor(ns[-1]**9,2,6)
        tails(ns)
        for n,m in zip(ns, ns[1:]):
            assert n < m and term(m-1) < gap(n)
            assert abs(2*m**6-n**9)*1024 < n**9
        crowded, Y = [], []
        for i in range(10):
            M,H,J = ranks(D,ns[:i])
            assert J == D and M*H == D**2*prod(ns[:i])
            if not i % 3:
                assert M == H and ranks(1,ns[:i]) == (M//D,H//D,1)
                if i < 9:
                    Y.append(Q(M*M,ns[i]**2))
            if i:
                s = sum(map(term,ns[:i]))
                if grid(s,s+gap(ns[i-1]),H)[0] >= 2:
                    crowded.append(i)
        assert crowded == [3,6,9]
        assert all(abs(v-2*u)*1024 < 1 for u,v in zip(Y,Y[1:]))
    print("B5: odd rates, two rounding policies, all 8 transitions each; crowding",crowded)


def archive():
    # Count by a sieve of denominator grids, independently by growing forward
    # word prefixes and keeping the intersection of all previous upper edges.
    X = 320
    population = seeds(X)
    actual = set()
    for x in population:
        r = x
        for n in range(8, X+1):
            if n*n*r >= 1:
                r -= term(n)
            if not r:
                actual.add(x)
                break
    words = set()
    todo = [(8,Q(0),Q(1,49))]
    while todo:
        start,s,hi = todo.pop()
        for n in range(start,X+1):
            y = s+term(n)
            if y >= hi:
                continue
            if y.denominator <= X:
                words.add(y)
            if n < X and term(X) < min(hi-y,gap(n)):
                todo.append((n+1,y,min(hi,s+term(n-1))))
    assert words == actual and (len(population),len(words)) == (629,16)
    for l,n in combinations(range(1,34),2):
        d = gcd(l,n)
        a,b = l//d,n//d
        C = gcd(d*d,a*a+b*b)
        B = (d*a*b)**2//C
        r = term(l)+term(n)
        assert r.denominator == B and squarepart(B)*C == d*a*b*squarepart(C)
        for shift in (Q(0),-r,Q(2,15),Q(-1,12)):
            u = squarepart(B)
            while gcd(u,shift.denominator) > 1:
                u //= gcd(u,shift.denominator)
            assert squarepart((shift+r).denominator) % u == 0
    for x in (Q(1,3),Q(297,200),Q(149,100),Q(222,100),Q(2249,1000)):
        delta = min(Q(1,100),(Q(9,4)-x)/3)
        assert 5*x/3 <= 4-18*delta and 4*x/9 <= 1-delta
        if x < Q(3,2):
            assert (2-x)/2-(1-2*x/3) == x/6 > 0
            assert 1-2*x/3-delta == (Q(297,200)-x)*2/3
    for h,delta in product((Q(0),Q(1,100)),repeat=2):
        top = Q(9,4)+h
        v = Q(4,9)-h-2*delta
        assert top*5/3 <= 4-18*delta
        assert 8*top/27+3*v+2*delta <= 2-4*delta
        assert Q(1,3) <= v <= 16*top/81 <= Q(2,3)
    # Pivot signs: a real cancellation mod 25 from two 5-multiples.
    for y in range(1,126):
        assert ((term(5)+term(5*y)).denominator % 5 != 0) == ((1+y*y)%25 == 0)
    # A pair-block can be indispensable; a triangle saturates T/3.
    edges = list(combinations(range(4),2))
    for weights in product(range(3),repeat=6):
        best = 0
        for seq in permutations(range(4)):
            def w(i,j):
                return weights[edges.index(tuple(sorted((seq[i],seq[j]))))]
            score = [min(sum(w(i,j) for j in range(i)),sum(w(i,j) for j in range(i+1,4)))
                     for i in range(4)]
            best = max(best,sum(score),w(0,1)+score[2],score[1]+w(2,3),
                       w(0,1)+w(2,3),w(1,2))
        assert 3*best >= sum(weights)
        if weights == (1,1,0,1,0,0):
            assert best == 1
    # Same terminal record, distinct reduced inputs. Also catch a false
    # numerical comparison if the loose tail estimate is used by itself.
    M = 64
    W = 2*M**16*5**6
    fiber = set()
    for d in (1,5):
        ns = [4,M*d,3*M**4,3*M**8,3*W]
        x = tails(ns)[0]
        assert Q(1,20) <= x <= Q(1,12) and x.denominator == W**2
        assert lcm(W,*ns[:-2]) == 3*W and orbit(x,6)[0] == ns
        fiber.add(x)
    assert len(fiber) == 2 and 2*term(4) > term(3)
    assert Q(729,173) < Q(177147,41336) < Q(24057,5600)
    assert Q(833,2500) < Q(1,3)
    print("C: 16/629, shifted pairs, exponent margins, 729 graphs, two-input fiber")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    hostile_windows()
    block_norms()
    slots()
    mismatch()
    rational_runs()
    triples()
    links()
    archive()
    print("R11-RT-X PASS (finite exact checks only)")
