# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Track B. Run python3 -B verify_track_b.py with assertions enabled.
No file I/O. All tests use integers/Fractions; decimal summaries are not tests.
"""
from fractions import Fraction as Q
from math import comb, gcd, log
from time import monotonic

X = 100_000
A = (8, 11, 16, 13, 16, 11, 8, 13)
ROWS = tuple(zip(A, A[1:] + A[:1]))
P = (2, 11, 13)


def poly(c, x):
    y = 0
    for a in reversed(c):
        y = y*x + a
    return y


def derivative(c):
    return tuple(i*a for i, a in enumerate(c) if i)


def precision(p):
    m, k = 1, 0
    while m <= 2*X:
        m *= p
        k += 1
    return k


def center(x, q):
    return (x+q//2) % q - q//2


def life(c, M, x, n):
    """Number of successful steps, capped at n. M^n suffices."""
    q = M**n
    x %= q
    for j in range(n):
        z = poly(c, x) % q
        if z % M:
            return j
        x, q = z//M, q//M
    return n


def toy(name, c, M, p, expected):
    # Generate the tree at one prime, then impose all the other primes.
    L = precision(p)
    R = [0]
    roots = [x for x in range(p) if poly(c, x) % p == 0]
    assert gcd(M//p, p) == 1 and M % p == 0
    assert all(poly(derivative(c), x) % p for x in roots)
    m = 1
    for j in range(1, L+1):
        q = m*p
        factors = [pow(M//p, -1, p**i) for i in range(j-1, 0, -1)]
        def passes(x):
            mod = q
            for inv in factors:
                z = poly(c, x) % mod
                if z % p:
                    return False
                mod //= p
                x = (z//p)*inv % mod
            return x % p in roots
        R = [x+i*m for x in R for i in range(p) if passes(x+i*m)]
        m = q
        assert len(R) == len(roots)**j
    if name == 'f1':
        # Also reproduce the preliminary depth-12 test, independently of
        # the branch count proof, by ordinary digit extension.
        r, mod = R, m
        for k in range(L+1,13):
            r = [x+i*mod for x in r for i in range(5) if life(c,M,x+i*mod,k)==k]
            mod *= 5
            assert len(r) == 2**k
        assert len(r)==4096 and min(abs(center(x,mod)) for x in r)==41017
    loc = [center(x, m) for x in R if abs(center(x, m)) <= X]
    lengths = {x: life(c, M, x, 64) for x in loc}
    survivors = sorted(x for x, j in lengths.items() if j == 64)
    assert survivors == expected, (name, survivors)
    assert all(poly(c, x) % M == 0 and poly(c, x)//M in expected for x in expected)
    dead = [(j, x) for x, j in lengths.items() if j < 64]
    longest = max(j for j, x in dead)
    print(name, 'roots', roots, 'L/tree/local', L, len(R), len(loc),
          'global L,L+2,64', [sum(j >= k for j in lengths.values()) for k in (L,L+2,64)],
          'last success', longest, min(x for j, x in dead if j == longest),
          'closed', survivors, 'scale~', round(X**log(len(roots),p), 3))


def return_map():
    U, C = [0, 1], 1
    for a, c in ROWS:
        V = U.copy()
        V[0] += c*C
        out = [0]*(len(U)+len(V)-1)
        for i, u in enumerate(U):
            for j, v in enumerate(V):
                out[i+j] += u*v
        U, C = out, a*C*C
    assert (len(U), U[-1], C) == (257, 1, 2**550*11**68*13**17)
    for x in (-11, -3, 0, 1, 17, 3533):
        z = Q(x)
        for a, c in ROWS:
            z = z*(z+c)/a
        assert z == Q(poly(U, x), C)
    b = 3533
    for i, d in enumerate((443, 142285, 13918309808)):
        a, c = ROWS[i]
        assert b+c == a*d
        b *= d
    assert b % (13*2288) == 0
    print('F degree 256 denominator 2^550 11^68 13^17; witness b3', b)


def odd_blocks(p):
    starts = (0,2,6) if p == 11 else (0,4)
    data = {}
    for s in starts:
        e = (A+A).index(p, s)
        def block(x):
            mod = p*p
            d, h = 1, 0
            for a, c in (ROWS*2)[s:e+1]:
                u = 1 if a == p else pow(a,-1,mod)
                h = ((2*x+c)*h+2*d*d)*u % p
                d = (2*x+c)*d*u % p
                y = x*(x+c)*u % mod
                if a == p:
                    return x % p, y, d, h
                x = y
        trap, regular, singular = [], [], {}
        for x in range(p):
            z, y, d, h = block(x)
            if y % p:
                continue
            if not z:
                assert all(block(x+i*p)[1] == 0 for i in range(p))
                trap.append(x)
            elif d:
                regular.append((x,d,h))
            else:
                singular[x] = sorted({block(x+i*p)[1]//p for i in range(p)})
        assert singular == ({10:[7]} if (p,s)==(11,6) else {})
        data[s] = trap, regular, singular
        print('block', p, s, trap, regular, singular)
    if p == 11:
        assert 7 in data[2][0]
        assert [(len(t)+len(z),len(r)) for t,r,z in data.values()] == [(1,2),(4,2),(5,4)]
        u = Q(4*p+2*5,p*p-8)
        assert (1+2*u)/p == Q(221,1243)
    else:
        assert data == {0:([0,2,5,10],[(4,12,6),(11,1,6)],{}),
                        4:([0,2,5,10],[(6,2,8),(9,11,8)],{})}
        assert Q(4,p-2) == Q(4,11)
    return data


def pair(x,s):
    # Return (odd phase -> next odd phase) at safely redundant precision.
    a,b,c = (A+A)[s:s+3]
    u = x*(x+b)*pow(a,-1,2**24) % 2**24
    y = u*(u+c)
    return None if y % b else y//b


def dyadic():
    for s in (1,3,5,7):
        b = A[(s+1)%8]
        assert [x for x in range(1,b//2,2) if pair(x,s) is not None] == [1,b//2-1]
    # Three pairs lose at most 4+4+3 bits; need three more.
    for s, v, prob in ((1,3,Q(1,2)),(3,2,Q(1,4))):
        cnt = [0]*8
        for x in range(2**v,2**14,2**(v+1)):
            for j in range(s,7,2):
                x = pair(x,j)
                assert x is not None
            assert x % 2 == 0
            cnt[x%8] += 1
        assert Q(cnt[0],sum(cnt)) == prob
        print('phase 7 histogram',s,v,cnt)
    assert all(pair(pair(x,1),3) is None for x in range(4,2**12,8))
    u = Q(0)
    for s in (7,5,3,1):
        u = Q(1,8)+u/2 if s>=5 else Q(3,32)+u/4
    assert u/(1-Q(1,64))/4 == Q(11,336)


def unit_trees():
    # Lift 11-adic regular blocks (omit the provably dead critical digit).
    # For 2, start with x=13 mod 16, track pairs between odd phases.
    for p, start, step, depth in ((11,0,1,7),(2,13,16,8)):
        R, m = [start], step
        for k in range(1,depth+1):
            s = (0 if k==1 else 2 if k%2==0 else 6) if p==11 else (2*k-1)%8
            mult = 11 if p==11 else A[(s+1)%8]//2
            q = m*mult
            def passes(x):
                if p==2:
                    y = x*(x+11)//8
                    for j in range(k):
                        y = pair(y,(2*j+1)%8)
                        if y is None or not y%2:
                            return False
                        # pair() uses modular representatives; 24 bits per
                        # call suffice here by the odd-branch precision gain.
                    return True
                mod = q
                for j in range(k):
                    h = 0 if j==0 else 2 if j%2 else 6
                    if y0 := x%11:
                        if y0 not in {0:(2,9),2:(4,5),6:(1,3,6,8)}[h]:
                            return False
                    else:
                        return False
                    for a,c in (ROWS*2)[h:(A+A).index(11,h)+1]:
                        if a==11:
                            assert x%11 and (x+c)%11==0
                            mod //= 11
                            x = x*((x+c)//11)%mod
                        else:
                            x = x*(x+c)*pow(a,-1,mod)%mod
                return True
            count = len(R)*(4 if p==11 and s==6 else 2)
            R = [x+m*i for x in R for i in range(mult) if passes(x+m*i)]
            assert len(R)==count
            m = q
        print('unit p,blocks,modulus,count',p,depth,m,len(R))


def tree13():
    L = precision(13)
    R, m, safe = [0], 1, 0
    for k in range(1,L+3):
        q = m*13
        steps = [(c, None if a==13 else pow(a,-1,q)) for a,c in (ROWS*k)[:4*(k-1)]]
        def last(x):
            mod = q
            for c, inv in steps:
                if inv is None:
                    assert x % 13 and (x+c) % 13 == 0
                    x = x*((x+c)//13)
                    mod //= 13
                else:
                    x = x*(x+c)*inv
                x %= mod
            return x % 13
        roots = (4,11) if k%2 else (6,9)
        children = [(x+i*m,last(x+i*m)) for x in R for i in range(13)]
        safe = 13*safe+sum(y in (0,2,5,10) for _,y in children)
        R = [x for x,y in children if y in roots]
        m = q
        assert len(R)==2**k and safe*11 == 4*(q-2**k)
        print('13 depth/raw/unit/window',k,safe+len(R),len(R),
              sum((X-x)//q-((-X-1-x)//q) for x in R))


def raw_window():
    # One row consumes v_p(a) digits. A phase-zero trap at all primes
    # certifies all future iterates; never assume a long prefix suffices.
    N = 12
    def prepare(p):
        q = p**({2:14,11:2,13:2}[p]*N+8)
        seq = []
        for a,c in ROWS*N:
            loss = gcd(q,a)
            q //= loss
            seq.append((c,loss,pow(a//loss,-1,q),q))
        return seq
    tables = {p:prepare(p) for p in P}
    def probe(x,p):
        trap = 128 if p==2 else p
        if not x % trap:
            return N,0,0
        first = 0 if x%p==0 else N
        for i,(c,loss,inv,q) in enumerate(tables[p],1):
            z = x*(x+c)
            if z % loss:
                return (i-1)//8,min(first,(i-1)//8),None
            x = (z//loss)*inv % q
            if x%p == 0:
                first = min(first,(i-1)//8)
            if i%8==0 and x%trap==0:
                return N,first,i//8
        return N,first,None
    H = [0]*(N+1)
    units = [0]*(N+1)
    good = []
    first_units = []
    for b in range(-X,X+1):
        states = []
        for p in P:
            states.append(probe(b,p))
            if states[-1][0]==0:
                break
        life0 = min(z[0] for z in states)
        H[life0] += 1
        units[min(z[1] for z in states)] += 1
        if all(z[1] for z in states):
            first_units.append(b)
        if life0 == N:
            assert all(z[2] is not None for z in states), (b,states)
            good.append((b,max(z[2] for z in states)))
    assert [b for b,j in good if -11<=b<=0] == [-11,0]
    assert (3533 in dict(good)) and not units[N]
    assert H == [199161,414,2]+[0]*9+[424]
    assert first_units == [-94499] and units[1] == 1
    print('F raw exact lifetimes 0..11, certified',H)
    print('F unit exact lifetimes 0..11, residual',units)
    print('F escapes',len(good)-2,'positive',sum(b>0 for b,_ in good),
          'last trap',max(j for _,j in good))


def moment(p,r,a):
    return Q(p*p*sum(comb(2*r,i+r)*comb(2*r,j+r)
                     for i in range(-r,r+1) for j in range(-r,r+1)
                     if (p*i+a*j)%(p*p)==0),16**r)


def ln_bounds(x):
    # Exact bounds using log x = 2 atanh((x-1)/(x+1)), x >= 1.
    z = (x-1)/(x+1)
    assert 0 <= z < 1
    t = z
    lo = Q(0)
    for i in range(100):
        lo += 2*t/(2*i+1)
        t *= z*z
    return lo, lo+2*t/(201*(1-z*z))


def constants():
    assert Q(11,336)*Q(221,1243)*Q(4,11) == Q(221,104412)
    for p,r,a in [(3,1,1),(5,5,4),(13,33,2)]:
        B = moment(p,r,a)
        # Independent exact convolution of r samples of {0,p,a,a+p}.
        vec = [1]+[0]*(p*p-1)
        for _ in range(r):
            vec = [sum(vec[(i-j)%(p*p)] for j in (0,p,a,a+p)) for i in range(p*p)]
        assert Q(p*p*sum(z*z for z in vec),16**r)==B
        old = Q(p*sum(comb(2*r,r+i) for i in range(-r,r+1) if i%p==0),4**r)
        assert B < 4 and (B<old*old if p>3 else B==old*old)
        target = {3: Q(614088,10**6),5: Q(424980,10**6),13: Q(2696026,10**7)}[p]
        assert ln_bounds(Q(2))[1] - target*ln_bounds(Q(p))[0] < (
            (1-target)*ln_bounds(4/B)[0]/(12*r))
        delta = log(4/float(B))/(12*r*log(p))
        print('pair moment',p,r,a,B,'delta,gamma ~',delta,(log(2,p)-delta)/(1-delta))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Do not use -O')
    start = monotonic()
    toy('f1',(1,0,1),5,5,[])
    toy('f2',(0,1,1),3,3,[-3,-1,0,2])
    toy('cubic',(0,-1,0,1),5,5,[-1,0,1])
    toy('flat',(0,1,0,-2,1),7,7,[0,1])
    toy('composite',(0,1,1),15,5,[-15,-1,0,14])
    toy('near',(0,-1,1),6,3,[-6,-2,0,1,3,7])
    toy('composite-3',(0,1,1),15,3,[-15,-1,0,14])
    for c,p,roots,kap in [((1,0,1),5,(2,3),3),((0,1,1),3,(0,2),1),
                          ((0,1,0,-2,1),7,(0,1),0)]:
        d = derivative(c)
        assert all((-poly(derivative(d),x)*pow(poly(d,x),-2,p))%p==kap for x in roots)
    assert all(x*(x-1)%2==0 for x in range(2))
    assert all(life((0,-1,1),2,x,10)==10 for x in range(2**10))
    assert all(life((0,-1,1),2,x,8)==8 for x in range(-2,4))
    assert [x*(x-1)//2 for x in range(-2,4)] == [3,1,0,0,1,3]
    print('triangular escapes',2*X+1-6)
    return_map()
    odd_blocks(11)
    odd_blocks(13)
    dyadic()
    unit_trees()
    tree13()
    raw_window()
    constants()
    print('PASS seconds',round(monotonic()-start,3))
