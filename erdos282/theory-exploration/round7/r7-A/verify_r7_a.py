# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Finite exact checks for R7-A. No dependency on repository code or data."""

from itertools import product
from functools import lru_cache
from math import comb
from fractions import Fraction as F

GRID = 1 << 20

def ceildiv(n, d):
    return -((-n) // d)


def uplog(a, b):
    # Upper enclosure for GRID * log_2(a/b), rounded outward at every step.
    e = a.bit_length() - b.bit_length()
    a <<= max(0, -e)
    b <<= max(0, e)
    if a < b:
        a *= 2
        e -= 1
    assert b <= a < 2*b
    t = 1 << 72
    x = ceildiv(t*a, b)
    for _ in range(GRID.bit_length() - 1):
        x = ceildiv(x*x, t)
        e *= 2
        if x >= 2*t:
            x = ceildiv(x, 2)
            e += 1
    # x >= 1 (units t); propagate possible rounding above 2.
    return e + max(0, (x-1).bit_length() - 72)


def digit(q, k):
    assert not k % 2
    return sum(comb(k, i) for i in range(k//2, k+1, q))*2 - comb(k, k//2)


def threshold(q):
    # Even k only. U[k] upper bounds GRID times pressure in base two.
    u = {}
    costs = [(2, -GRID)]
    for b in range(2, q+1, 2):
        costs.append((3*b, uplog(digit(q,b), 1 << b)))
    for k in range(2, 4*ceildiv(q*q, 3)+1, 2):
        bound = uplog(q*digit(q,k), 1 << k)
        if k >= 4:
            half = k//2
            pair = u[half-half%2] + u[half+half%2]
            bound = min(bound, u[k-2], max(0, min(
                ceildiv(a*u[k-2]+pair+c, a+1) for a,c in costs)))
        u[k] = bound
        if not bound:
            B = (q - 1).bit_length()
            # R7-RT-A M1 fix: 2B bank controller requires 4B+4 <= q; otherwise fallback is q-1.
            return k, k + 1 + (2 * B if 4 * B + 4 <= q else q - 1)
    raise AssertionError(q)

SIGNS = (1,-1)


def root(z, q, n):
    m = q**n
    r = 1
    for _ in range(n.bit_length()):
        r = (r+z*pow(r, -1, m))*pow(2,-1,m) % m
    assert (r*r-z)%m == 0 and r%q == 1
    return r


@lru_cache(None)
def branch(a,q,n,s,x):
    m = q**n
    h = q*pow(2*a,-1,m)*x % m
    c2 = 1-q*pow(a,-1,m)
    return (h + s*root(c2+h*h,q,n))%m


def val(a, word, n, x=0, q=9):
    for s in reversed(word):
        x = branch(a,q,n,s,x)
    return x


def histogram(a,n):
    # Cyclic convolution via base 256**width, carries impossible.
    m = 9**n
    width = (9*n)//8 + 1
    bits = 8*width
    words = [val(a,w,n) for w in product(SIGNS, repeat=n)]
    assert len(set(words)) == 2**n
    mask = (1 << (bits*m)) - 1
    f = 1
    for _ in range(9):
        g = sum(f << (bits*w) for w in words)
        f = (g & mask) + (g >> (bits*m))
    buf = f.to_bytes(width*m,'little')
    h = [int.from_bytes(buf[j:j+width],'little') for j in range(0,len(buf),width)]
    assert sum(h)==2**(9*n) and min(h)>0 and h[1:]==h[:0:-1]
    return h


def sample(a,n,h):
    m = 9**n
    lo = min(h)
    y = h.index(lo)
    fixed = 9
    alternating = 9*val(a, (1,-1)*n, n) % m
    eventual = 9*val(a,(1,),n,-1) % m
    diag = {9*val(a,w,n)%m for w in product(SIGNS,repeat=n-1)}
    assert len(diag)==2**(n-1)
    return (lo, y, h.count(lo), min(h[z] for z in diag),
            h[fixed], h[alternating], h[eventual])


def cut(a,n,y):
    # states are tuples (word, multiplicity), simultaneous permutations quotiented.
    levels = [0]*(n+1)
    degenerate = [0]*n
    d = pow(2*a,-1,9)

    def recurse(state,level,mult):
        levels[level] += mult
        if level == n:
            return F(1)
        r = y - sum(c*val(a,w,n) for w,c in state)
        assert r % 9**level == 0
        j = r//9**level * pow(d,-level,9)*5 % 9
        h = 1+d*sum(c*sum(u*v for u,v in zip(w,w[1:])) for w,c in state)
        if not j and not h%9:
            degenerate[level] += mult
        score = F(0)
        for plus in product(*(range(c+1) for w,c in state)):
            if (sum(plus)-j)%9:
                continue
            nxt, weight = [], 1
            for (w,c),x in zip(state,plus):
                weight *= comb(c,x)
                if x:
                    nxt.append((w+(1,),x))
                if c>x:
                    nxt.append((w+(-1,),c-x))
            assert not (y-sum(c*val(a,w,n) for w,c in nxt))%9**(level+1)
            score += weight*recurse(nxt,level+1,mult*weight)
        return min(F(1),9*score/512)
    cost = recurse([((),9)],0,1)
    return levels,degenerate,cost


def audit_histograms():
    # A, depth-5 statistics, reduced cut fraction at 512/9
    cases = {
        2: ((14832,7065,2,443018,24143114,3349964,865370), F(74303325,4398046511104)),
        5: ((9255,23481,2,18929,83927,32645,55964), F(530489655,35184372088832)),
        8: ((29556,19685,2,1340750,20134838,3707534,12271970), F(102686211,2199023255552)),
        14: ((17604,2648,2,379523,609977,2317367,3182393), F(259874649,8796093022208)),
        23: ((8208,7346,2,1704413,2100503,5968379,4901987), F(117566559,8796093022208))}
    for a,(expected,cost) in cases.items():
        assert (9-a)%3 == 1
        h = histogram(a,5)
        data = sample(a,5,h)
        assert data == expected
        y = data[1]
        levels,zeros,cutoff = cut(a,5,y)
        assert cutoff==cost and cutoff <= F(data[0]*9**5,512**5)
        print("A",a,"N5",data,"path",levels,"E0",zeros,"T",cost)
        for n in range(5,0,-1):
            assert h[y%9**n]==levels[n]
            if n==3 and a in (5,8):
                assert sample(a,n,h)[-1] == {5:92,8:1334}[a]
            m = 9**(n-1)
            sums = [sum(h[i::m]) for i in range(m)]
            assert all(not z%512 for z in sums)
            h = [z//512 for z in sums]
        assert h==[1]


def audit_jets():
    # Raw cube differences. T is a matching of adjacent sites before ell,
    # union {ell}. All complementary sign settings are tested.
    q,n = 9,8
    for a in (2,5,8):
        d = pow(2*a,-1,q**n)
        for w in product(SIGNS,repeat=4):
            h = sum(x*y for x,y in zip(w,w[1:]))
            for x in (-3,-1,1,2,7):
                t = (val(a,w,6,x)-val(a,w,6))//q**4
                assert not (t-d**4*((1+q*d*h)*x +
                            w[-1]*q*d*x*x*pow(2,-1,q*q)))%(q*q)
        values = {}
        for w in product(SIGNS,repeat=n):
            x = val(a,w,n)
            values[w] = (x+q*x**5) % q**n
        for ell in range(n):
            for mask in range(1 << max(0,ell-1)):
                if mask & (mask<<1):
                    continue
                sites = {ell}
                for i in range(ell-1):
                    if mask & (1<<i):
                        sites.update((i,i+1))
                j = ell + 1 + mask.bit_count()
                if j>n:
                    continue
                sums = {}
                for w,x in values.items():
                    rest = tuple(v for i,v in enumerate(w) if i not in sites)
                    for i in sites:
                        x *= w[i]
                    sums[rest] = sums.get(rest,0) + x
                main = (1<<len(sites))*(q*d)**(j-1)
                assert all(not (x-main)%q**j for x in sums.values())
    print("second jets and matching differences through q^8 passed")


def audit_pairs():
    for q in (9,25,49,81):
        B = (q-1).bit_length()
        assert {sum(s*(1<<i) for i,s in enumerate(w))%q
                for w in product(SIGNS,repeat=B)} == set(range(q))
        for z in range(q):
            for tau in SIGNS:
                mid = (z+tau)%q
                for base in range(q):
                    blocked = all((base-o*mid-tau*o)%q==0 for o in SIGNS)
                    if blocked:
                        assert not (z+2*tau)%q
        L = (q.bit_length()-1)//2
        for size in ([L,B] if q>=25 else [L]):
            assert 4*size+4<=q
            for z,need in ((size+1,size+1),(size,size),(size+2,size)):
                assert all(max(min(j,q-j),min((j+2*z)%q,(-j-2*z)%q))>=need
                           for j in range(q))
        h = q//(1<<L)
        weights = [comb(q-2*L,j-L) if L<=j<=q-L else 0 for j in range(q)]
        totals = [sum(weights[(j+i*h)%q] for i in range(1<<L)) for j in range(q)]
        if q==9:
            assert totals == [35,36,28,28,36,35,22,14,22]
        assert min(totals) == {9:14,25:232602,49:1293253143930,
                               81:3131538741167233061050}[q]
        print("q, split pairs, branching",q,L,min(totals))
    print("pair controls passed")


def audit_guards():
    q,m = 9,3
    mod = q**m
    words = list(product(SIGNS, repeat=m))
    for a in (2,5,8):
        u = q*pow(2*a,-1,mod)%mod

        def slope(w,x):
            # Derivative divided by (qd)**length in original coordinates.
            z = 1
            for s in reversed(w):
                y = branch(a,q,m,s,x)
                z = z*(1+u*x*pow(y-u*x,-1,mod))%mod
                x = y
            return z

        g1,g2 = words[1],words[4]
        for v1,v2 in product(words, repeat=2):
            x1,x2 = val(a,v1,m),val(a,v2,m)
            common = None
            for l1,l2 in product(words, repeat=2):
                full = slope(g1+l1+v1+g2+l2+v2,0)
                parts = slope(g1+l1,x1)*slope(g2+l2,x2)%mod
                factor = full*pow(parts,-1,mod)%mod
                if common is None:
                    common = factor
                assert common==factor

        for w,v in product(words,repeat=2):
            if w==v:
                continue
            h = next(i for i in range(m) if not w[-i-1]==v[-i-1])
            def ratio(x):
                return slope(g1+w,x)*pow(slope(g1+v,x),-1,mod)%mod
            for x in (1,3,9):
                expected = min(mod, q**(h+1)*x)
                diff = (ratio(x)-ratio(0))%mod
                if expected==mod:
                    assert not diff
                else:
                    assert not diff%expected and (diff//expected)%3
    print("two guarded comparisons and slope valuation passed")


def audit_flat():
    # Literal history outputs, not floating multipliers. Build a tuple of
    # 9 histories and check simultaneous cancellation on every input residue.
    a,q,m = 5,9,3
    mod = q**m
    d = pow(2*a,-1,mod)
    plus = (1,)
    cycle = (1,-1)
    def deriv(s,x):
        h = q*d*x % mod
        y = branch(a,q,m,s,x)
        return (1+h*pow(y-h,-1,mod)) % mod
    star = val(a,cycle*m,m)
    assert val(a,cycle,m,star)==star
    mu = deriv(-1,star)*deriv(1,branch(a,q,m,-1,star))%mod
    ratio = mu*pow(deriv(1,1),-2,mod)%mod
    assert not (ratio-1+4*q*d)%(q*q)
    index = {pow(ratio,i,mod):i for i in range(q**(m-1))}
    assert set(index)==set(range(1,mod,q))
    j = index[1-q+mod]
    N = 2*(m+j)+m
    w = cycle*m+plus*(N-2*m)
    v = cycle*(m+j)+plus*m
    assert len(w)==len(v)==N
    # The long common inner plus word can be shortened for evaluation by
    # taking the divided difference of the outer word at 1, modulo q**m.
    def coeff(r):
        z = 1
        acc = 1
        for s in reversed(cycle*r):
            acc = acc*deriv(s,z)%mod
            z = branch(a,q,m,s,z)
        return acc*pow(deriv(1,1),N-2*r-m,mod)%mod
    assert not ((q-1)*coeff(m)+coeff(m+j))%mod
    for x in range(mod):
        inner = (val(a,plus*m,2*m,x)-val(a,plus*m,2*m))//q**m
        assert not (((q-1)*coeff(m)+coeff(m+j))*inner)%mod
    for x in (0,1,-1,2):
        s = (q-1)*val(a,w,N+m,x)+val(a,v,N+m,x)
        if x==0:
            base=s
        assert not (s-base)%q**(N+m)
    print("flat history: q=9 A=5 m=3 exponent",j,"prefix",N)


def audit_constants():
    # Arithmetic slack in the large-q argument, not a test of the limit.
    assert 3**2 > 2**3
    assert 21*F(8,3)/48 > F(9,8)
    assert (F(3,256)-F(1,90))*16384 >= 8
    assert 2**(16384//8-14) >= 16384**2
    gap = F(99,100)*(F(1,2)+F(1,90))-F(1,2)
    assert gap == F(6,1000)
    assert gap - F(5,1000) - F(3,20000) >= F(8,10000)
    assert 2**11*F(8,10000)/3 > F(1,2)
    assert 16*(1<<15) == 1<<19
    for k0,b in ((400,25),(10000,834)):
        rate = F(1)
        for i in range(1,16):
            k = k0<<i
            rate *= 1 + F(k,k+12*b)
            assert rate == F(k+6*b,k0+6*b)
    print("pressure slack and telescoping passed")


if __name__ == "__main__":
    # Non-Fan–Liao structural primes: min(2*B, q-1) understated arities by 2, 4, 6, 8, 12.
    assert tuple(threshold(q) for q in (11, 13, 17, 19, 23)) == (
        (72, 83), (94, 107), (142, 159), (166, 185), (220, 243))
    audit_constants()
    audit_histograms()
    audit_jets()
    audit_pairs()
    audit_guards()
    audit_flat()
    for q,k in ((9,52),(25,248),(49,630),(81,1220),(121,2032),(169,3078)):
        res = threshold(q)
        assert res[0]==k
        print("q, zero-pressure index, sufficient arity",q,*res)
