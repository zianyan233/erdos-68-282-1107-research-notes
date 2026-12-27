# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


"""Independent finite checks for R99-X. No local imports."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, isqrt, lcm


def valuation(n, p):
    i = 0
    while n % p == 0:
        n //= p
        i += 1
    return i


def primes(n):
    p = 2
    while p * p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n != 1:
        yield n


def divs(n):
    for d in range(1, isqrt(n)+1):
        if n % d == 0:
            yield d
            if d*d < n:
                yield n//d


def inverse_forward():
    total = 0
    for den in range(1, 55):
        for num in range(1, 5):
            if gcd(num, den) != 1:
                continue
            tail = Q(num, den)
            expected = {n for n in range(1, 121)
                        if (tail+Q(1,n*n)).denominator <= 400}
            got = set()
            for G in divs(den):
                c = den//G
                for d in divs(G):
                    if gcd(c,d)>1:
                        continue
                    k = den//d
                    b0 = 1
                    for p in primes(k):
                        b0 *= p**(valuation(k,p)%2)
                    residues = [u for u in range(c) if (num*b0*u*u+d)%c == 0]
                    assert len(residues) <= 4 * (2**len(list(primes(c))))
                    for s in range(1,isqrt(400//(G*b0))+1):
                        if s%c in residues:
                            n = isqrt(k*b0)*s
                            assert n*n == k*b0*s*s
                            assert (tail+Q(1,n*n)).denominator <= 400
                            if n <= 120:
                                got.add(n)
            assert expected == got
            total += len(got)
    print("inverse-vs-forward hits", total)


pairs = [(0,1,2), (0,2,1), (1,2,0)]


def triple(r, stats):
    L = lcm(*r)
    E = [L//x for x in r]
    C = sum(x*x for x in E)
    B = sum(Q(1,x*x) for x in r).denominator
    assert B == L*L//gcd(L*L,C)
    H2, D, S = [], [], []
    for i,j,k in pairs:
        g = gcd(r[i],r[j])
        s,w = r[i]//g,r[j]//g
        S.append(s)
        D.append(gcd(g*g,s*s+w*w))
        H2.append((Q(1,r[i]**2)+Q(1,r[j]**2)).denominator)
        assert H2[-1]*D[-1] == (g*s*w)**2
    assert (B*(r[0]*r[1]*r[2])**2) % (H2[0]*H2[1]*H2[2]) == 0
    alpha = 1
    beta = [1]*3
    gamma2 = [1]*3
    for p in primes(L):
        v = [valuation(x,p) for x in r]
        a,e,c = sorted(v)
        t2 = valuation(B,p)
        assert 0 <= t2 <= 2*c
        assert e == c or t2 == 2*c
        common = max(0,2*a-t2)
        paid = common
        alpha *= p**((common+1)//2)
        stats["half-common"] += common % 2
        for ix,(i,j,k) in enumerate(pairs):
            if v[i] == v[j] == c and v[k] < c:
                q = max(0,2*c-max(2*a,t2))
                gamma2[ix] *= p**q
                beta[ix] *= p**((q+1)//2)
                paid += q
                stats["half-pair"] += q % 2
        assert paid == 2*c-t2
    assert gcd(*r)%alpha == C%alpha == 0
    assert (L//alpha)**2 <= B*gamma2[0]*gamma2[1]*gamma2[2]
    assert S[1] % beta[0] == S[2] % beta[0] == 0
    assert all(D[i] % gamma2[i] == 0 for i in range(3))
    for ix,(i,j,k) in enumerate(pairs):
        z = beta[ix]
        G = L//(alpha*z)
        assert L == G*alpha*z
        assert E[k] % z == 0
        assert G%E[i] == G%E[j] == G%(E[k]//z) == 0
        assert (E[i]**2 + E[j]**2) % gamma2[ix] == 0
        assert (E[i]**2 + E[j]**2) % z == 0
        assert G*G*gamma2[ix] <= B*gamma2[0]*gamma2[1]*gamma2[2]
    stats["triple"] += 1
    stats["multiple-pair"] += sum(z>1 for z in beta) > 1
    stats["common-and-pair"] += alpha>1 and max(beta)>1


def check_triples():
    stats = Counter()
    for r in combinations(range(1,46),3):
        triple(r,stats)
    for u,v,w,t in product((2,5,13,17,25,29,37,41),(1,5,13,17),(1,2,13,29),(2,3,7)):
        r = tuple(sorted((u*v*t,u*w*t,v*w*t)))
        if len(set(r)) == 3:
            triple(r,stats)
    print("triple checks", dict(stats))
    assert min(stats.values())>0


def potential():
    count = 0
    F = lambda e: min(3*e,e)
    for x,y,u in product(range(1,20),range(1,41),range(1,41)):
        if 2*u < 3*x or y < x:
            continue
        for v in range(u,x+y+1):
            assert 3*max(y-v,0) <= F(2*u-v)-F(2*x-y)
            count += 1
    print("potential lattice cases", count)
    z,y = Q(4,9), Q(2,3)
    assert (2+12*z+2*y)/9 == (2+2*z)/3 == Q(26,27)
    b = 2*z
    T = Q(26,27)
    assert T == b+2*(1-T)
    assert 3*T == 3*b+2*(1+z+y+b-3*T)
    print("relaxed envelope intersection", T)


def two_root():
    Y = 40
    count = 0
    for g,s,w in product(range(2*Y,41*Y//20+1),range(Y,21*Y//20+1),range(9*Y**2//5,19*Y**2//10+1)):
        if gcd(s,w) != 1:
            continue
        M,N = g*s,g*w
        x = Q(1,M*M)+Q(1,N*N)
        assert N*N > M**3 and x < Q(1,(M-1)**2)
        assert x.denominator <= M**4 and N <= 4*Y**3
        count += 1
    print("length-two ordinary family", count)


if __name__ == "__main__":
    inverse_forward()
    check_triples()
    potential()
    two_root()
