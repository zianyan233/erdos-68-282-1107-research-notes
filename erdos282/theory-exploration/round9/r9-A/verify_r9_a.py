# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""R9-A: independent integer certificates; python3 -B verify_r9_a.py."""
from array import array
from concurrent.futures import ThreadPoolExecutor
import subprocess
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import comb
import sys


def atoms(A, m, past=()):
    # past is innermost first; compute one more time at full pre-division precision.
    M = 9**(m+len(past))
    u, half = 9*pow(2*A, -1, M), (M+1)//2

    def branches(x):
        z = u*x % M
        a = (1+z*z) % M
        r = 1
        while (r*r-a) % M:
            r = (r+a*pow(r, -1, M))*half % M
        assert r % 9 == 1
        return ((z-r) % M, (z+r) % M)

    v = [0]
    for _ in range(m):
        v = [s for x in v for s in branches(x)]
    for sign in past:
        v = [branches(x)[(1+sign)//2] for x in v]
    d = 9**len(past)
    assert all((x-v[0]) % d == 0 for x in v)
    v = [(x-v[0])//d % (9**m) for x in v]
    assert len(set(v)) == 2**m
    return v



def tagged6(A, w):
    # Z/(2M) = Z/M x Z/2, second coordinate plus-bit at site 3.
    M = 9**6
    v = atoms(A, 6, w)
    pos = [32*(x+M*((x ^ (i>>2)) & 1)) for i,x in enumerate(v)]
    top = 64*M
    mask = (1<<top)-1
    p = 1
    out = {}
    for r in range(1,8):
        assert comb(r,r//2)**6 < 2**32
        h = sum(p << x for x in pos)
        p = (h & mask) + (h >> top)
        del h
        if r not in (3,4,5,6,7):
            continue
        a = array('I')
        assert a.itemsize == 4
        a.frombytes(p.to_bytes(top//8, 'little'))
        if sys.byteorder == 'big':
            a.byteswap()
        assert sum(a) == 1 << (6*r)
        # Distances 2M/9 preserve parity; exactly nine high lifts.
        L = 2*M//9
        z = M*sum(x*x for x in a)-(M//9)*sum(sum(a[i::L])**2 for i in range(L))
        out[2*r] = F(z*(1 if r<=4 else 2), 1 << (12*r))
        del a
    return out

def grid(A, m, past, orders):
    # r-fold sums binned by the two initial plus counts.
    # The four lists are indexed by (s_1,s_2) in binary order.
    atoms0 = atoms(A, m, past)
    n = 9**(m-2)
    top = 32*n
    mask = (1<<top)-1
    blocks = []
    for i in range(4):
        ref = atoms0[i]
        group = [(z-ref) % (81*n) for z in atoms0[i::4]]
        assert all(x % 81 == 0 for x in group)
        blocks.append([32*(x//81) for x in group])
    # Must account for rectangle discrepancy of the four centers!
    offset = (atoms0[3]+atoms0[0]-atoms0[1]-atoms0[2]) % (81*n)
    assert offset % 81 == 0
    blocks[3] = [(z+32*(offset//81)) % top for z in blocks[3]]
    src = {(0,0):1}
    assert max(orders)<=8 and comb(max(orders),max(orders)//2)**m < 2**32
    out = {}
    for r in range(1,max(orders)+1):
        dst = {}
        total = e = 0
        for x in range(r+1):
            for y in range(r+1):
                z = 0
                for i,g in enumerate(blocks):
                    a = src.get((x-(i&1),y-(i>>1)))
                    if a:
                        z += sum(a << b for b in g)
                p = (z & mask)+(z >> top)
                if r < max(orders):
                    dst[x,y] = p
                if r in orders:
                    vec = array("I")
                    assert vec.itemsize == 4
                    vec.frombytes(p.to_bytes(top//8,'little'))
                    if sys.byteorder == 'big':
                        vec.byteswap()
                    total += sum(vec)
                    e += 9*sum(v*v for v in vec)-sum(sum(col)**2 for col in zip(*(iter(vec[j:j+n//9]) for j in range(0,n,n//9))))
        if r in orders:
            assert total == 2**(r*m)
            out[2*r] = F(e*9**(m-1), 1 << (2*r*m))
        src = dst
    return out

def root():
    m = 7
    v = atoms(5, m)
    # Independent four-multiset enumeration; retain multiplicity 4! / prod n_i!.
    M = 9**m
    c = array("I", [0])*M
    for a,b,d,f in combinations_with_replacement(v, 4):
        if a == f:
            z = 1
        elif a == d or b == f:
            z = 4
        elif a == b and d == f:
            z = 6
        elif a == b or b == d or d == f:
            z = 12
        else:
            z = 24
        c[(a+b+d+f) % M] += z
    expected = [70,4900,343000,17452960,765019360,28185060400,931811134240]
    rounded = [246094,605621,1490396,2666117,4108518,5321502,6185085]
    for j in range(m,0,-1):
        assert sum(c) == 1 << (4*j)
        z = sum(x*x for x in c)
        assert z == expected[j-1]
        num = M*z
        den = 1 << (8*j)
        assert (2*num*100000+den)//(2*den) == rounded[j-1]
        print("root", j, "matches", z, "E8", F(num,den))
        M //= 9
        if j > 1:
            sums = [sum(c[i::M]) for i in range(M)]
            assert not any(x % 16 for x in sums)
            c = [x//16 for x in sums]


def witness():
    # One output with its reflection; 5+4 maximum and the 5+5 zero test.
    for m in range(1,6):
        M = 9**m
        w = (1,)*5
        v = atoms(5,m,w)
        rev = atoms(5,m,(-1,)*5)
        assert all((x+y-rev[-1]) % M == 0 for x,y in zip(v,reversed(rev)))
        mask = (1 << (64*M))-1
        p = 1
        for r in range(1,10):
            h = sum(p << (64*(x if r <= 5 else (-x) % M)) for x in v)
            p = (h & mask)+(h >> (64*M))
            if r in (5,9):
                vec = array("Q")
                assert vec.itemsize == 8
                vec.frombytes(p.to_bytes(8*M,"little"))
                if sys.byteorder == 'big':
                    vec.byteswap()
                assert sum(vec) == 1 << (m*r)
                if r == 5:
                    match = sum(x*x for x in vec)
                else:
                    peak = max(vec)
                    assert 2**m*peak >= match
                    assert (peak, match) == (
                        (126, 252), (15876, 63504), (1512396, 11517408),
                        (112957276, 1645608816), (7126928296, 202117184632)
                    )[m-1]
                    if m <= 2:
                        assert peak == 126**m
                    print("5+4 at +++++", m, "max9", peak, "matches10", match)


def ceil(x):
    return -(-x.numerator//x.denominator)


def task(label):
    if label < 32:
        past = (1,) + tuple(1 if (label>>i)&1 else -1 for i in range(5))
        vals = grid(5,8,past,(3,4,5))
        return [ceil(10**6*vals[k]) for k in (6,8,10)]
    A = 2+3*(label-32)
    best = [0]*5
    for tail in product((1,-1),repeat=3):
        vals = tagged6(A,(1,)+tail)
        best = [max(x,ceil(10**6*vals[k])) for x,k in zip(best,(6,8,10,12,14))]
    return best


def child(i):
    data = subprocess.check_output([sys.executable, "-B", __file__, "--case", str(i)])
    return list(map(int,data.split()))


def certify():
    assert __debug__
    root()
    witness()
    print("Checking 32 depth-eight and 216 tagged depth-six systems",flush=True)
    # No temporary files. One job per interpreter; set workers to 1 for low memory.
    with ThreadPoolExecutor(max_workers=4) as pool:
        rows = []
        for i,row in enumerate(pool.map(child,range(32+27))):
            assert len(row) == (3 if i < 32 else 5)
            rows.append(row)
            if i % 8 == 7:
                print("completed",i+1,flush=True)
    S = [max(c) for c in zip(*rows[32:])]
    D = [max(c) for c in zip(*rows[:32])]
    assert S == [20782351, 2338827, 703480, 130482, 28120]
    assert D == [26176126, 712112, 26295]
    print("ceilings x10^6: tagged6",S,"depth8",D)
    def rates(d, bounds, nums):
        lambdas = {}
        for j,(z,r) in enumerate(zip(bounds,nums),3):
            l = F(r,1000)
            assert F(z,10**6) < (l-1)*l**(d-1)
            lambdas[2*j] = l
        return lambdas
    g = rates(6,S,(1884,1415,1241,1087,1025))
    a = rates(8,D,(1690,1200,1023))
    rho16 = g[6]*g[8]**2*g[14]**17/9
    rho12 = a[8]*a[6]**2*a[10]**23/9
    for name,z in [("16",rho16),("15 product",rho16*g[14]**18),("12",rho12)]:
        assert ceil(z*10**6) == {"16": 637760, "15 product": 994688, "12": 642469}[name]
        assert z < 1
        print(name,"ceil x10^6",ceil(z*10**6))
    for r,c in ((g,1326),(a,1109)):
        assert r[8]*r[10] < F(c,1000)**2
    assert F(1028,1000)**25 < 2
    for b, rate in ((6, g[6]), (8, a[8])):
        assert 9/rate < 2**b
    assert F(28,1000)*F(1028,1000)**7 < F(35,1000)
    assert a[8]**30 * a[10]/2 > 1
    assert (1884 * 100)**100 < 2000**100 * 99**99
    print("PASS [EXACT COMPUTATION]")


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--case":
        print(*task(int(sys.argv[2])))
    else:
        certify()
