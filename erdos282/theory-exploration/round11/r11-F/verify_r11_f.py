# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Finite controls for R11-F. No files, subprocesses or floating arithmetic."""
from fractions import Fraction as Q
from math import gcd, isqrt, lcm, prod

H = (60, 107, 176, 157, 64, 59, 32, 37)
CUTS = {3: (1, [2]), 5: (1, [1, 3]), 11: (3, [4, 5, 6, 7, 8, 9]),
        37: (0, [1, 3]), 59: (6, [4, 18]), 107: (2, [16, 41, 65, 78, 86, 99]),
        157: (4, [25, 73])}
SIMPLE = (11, 37, 59, 107, 157)
CRIT = {3: (5, [1, 2, 3, 4, 5, 6]), 5: (18, [3, 4, 5])}
TWO = {1: [1, 15], 3: [9, 55], 5: [11, 21], 7: [1, 3]}


def row(i):
    return H[i % 8], H[(i + 1) % 8]


def unit_step(i, x, mod):
    a, r = row(i)
    return x * (x + r) * pow(a, -1, mod) % mod


def lap(x, p, digits):
    # One lap from the p-cut, losing one p-digit at the last row.
    start = CUTS[p][0]
    mod = p ** (digits + 1)
    hits = []
    for i in range(start, start + 8):
        a, r = row(i)
        assert x % p
        if (2*x + r) % p == 0:
            hits.append(i % 8)
        if a % p:
            x = unit_step(i, x, mod)
        else:
            assert (x + r) % p == 0
            x = x * ((x + r)//p) * pow(a//p, -1, mod//p) % (mod//p)
    return x, hits


def local_tables():
    for i in range(8):
        a, r = row(i)
        assert gcd(a, r) == 1 and (a+r) % 2 and 0 < r < 2*a
    for p, (start, roots) in CUTS.items():
        good = []
        for v in range(1, p):
            x = v
            for i in range(start, start+7):
                x = unit_step(i, x, p)
            if x and (x + row(start+7)[1]) % p == 0:
                good.append(v)
        assert good == roots
        for v in roots:
            if p in CRIT:
                for k in range(p*p):
                    assert lap(v + k*p, p, 2) == CRIT[p]
            else:
                assert lap(v, p, 1)[1] == []
                assert sorted(lap(v + k*p, p, 1)[0] for k in range(p)) == list(range(p))
    for i in TWO:
        m, r = row(i)
        d = r & -r
        t = row(i+1)[1]
        assert [x for x in range(1, d, 2)
                if (x*(x+r)-m*(r-t)) % (2*d) == 0] == TWO[i]
    assert prod((H[(i+1) % 8] & -H[(i+1) % 8])//2 for i in TWO) == 2**13


def simple_disk(p, length):
    # Repeated first branch at previous cut and length further cuts.
    v = CUTS[p][1][0]
    x = v
    for k in range(1, length+1):
        mod = p**k
        options = [x + u*mod for u in range(p)
                   if lap(x + u*mod, p, k)[0] == x]
        assert len(options) == 1
        x = options[0]
    mod = p**(length+1)
    start = CUTS[p][0]
    for i in range(start, start + (1-start) % 8):
        x = unit_step(i, x, mod)
    # Independently run from phase 1 to successive future cuts.
    z, m = x, mod
    for h in range(1, 8*length+1):
        a, r = row(h)
        assert z % p and (2*z+r) % p
        if a % p:
            z = unit_step(h, z, m)
        else:
            assert (z+r) % p == 0
            m //= p
            z = z*((z+r)//p)*pow(a//p, -1, m) % m
            assert z % p == v
    assert m == p
    return x, mod


def pair_image(i, x, modulus):
    m, r = row(i)
    t = row(i+1)[1]
    d = r & -r
    y = unit_step(i, x, modulus*d)
    assert (y+t) % d == 0
    return y*((y+t)//d)*pow(r//d, -1, modulus) % modulus


def two_disk(length):
    y, mod = 1, 2
    for i in (7, 5, 3, 1)*length:
        r = row(i)[1]
        d = r & -r
        x, e = TWO[i][0], 2
        while e < mod:
            candidates = [z for z in (x, x+d*e//2)
                          if pair_image(i, z, 2*e) == y % (2*e)]
            assert len(candidates) == 1
            x, e = candidates[0], 2*e
        assert pair_image(i, x, mod) == y
        y, mod = x, mod*d//2
    assert mod == 2**(1+13*length)
    return y, mod


def crt(pairs):
    x, m = 0, 1
    for v, n in pairs:
        x += m*((v-x)*pow(m, -1, n) % n)
        m *= n
    assert 0 <= x < m and all(x % n == v for v, n in pairs)
    return x, m


def odd():
    local_tables()
    last, modulus = 0, 1
    bits = []
    for length in range(1, 9):
        disks = [two_disk(length), (5, 9), (18, 25)]
        disks += [simple_disk(p, length) for p in SIMPLE]
        b, m = crt(disks)
        assert m == 450 * prod(SIMPLE) * (2**13*prod(SIMPLE))**length
        assert (b-last) % modulus == 0
        last, modulus = b, m
        if b <= 321:
            b += m
        assert b > 321 and b-m <= 321
        bits.append((b.bit_length(), m.bit_length()))
        if length == 1:
            for h in range(1, 9):
                a, r = row(h)
                n = (b+a-1)//a
                n += 1 - n % 2
                assert gcd(a, b) == gcd(r, b*n) == 1 and n*a-b == r
                b *= n
    # R10-O D: only off-S rationals and forced active lower bounds.
    V = 4*prod(CUTS)
    U = 1000*V+1
    for h in range(1, 9):
        a, r = row(h)
        assert gcd(U, V) == 1 and gcd(U+r*V, U) == 1
        assert a*(U+r*V) > U+r
        if 3 <= h <= 5:
            assert gcd(2*U+r*V, 4*prod(CUTS)) == 2
            assert 15*((2*U+r*V)//2) > 15*U
        U, V = U*(U+r*V), a*V*V
    print("O active tables, one ordinary lap, D content lap; (seed,modulus) bits:", bits)


def simplest(lo, hi):
    """Least denominator on a closed interval, nonnegative endpoints."""
    assert 0 <= lo <= hi
    stack = []
    while True:
        z = lo.numerator//lo.denominator
        if lo == z or z+1 <= hi:
            x = Q(z if lo == z else z+1)
            break
        stack.append(z)
        lo, hi = 1/(hi-z), 1/(lo-z)
    for z in reversed(stack):
        x = z+1/x
    return x


def cells(roots):
    total, cap = Q(0), Q(1)
    intervals = []
    for p in roots:
        cap = min(cap, total+Q(1, (p-1)**2))
        total += Q(1, p*p)
        assert total < cap
        intervals.append((total, cap))
    return intervals


def check_link(I, W, a, J, V, b):
    x, y = a/W, b/V
    assert I[0] <= x <= I[1] and J[0] <= y <= J[1]
    assert I[0] <= J[0] and J[1] <= I[1] and V % W == 0
    toll = lcm(a.denominator//gcd(a.denominator, V//W), b.denominator)
    if x == y:
        return 0
    assert 1 <= toll*V*abs(x-y) <= toll*V*(I[1]-I[0])
    return 1


def square():
    assert check_link((Q(1, 6), Q(1, 3)), 1, Q(1, 6),
                      (Q(1, 3), Q(1, 3)), 6, Q(2)) == 1
    for d in range(2, 45):
        for a in range(2*d):
            lo, hi = Q(a, d), Q(a+1, d)
            z = simplest(lo, hi)
            assert lo <= z <= hi
            assert all((a*h+d-1)//d > (a+1)*h//d for h in range(1, z.denominator))
    for repair in (0, 1):
        W, U = 101, 1
        roots, states = [], []
        for i in range(12):
            p = 1+isqrt((W-1)//U)
            roots.append(p)
            states.append((W, U))
            U, W = p*p*U-W+repair, W*p*p
            assert U > 0
        intervals = cells(roots)
        jumps, n = 0, 0
        for i in range(len(roots)-2):
            p = roots[i]
            W, U = states[i]
            I = intervals[i+2]
            assert W*(I[1]-I[0])*p*p < 1
            a = simplest(W*I[0], W*I[1])
            assert W*I[0] <= a <= W*I[1]
            if repair:
                center = U+W*(intervals[i-1][0] if i else 0)
                assert center.denominator == 1
                assert center < W*I[0] <= W*I[1] < center+Q(2, p*p)
                assert 2*a.denominator > p*p
            else:
                assert a/W == Q(1, 101) and a.denominator == 1
            if i:
                jumps += check_link(old_I, old_W, old_a, I, W, a)
            old_I, old_W, old_a = I, W, a
            n += 1
        print("X repair, three-root cuts, changed minimizers:", repair, n, jumps)


def bridge():
    # Finite cluster at B3 scales, not an execution of the infinite CRT induction.
    p = (2**48)**2+1
    b = 4*(1+isqrt(p**3))
    W = b*b
    u = 4
    while (u*u+1)**3 <= p**5:
        u *= 2
    left = u//8
    right = u//4
    while left+1 < right:
        h = (left+right)//2
        if ((4*h)**2+1)**3 <= p**5:
            left = h
        else:
            right = h
    qs, u = [], 4*right
    while len(qs) < 9:
        q = u*u+1
        if gcd(q, b*p) == 1:
            qs.append(q)
        u += 4
    assert all(q**3 > p**5 and q % 8 == 1 for q in qs)
    boxes = [cells([p, q])[-1] for q in qs]
    assert all(y[1] < x[0] for x, y in zip(boxes, boxes[1:]))
    width = boxes[0][1]-boxes[-1][0]
    bad = set()
    for M in (1, W):
        D = M*width
        cap = isqrt(D.denominator//(2*D.numerator))
        assert cap**2*D < 1
        small = [j for j, (l, h) in enumerate(boxes)
                 if simplest(M*l, M*h).denominator <= cap]
        assert len(small) <= 1
        bad.update(small)
        print("X cluster scale bits, cap bits, cheap indices:", M.bit_length(), cap.bit_length(), small)
    radius = Q(1, isqrt(p**3))
    centers = [W*box[0] for box in boxes]
    assert all(x-y > 2*radius for x, y in zip(centers, centers[1:]))
    assert (centers[0] - centers[-1]) + 2*radius < Q(1, 8**2)
    b5_union = set()
    for d in range(1, 9):
        hit = [j for j, z in enumerate(centers)
               if abs(d*z-round(d*z)) <= radius]
        assert len(hit) <= 1
        b5_union.update(hit)
    assert len(b5_union) <= 1
    bad.update(b5_union)
    assert len(bad) < len(qs)
    print("X nine sibling controls; joint survivors:", len(qs)-len(bad))

    # s = 3: one translation makes the third midpoint cheap and its
    # W-multiple a half-integer. Test all constraints on the same boxes.
    s = 3
    target = Q(1, 2*(W & -W))
    shift = target - sum(boxes[2])/2
    shifted = [(l+shift, h+shift) for l, h in boxes[:s+1]]
    assert len(shifted) == 4 and (W*target).denominator == 2
    width = shifted[0][1] - shifted[-1][0]
    bad = set()
    for M in (1, W):
        D = M*width
        cap = isqrt(D.denominator//(2*D.numerator))
        small = [j for j, (l, h) in enumerate(shifted)
                 if simplest(M*l, M*h).denominator <= cap]
        assert len(small) <= 1
        if M == 1:
            assert small == [2]
        bad.update(small)
    centers = [W*l for l, _ in shifted]
    assert (centers[0] - centers[-1]) + 2*radius < Q(1, 8**2)
    b5_union = set()
    for d in range(1, 9):
        hit = {j for j, z in enumerate(centers)
               if abs(d*z-round(d*z)) <= radius}
        assert hit == ({2} if d in (2, 4, 6, 8) else set())
        b5_union.update(hit)
    assert len(b5_union) <= 1
    bad.update(b5_union)
    assert len(bad) < len(shifted)
    print("X shifted s=3; cheap M=1 and B5 d=2,4,6,8 at index 2; joint survivors:",
          len(shifted)-len(bad))


def markers():
    # Sums from just after the first marker to just after later ones.
    m = 27
    starts = (1, 37, 73)
    roots = []
    for j in range(74):
        if j in starts or j-1 in starts:
            u = 54*(2*j+1)
        else:
            u = 108*(j+1)
        offset = (j-1) % 36
        power = 2 if j+1 in starts else (64 if offset >= 6 else 1)
        roots.append(pow(u*u+1, power, 216))
    assert all(q % 27 == 1 and q % 8 == (5 if j in starts or j-1 in starts else 1)
               for j, q in enumerate(roots))
    shifts = [sum(pow(q, -2, m) for q in roots[2:t+1]) % m for t in starts]
    assert shifts == [0, 9, 18]
    squares = {x*x % m for x in range(m)}
    sets = [{x for x in range(m) if (x-d) % m in squares
             and (x-d+pow(roots[i], -2, m)) % m in squares}
            for i, d in zip(starts, shifts)]
    assert all(len(a) == 2 for a in sets)
    assert all(a & b for j, a in enumerate(sets) for b in sets[:j])
    assert not set.intersection(*sets)
    print("X marker post-state sets mod 27:", [sorted(a) for a in sets])


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    odd()
    square()
    bridge()
    markers()
    print("[EXACT COMPUTATION] R11-F PASS")


if __name__ == "__main__":
    main()
