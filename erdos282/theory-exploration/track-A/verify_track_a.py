# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""[EXACT COMPUTATION] Run with python3 -B; no packages or generated files."""
import sys
from fractions import Fraction as Q
from math import gcd, isqrt, comb
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
import lp_phase3 as lp  # imports only lp_phase2 and lp_double_transfer

j, w, y, k, a, b, c, u, h, z, l, r = lp.axes
Y, W, K = 2804050, 1978537, 584334


def gaussian_table(limit):
    """r^2=-1 mod m^2 from a+ib in the open first quadrant, up to units."""
    table = {}
    for A in range(1, isqrt(limit) + 1):
        for B in range(1 + A % 2, isqrt(limit - A*A) + 1, 2):
            if gcd(A, B) != 1:
                continue
            m = A*A + B*B
            F, G = A*A - B*B, 2*A*B
            # Im((x+i)*conj(alpha^2))=F-xG.
            s = F * pow(G, -1, m*m) % (m*m)
            row = table.setdefault(m, {})
            assert s not in row and (s*s+1) % (m*m) == 0
            row[s] = (F, G)
    for m in range(3, min(limit, 85)+1, 2):
        assert set(table.get(m, ())) == {x for x in range(m*m) if (x*x+1) % (m*m) == 0}
    return table


def lift(x, d, m, table):
    F, G = table[m][x * pow(d, -1, m*m) % (m*m)]
    X, Y0 = (x*F+d*G)//(m*m), (d*F-x*G)//(m*m)
    assert (F*X-G*Y0, F*Y0+G*X) == (x, d)
    return X*X + Y0*Y0


def check(t, W0, V, K0, table):
    qw = lift(t*V, 1, W0, table)
    qv = lift(t*W0, K0, V, table)
    A, rem = divmod((K0*t)**2+qv, W0*W0)
    assert rem == 0 and qw*qv == t**4+A
    assert A*(W0*V)**2-(K0*t*V)**2-(t*W0)**2 == K0*K0
    return A, qv


def word(t, W0, V, K0, A, qv):
    # With D=E=H=u=J=L=R=1, M1=Kt, M2=tWK.
    def minimal(num, m):
        return all(m % p or num % (p*p) for p in range(2, m+1))
    return (W0 < K0*V < t*W0*V and A*(W0-1)**2 < (K0*t)**2
            and qv*(K0*V-1)**2 < (t*W0*K0)**2
            and minimal(A, K0*t) and minimal(qv, t*W0*K0))


def box(i, pad):
    X = 1 << i
    def interval(log, minimum):
        return max(minimum, 1 << max(0, log-pad)), 1 << (log+1+pad)
    lo, hi = interval(i*W//Y, 2)
    kl, kh = interval(i*K//Y, 1)
    return X, lo, hi, kl, kh


def brute(i, pad):
    X, lo, hi, kl, kh = box(i, pad)
    return {(t, W0, V, K0)
            for V in range(X+1, 2*X, 2) for W0 in range(lo | 1, hi, 2)
            if gcd(V, W0) == 1 for t in range(lo, hi)
            if ((t*V)**2+1) % (W0*W0) == 0 for K0 in range(kl, kh)
            if gcd(K0, t*W0*V) == 1 and ((t*W0)**2+K0*K0) % (V*V) == 0}


def scan(i, pad, table):
    X, lo, hi, kl, kh = box(i, pad)
    hits, words = set(), set()
    products = splits = 0
    for V in range(X+1, 2*X, 2):
        for s in table.get(V, ()):
            for K0 in range(kl, kh):
                if gcd(K0, V) != 1:
                    continue
                for x in range(lo*lo+(s*K0-lo*lo) % (V*V), (hi-1)**2+1, V*V):
                    if gcd(x, K0) != 1:
                        continue
                    products += 1
                    for W0 in range(max(lo, (x+hi-2)//(hi-1)) | 1, min(hi, x//lo+1), 2):
                        t, rem = divmod(x, W0)
                        if rem or gcd(t, W0) != 1:
                            continue
                        splits += 1
                        if ((t*V)**2+1) % (W0*W0):
                            continue
                        key = (t, W0, V, K0)
                        assert key not in hits and gcd(W0, V) == 1
                        hits.add(key)
                        if word(*key, *check(*key, table)):
                            words.add(key)
    if i <= 6:
        assert hits == brute(i, pad)
    return products, splits, sorted(hits), sorted(words)


def scans():
    table = gaussian_table(1 << 17)
    for pad, stop in [(0, 16), (1, 12), (2, 8)]:
        print("[EXACT COMPUTATION] pad", pad, "i products splits coupled words; order t W V K")
        sums = [0]*4
        for i in range(3, stop+1):
            products, splits, hits, words = scan(i, pad, table)
            print(i, products, splits, len(hits), len(words), hits or "", words or "")
            sums = [a+b for a,b in zip(sums,(products,splits,len(hits),len(words)))]
        assert sums == [[280,26,0,0],[932,215,1,1],[1140,357,3,2]][pad]
        print("  totals", sums)
    for v in range(1, 33):
        n = 54*v
        W0, V = n*n+1, 4*n*n+1
        t = n*(V*V*(2+9*W0)-128*W0*W0*(2-V))//54
        assert t > 0 and gcd(W0, V) == 1
        assert ((t*V)**2+1) % (W0*W0) == ((t*W0)**2+1) % (V*V) == 0
    print("[EXACT COMPUTATION] polynomial family 32/32")

def split_example():
    # G = -6WV L - t(W^2+V^2+L^2), L = 13W-5V-t.
    # Build the cubic and verify that the degree-four part of its
    # gradient ideal contains all quartic monomials, over Q.
    def terms(d):
        return [(i,j,d-i-j) for i in range(d+1) for j in range(d+1-i)]
    def add(*vs):
        return tuple(map(sum, zip(*vs)))
    x, y0, t0 = (1,0,0), (0,1,0), (0,0,1)
    linear = {x:13, y0:-5, t0:-1}
    G = dict.fromkeys(terms(3), 0)
    for e,v in linear.items():
        G[add(x,y0,e)] -= 6*v
        for f,u0 in linear.items():
            G[add(t0,e,f)] -= v*u0
    for e in (x,y0):
        G[add(t0,e,e)] -= 1
    assert sum(v*5**a*13**b*14**c for (a,b,c),v in G.items()) == 0
    assert 3*5*13+14*(13*5-5*13-14) == -1
    mon = terms(4)
    pivots = {}
    for i in range(3):
        for e in terms(2):
            row = [Q(0)]*len(mon)
            for f,v in G.items():
                if f[i]:
                    d = list(add(e,f))
                    d[i] -= 1
                    row[mon.index(tuple(d))] += v*f[i]
            for col in range(len(mon)):
                if not row[col]:
                    continue
                if col not in pivots:
                    pivots[col] = [v/row[col] for v in row]
                    break
                row = [s-row[col]*v for s,v in zip(row,pivots[col])]
    assert len(pivots) == 15
    print("[EXACT COMPUTATION] split smooth cubic: gradient rank 15/15, Q=-1")

GAP = 2*(lp.x2-lp.x1)
MU = 2*(lp.N-lp.x2)
E0 = w+z+y-GAP-2*j
BASE = lp.A1+j+k-z
COSTS = (lp.zero, E0/4, (14*E0-MU)/48, E0/3-lp.A1/2)
TA = [r-BASE-v for v in COSTS]+[43*MU-70*E0]
NEW_F = (0,3208251,4584950,0,0,0,995236,0,0,3208251,1535619,381463)
NEW_C = (22610,53740,66465,0,0,0,25450,0,0,71533,0,9885)


def ledger():
    for v in (*lp.SEG5, lp.TOP):
        B, S, E, M, off = (f.dot(v) for f in (lp.B, lp.S, E0, MU, BASE))
        L = max(Q(0), 2*E/9, (10*E-M)/36)
        D = E-3*L
        bound = off+max(f.dot(v) for f in COSTS)
        assert 43*M > 70*E and D > 0 and bound == off+L+D/12
        assert bound < v[-1]
        if v[0] == 0:
            assert B == 2562871+v[10] and B+v[-1] == Y+v[10]
            assert S == 4782587 and bound == Q(2390207, 12)
        else:
            assert bound == Q(8185, 4)
        print("[EXACT COMPUTATION] B S E mu L D r_new B+r_new saving/y:",
              B, S, E, M, L, D, bound, B+bound, (v[-1]-bound)/v[2])
        d, f = (j+w+y+c).dot(v), (2*(w+y)-z).dot(v)
        print("  harmonic d f d-f d/2 d-f/2 d-c/2 d-c/2+2y-f:",
              d, f, d-f, d/2, d-f/2, d-c.dot(v)/2, d-c.dot(v)/2+2*y.dot(v)-f)
        print("  twice log radii:", *(x.dot(v) for x in
              (w, y, 2*(lp.T-w), 2*(lp.P-y))))
    assert (Y*12-33144659) == 503941
    # H_d is the affine filtered function dimension, not a homogeneous slice.
    def H(d):
        return sum(sgn*comb(d+3-offset, 3) for sgn, offset in
                   [(1,0),(-1,3),(-1,4),(1,7)] if d >= offset)
    for d in range(4, 151):
        assert H(d) == 12*d-18
    # Check every error budget at the linear breakpoints for E=1.
    weak = []
    for M in (Q(70,43), Q(2), Q(3)):
        L = max(Q(2,9), (10-M)/36)
        assert M >= 2*L and 3*L < 1
        exps = [comb(10-i, 2)+sum((0,1,1,2,2,2)[:i]) for i in range(7)]
        assert exps == [45,36,29,23,19,16,14]
        assert min(p*L+i*M for i,p in enumerate(exps)) >= 10
        weak.append((M, L))
    assert 36*Q(2,9)+Q(70,43) < 10  # smooth-only width does not suffice
    print("[EXACT COMPUTATION] Hilbert, noisy minors and guard OK:", weak)


def certificate(slice0):
    """Check a feasible witness and an exhaustive dual upper tree, no sampling."""
    rows, cases = lp.bounds()
    cases["TA1"] = TA
    if slice0:
        rows["jzero"] = j
        shifted = (0,13,19,1,0,0,4,0,0,14,0,1)
        assert all(v.dot(shifted) <= 0 for v in rows.values())
        assert all(min(v.dot(shifted) for v in vs) <= 0 for vs in cases.values())
        print("[EXACT COMPUTATION] k>0 witness", shifted, "r/S = 1/33")
    witness = NEW_F if slice0 else NEW_C
    target = Q(381463,7793201) if slice0 else Q(659,9521)
    assert min(witness[:-1]) >= 0 and witness[-1] == target*lp.S.dot(witness)
    assert max(v.dot(witness) for v in rows.values()) <= 0
    assert all(min(v.dot(witness) for v in vs) <= 0 for vs in cases.values())
    nodes = leaves = ties = 0
    def visit(node):
        nonlocal nodes, leaves, ties
        nodes += 1
        value, pt, dual, slack = lp.simplex(node, lp.S, r)
        # The shifted simplex is only a search device. This certificate
        # proves the homogeneous bound even at S=0, with unrestricted r.
        assert all(q > 0 for q in dual.values())
        assert sum((node[t]*q for t,q in dual.items()), lp.zero)+value*lp.S-r == slack
        assert min(slack) >= 0 and slack[-1] == 0
        if value <= target:
            leaves += 1
            ties += int(value == target)
            return
        gap, key = max((min(v.dot(pt) for v in vs), key) for key,vs in cases.items())
        assert gap > 0
        for i,v in enumerate(cases[key]):
            name = key+'['+str(i)+']'
            assert name not in node
            visit({**node, name:v})
    visit(rows)
    assert ties
    print("[EXACT COMPUTATION]", "j=0" if slice0 else "full",
          "nodes/leaves/ties", nodes, leaves, ties, "max r/S", target,
          "sigma", 1-target, "witness", witness)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Please enable assertions")
    ledger()
    split_example()
    scans()
    certificate(True)
    certificate(False)

