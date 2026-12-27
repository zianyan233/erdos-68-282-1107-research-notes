# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent finite audit of R14-F. Standard library only; no file writes."""
import ast
import contextlib
import hashlib
import io
import sys
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, gcd, isqrt, prod
from pathlib import Path
from typing import NamedTuple

if not __debug__ or not sys.dont_write_bytecode:
    raise RuntimeError("use python3 -B with assertions enabled")

BASE = Path(__file__).resolve().parents[1] / "r14-F"
PINS = {
    "report.md": "736399a0b957ee52e4d9873d792a260d873d23774dd1e9f5274f295d344095bb",
    "verify_r14_f.py": "29d7cf2350c9265358de5aa42ab674c91a0956dc007889b51d2413556251a149",
}


def read(name):
    data = (BASE / name).read_bytes()
    assert hashlib.sha256(data).hexdigest() == PINS[name]
    return data.decode("utf-8")


paper = read("report.md")
source = read("verify_r14_f.py")


def coverage():
    # Isolated namespace, no results fed to independent arithmetic below.
    path = str(BASE / "verify_r14_f.py")
    tree = ast.parse(source)
    functions = {x.name for x in tree.body if isinstance(x, ast.FunctionDef)}
    stmts = {x.lineno for x in ast.walk(tree) if isinstance(x, ast.stmt)
             and not (isinstance(x, ast.Expr) and isinstance(x.value, ast.Constant))}
    assert {x.module for x in ast.walk(tree) if isinstance(x, ast.ImportFrom)} == {
        "fractions", "functools", "itertools", "math"}
    hits, calls = Counter(), Counter()

    def watch(frame, event, arg):
        if frame.f_code.co_filename != path:
            return None
        if event == "line":
            hits[frame.f_lineno] += 1
        if event == "call":
            calls[frame.f_code.co_name] += 1
        return watch

    out, err = io.StringIO(), io.StringIO()
    before = sys.gettrace()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        try:
            sys.settrace(watch)
            exec(compile(source, path, "exec"), {"__name__": "__main__", "__file__": path})
        finally:
            sys.settrace(before)
    assert not err.getvalue() and out.getvalue() == paper.split("~~~text\n")[-1].split("~~~")[0]
    assert not functions - calls.keys()
    missing = sorted(stmts - hits.keys())
    assert missing == [11, 359], missing
    assert min(hits[i] for i in (122, 160, 162, 164, 200, 216, 218, 234, 240, 246)) > 0
    print("author: pinned; stdout exact; stderr empty; functions %d/%d; missed statement lines %s"
          % (len(functions & calls.keys()), len(functions), missing))
    print("author: first/second endpoint skips %d/%d; shared/new triangle hits %d/%d"
          % tuple(hits[i] for i in (234, 240, 216, 218)))


def signs():
    # Use the entire ambient dual; separately enumerate the kernel in index space.
    count = 0
    for cols in [(1, 2), (1, 2, 3), (1, 2, 4, 7), (1, 2, 3, 4, 5, 6, 7),
                 (1, 2, 1, 0, 3), (3, 5, 6, 9, 10, 12, 15),
                 tuple(range(1, 32))]:
        d = max(cols).bit_length()
        sign = lambda c, z: (-1 if bin(c & z).count("1") % 2 else 1)
        rows = Counter(tuple(sign(c, z) for c in cols) for z in range(2 ** (d+2)))
        assert len(set(rows.values())) == 1
        if len(cols) <= 7:
            rel = []
            for mask in product((0, 1), repeat=len(cols)):
                x = 0
                for m, c in zip(mask, cols):
                    if m:
                        x ^= c
                if not x:
                    rel.append(mask)
            assert set(rows) == {r for r in product((-1, 1), repeat=len(cols))
                                 if all(prod(v for v, m in zip(r, a) if m) == 1 for a in rel)}
            assert ((-1,)*len(cols) in rows) == all(sum(a) % 2 == 0 for a in rel)
        if len(cols) <= 4:
            start = {2: 87, 3: 96, 4: 104}[len(cols)]
            table = set()
            for line in paper.splitlines()[start-1:start-1+len(rows)]:
                tokens = line.replace("−", "-").replace("$", "").split("|" if start < 104 else "&")
                if start < 104:
                    tokens = tokens[1:]
                row = tuple({"+": 1, "-": -1}[s.strip()] for s in tokens[:len(cols)])
                table.add(row)
                expr = "".join(("+" if v > 0 else "-")+letter
                               for v, letter in zip(row, ("a", "b", "c", "d_4"))).lstrip("+")
                assert tokens[len(cols)].strip().rstrip("\\") == expr
                if start < 104:
                    assert [s for s in tokens[-2] if s in "+-"] == [
                        "+" if a == b else "-" for a, b in zip(row, row[1:])]
            assert table == set(rows)
        N = sum(rows.values())
        weights = [tuple(1 for _ in cols), tuple((-1)**j * (10**40+j) for j in range(len(cols))),
                   (len(cols)-1,)+(-1,)*(len(cols)-1), (10**70,)+(-1,)*(len(cols)-1)]
        if len(cols) <= 7:
            weights.extend(product((-1, 0, 1), repeat=len(cols)))
        for w in weights:
            coeff = {c: sum(a for a, b in zip(w, cols) if b == c) for c in cols}
            offset = coeff.pop(0, 0)
            values = {r: sum(a*b for a, b in zip(w, r))-offset for r in rows}
            assert sum(rows[r]*v for r, v in values.items()) == 0
            assert sum(rows[r]*v*v for r, v in values.items()) == N*sum(a*a for a in coeff.values())
            h2 = 2*sum(rows[r]*max(0, v) for r, v in values.items())
            peak = max(map(abs, coeff.values()))
            assert h2 >= N*peak and max(v*v for v in values.values()) >= sum(a*a for a in coeff.values())
            for c, a in coeff.items():
                j = cols.index(c)
                assert sum(rows[r]*v*r[j] for r, v in values.items()) == N*a
                if abs(a) == peak:
                    assert (h2 == N*peak) == all(v*r[j]*a >= 0 for r, v in values.items())
            for shift in (offset, -sum(map(abs, w))-1):
                mass = sum(rows[r]*abs(v+shift) for r, v in values.items())
                assert mass >= N*max(abs(shift), peak)
                assert 2*sum(rows[r]*max(0, v+shift) for r, v in values.items()) == mass+N*shift
            if len(cols) == 2:
                assert h2 == N*peak
            count += 1
    print("embeddings: printed tables, annihilators, equality and shifts; weight cases", count)


def sq(n):
    return n >= 0 and isqrt(n)**2 == n


def vp(n, p):
    assert n and p > 1
    k = 0
    while not n % p:
        n //= p
        k += 1
    return k


@lru_cache(None)
def primes(n):
    assert n > 0
    out = set()
    i = 2
    while i*i <= n:
        if n % i == 0:
            out.add(i)
            n //= i**vp(n, i)
        i += 1
    return frozenset(out | ({n} if n > 1 else set()))


def kernel(n):
    return prod(p for p in primes(n) if vp(n, p) & 1)


@lru_cache(None)
def residues(mod):
    return {x*x % mod for x in range(mod)}


def char(n, p):
    assert n % p and p > 2
    return 1 if n % p in residues(p) else -1


def square_here(n, p):
    k = vp(n, p)
    mod = 8 if p == 2 else p
    return k % 2 == 0 and n // p**k % mod in residues(mod)


def symbol(a, b, p):
    i, j = vp(a, p), vp(b, p)
    u, v = a//p**i, b//p**j
    if p == 2:
        e = (u % 4 == v % 4 == 3) + i*(v % 8 in (3, 5)) + j*(u % 8 in (3, 5))
        return (-1)**(e % 2)
    return char((-1)**(i*j) * (u if j % 2 else 1) * (v if i % 2 else 1), p)


def primitive(a, b, p):
    # Unmodified ternary conic modulo 16 or p^2, no prescribed odd coordinates.
    mod = 16 if p == 2 else p*p
    R = residues(mod)
    return any((a*y+b*z) % mod in R and (y % p or z % p) for y in R for z in R)


def locals_test():
    total = 0
    for p in (2, 3, 5, 7, 11, 13):
        units = [1, 3, 5, 7] if p == 2 else list(range(1, p))
        for i, j, u, v in product(range(2), range(2), units, units):
            a, b = u*p**i, v*p**j
            ok = primitive(a, b, p)
            assert ok == (symbol(a, b, p) == 1)
            if p == 2:
                assert ok == {(0, 0): u % 4 == 1 or v % 4 == 1,
                              (1, 0): 1 in (v, (v+2*u) % 8),
                              (0, 1): 1 in (u, (u+2*v) % 8),
                              (1, 1): (u+v) % 8 in (0, 2)}[i, j]
            total += 1
    ps = [p for p in range(3, 130, 2) if primes(p) == {p}]
    for p in ps:
        assert char(-1, p) == (-1)**((p-1)//2)
        assert char(2, p) == (-1)**((p*p-1)//8)
    for p, q in combinations(ps, 2):
        assert char(q, p)*char(p, q) == (-1)**((p//2)*(q//2))
    for a, b in product(range(1, 65), repeat=2):
        assert prod(symbol(a, -b, p) for p in primes(a*b) | {2}) == 1
        d = gcd(a, b)
        if d == 1 and a*b % 2:
            assert jac(a, b)*jac(b, a) == (-1)**((a//2)*(b//2))
    assert not square_here(5, 2) and 5 % 4 == 1
    assert primitive(3, -39, 3) and not primitive(3, 39, 3)
    print("local: primitive conics", total, "(64 dyadic); signed product tests 4096; reciprocity pairs", comb(len(ps), 2))


def jac(a, n):
    return prod(char(a, p)**vp(n, p) for p in primes(n) if p != 2)


class Row(NamedTuple):
    M: int
    V: int
    n: int
    g: int
    s: int
    t: int
    L: int
    U: int


def walk(M, V, length):
    # Drive from the reduced residual, not a recurrence for lifts.
    r = Q(V, M*M)
    rows = []
    for _ in range(length):
        n = 1+isqrt((r.denominator-1)//r.numerator)
        if r*n*n == 1:
            break
        assert n >= 8 and r*(n-1)**2 < 1 < r*n*n
        g = gcd(M, n)
        L = M*n//g
        nxt = r-Q(1, n*n)
        v, u = r*M*M, nxt*L*L
        assert v.denominator == u.denominator == 1
        s, t = M//g, n//g
        assert u == v*t*t-s*s and gcd(s, t) == gcd(t, int(u)) == 1
        assert 0 < g*g*u == v*n*n-M*M < v*(2*n-1)
        assert nxt*n**3 < 4 and L == n*s == M*t
        rows.append(Row(M, int(v), n, g, s, t, L, int(u)))
        r, M = nxt, L
    return rows


def transport(r, kinds):
    M, V, n, g, s, t, L, U = r
    A, B = kernel(V), kernel(U)
    D = gcd(A, B)
    assert jac(-B, A//D) == jac(A, B//D) == jac(A*B//D**2, D) == 1
    for p in primes(L) | primes(V) | primes(U) | {2}:
        a, b, c, d, e, f = [vp(x, p) for x in (V, U, s, t, M, n)]
        assert (c, d, vp(g, p), vp(L, p)) == (max(e-f, 0), max(f-e, 0), min(e, f), max(e, f))
        u, w, z = V//p**a, U//p**b, s//p**c
        if d:
            kind = "record"
            assert b == c == 0 and vp(U+s*s, p) == 2*d+a
            if p == 2:
                assert (U+1) % 2**min(3, 2*d+a) == 0
        elif a == 2*c:
            kind = "tie"
            assert b-a == vp(t*t*u-z*z, p)
            if p == 2:
                assert min(3, b-a) == {1: 3, 3: 1, 5: 2, 7: 1}[u % 8]
        elif a < 2*c:
            kind = "old"
            assert b == a and w == t*t*u-p**(2*c-a)*z*z
        else:
            kind = "lost"
            assert b == 2*c and w == p**(a-2*c)*t*t*u-z*z
        kinds.add((p == 2, kind))
        assert symbol(V, -U, p) == symbol(A, -B, p) == 1
        assert symbol(A, B, p) == symbol(A, -1, p)
        if b % 2 and not a % 2:
            assert not d and 2*c == a < b and (a or not c)
            assert p == 2 or char(A, p) == 1
        if a % 2 and not b % 2:
            assert p == 2 or char(-B, p) == 1
        if a*b % 2:
            assert a == b < 2*c and not d
            assert p == 2 or char(A*B//(p*p), p) == 1


def pair(r, q):
    M, V, n, g, s, t, L, U = r
    m, h, S, T, _, Z = q[2:]
    assert q[:2] == (L, U) and 4*m*m > n**3 and m <= L
    Y2 = Q((n*n*V+M*M)**2, 4*V*(n*n*V-M*M))
    assert Y2-Q(L*L, U) == Q(g*g*U, 4*V)
    delta = (m*m-Y2)*4*V*U
    assert delta == 4*V*h*h*Z-g*g*U*U and delta % gcd(g, h)**2 == 0
    assert (m-1)**2 < Y2 < (m+1)**2
    if not sq(V*U):
        assert delta and not sq(Y2.numerator*Y2.denominator)
        assert abs(delta) >= gcd(g, h)**2
    G = gcd(s*t, S)
    ok1 = {p for p in primes(L) if square_here(U*Z, p)}
    ok2 = {p for p in primes(s*t) if square_here(Z*(V if s % p == 0 else -1), p)}

    def part(x, good):
        return prod(p**vp(x, p) for p in primes(x) & good)

    P, K = (part(x, ok1 & ok2) for x in (s*t, G))
    PL = part(L, ok1)
    for p in primes(G):
        modulus = p**(2*vp(G, p))
        assert (Z-U*T*T) % modulus == 0
        assert (Z-((t*T)**2*V if s % p == 0 else -(s*T)**2)) % modulus == 0
    assert (g*G) % S == P % K == 0
    assert 4*Z % (G//K)**2 == 4*Z % (S//part(S, ok1))**2 == 0
    assert S*S*(2*m-1) > (m-1)**2*Z and 5*S*S > 2*m*Z
    assert m < 10*min(g*K, PL)**2 and n*U*U < 1600*V*V*K**4
    if sq(V*U*Z):
        A, B = kernel(V), kernel(U)
        assert all(p % 4 != 3 for p in primes(A))
        assert g % (B//gcd(A, B)) == 0 and sq(Q(U, L*L).numerator)
        assert part(s*t, {p for p in primes(s*t) if square_here(V, p)}) % P == 0
        for p in primes(B):
            b = vp(U, p)
            assert 2*vp(L, p) > b
            if not A % p:
                assert 2*vp(S, p) < b and vp(h, p) > vp(g, p)
            else:
                assert 2*vp(S, p) > b and 2*vp(g, p) >= b+1-vp(V, p)
    return (int(delta), P, K, PL, G//K, part(s*t, ok1), part(s*t, ok2))


def grid():
    kinds = set()
    counts = Counter()
    for M in range(12, 161):
        for V in range(2, min(65, (M*M-1)//49)+1):
            path = walk(M, V, 2)
            if not path:
                continue
            counts["strict"] += 1
            r = path[0]
            transport(r, kinds)
            if len(path) == 2:
                q = path[1]
                delta, P, *_ = pair(r, q)
                if not sq(V*r.U) and not sq(r.U*q.U):
                    counts["changes"] += 1
                    counts["negative"] += delta < 0
                    counts["trigger"] += P == 1
    assert len(kinds) == 8
    answer = [counts[x] for x in ("strict", "changes", "negative", "trigger")]
    assert answer == [7578, 7023, 192, 27]
    print("residual grid: strict, double changes, negative, P=1", answer, "; transport strata", len(kinds))


def det(matrix):
    a = [list(map(Q, row)) for row in matrix]
    ans = Q(1)
    for i in range(len(a)):
        k = next((j for j in range(i, len(a)) if a[j][i]), None)
        if k is None:
            return Q(0)
        if i != k:
            a[k], a[i] = a[i], a[k]
            ans = -ans
        ans *= a[i][i]
        for j in range(i+1, len(a)):
            if a[j][i]:
                ratio = a[j][i]/a[i][i]
                a[j] = [x-ratio*y for x, y in zip(a[j], a[i])]
    return ans


def resultant(a, b):
    # Descending coefficients, actual Sylvester determinant.
    rows = []
    for poly, n in ((a, len(b)-1), (b, len(a)-1)):
        rows.extend([0]*i + poly + [0]*(n-i-1) for i in range(n))
    return det(rows)


def prefix(path):
    X = Q(path[0].M**2, path[0].V)
    scale, fee, denominator = Q(1), Q(0), 1
    for j, r in enumerate(path):
        e = 2**j
        x = Q(r.M**2, r.V)
        trace = 2*(r.n*r.n+x)/(r.n*r.n-x)
        assert trace == 2+Q(4*r.s*r.s, r.U)
        assert trace**2-4 == Q(16*r.V*(r.s*r.t)**2, r.U*r.U)
        a = [Q(0)]*(2*e+1)
        for i in range(e+1):
            a[2*i] = scale*comb(e, i)*(-x)**i
        denominator *= r.n**2
        fee += Q(1, r.n**2)
        # Degree at most 2e in y^2. Also test an exact endpoint when U=1.
        for Y in list(range(2*e+1))+[Q(r.L*r.L, r.U)]:
            value = resultant(a, [-Y-r.n*r.n, 0, r.n*r.n*Y])
            assert value == (denominator*((1-X*fee)*Y-X))**(2*e)
            if Y == 0:
                new_scale = value / Q(-r.L*r.L, r.U)**(2*e)
        scale = new_scale
    return scale


def centers(path):
    matrices = []
    norms = []
    for r, q in zip(path, path[1:]):
        m = q.n
        a = 4*r.V*r.U
        b = r.g*(r.V*r.t**2+r.s**2)
        delta = resultant([a, 0, -b*b], [1, -m])
        assert delta == pair(r, q)[0]
        matrices.append(((m, -Q(b*b, a)), (-1, m)))
        norms.append(delta/a)
    I = list(product(range(2), repeat=2))
    A, B = matrices
    assert det([[A[i][k]*B[j][l] for k, l in I] for i, j in I]) == prod(norms)**2


def controls():
    outputs = []
    for M, V in [(3381, 8), (147, 8), (4326, 2), (8385, 10), (23, 8), (18, 3), (19, 7)]:
        path = walk(M, V, 3)
        r, q, w = path
        assert not any(sq(x) for x in (V, r.U, q.U, V*r.U, r.U*q.U, V*q.U))
        assert prefix(path) > 0
        centers(path)
        outputs.append((M, r.U, q.U, w.U))
        if M == 3381:
            assert [v[:6] for v in path] == [(3381, 8, 1196, 23, 147, 52),
                (175812, 23, 36660, 156, 1127, 235), (41315820, 46, 6091686, 6, 6885970, 1015281)]
            assert pair(r, q)[:3] == (35542751, 49, 49) and pair(q, w)[0] == 34960670496
            assert all(v.V**10 < v.n**3 for v in path)
        if M == 147:
            assert q.n == 1594
        if M == 4326:
            assert q.s == 16583
        if M == 23:
            assert [v.n for v in path] == [9, 19, 375] and pair(r, q)[0] == -10641
    assert "linked (D,U,Z,W): "+str(outputs) in paper
    stop = walk(336, 2255, 4)
    assert [(r.n, r.U) for r in stop] == [(8, 491), (16, 50), (48, 1)]
    assert prefix(stop) > 0 and stop[-1].L == 336
    assert all(not sq(prod(c)) for k in (1, 2, 3)
               for c in combinations([2255, 491, 50], k))
    assert Q(2255, 336**2)-sum(Q(1, r.n**2) for r in stop) == Q(1, 336**2)
    assert len(walk(8, 1, 1)) == 0 and len(walk(128, 320, 2)) == 1
    assert pair(*walk(16, 2, 2))[0] == 0
    assert walk(15, 2, 2)[1].U == 2*26**2
    # Decorate a strict window with an incorrect gcd; the record rule breaks.
    actual = walk(16, 2, 1)[0]
    fake_s, fake_t = actual.s*2, actual.t*2
    fake_u = actual.V*fake_t**2-fake_s**2
    assert gcd(fake_s, fake_t) == 2 and fake_u % 2 == 0 and actual.t % 2 == 1
    assert (actual.g//2)**2*fake_u == actual.g**2*actual.U  # carry alone cannot reject it
    assert pair(*walk(14, 3, 2))[4] == 2
    assert pair(*walk(30, 18, 2))[4] == 3
    for M, V, col in ((48, 47, 5), (66, 39, 6)):
        data = pair(*walk(M, V, 2))
        assert data[1] == 1 < data[col]
    print("elimination: 7 three-step determinants + joint norms; endpoint 8,16,48 -> 336; rational D=0")
    r, q = walk(66, 10, 2)
    lone = walk(18, 6, 1)[0]
    assert (r.n, r.g, r.s, r.t, r.L, r.U, q.n, q.U) == (21, 3, 22, 7, 462, 6, 189, 2)
    assert lone[1:] == (6, 8, 2, 9, 4, 72, 15)
    assert all(not square_here(10, p) for p in primes(r.s*r.t))
    assert 1 == Q(r.U, r.L*r.L).numerator and r.L**2 > 90**2*r.U
    path = walk(17, 5, 5)
    assert [v.n for v in path] == [8, 25, 115, 1537, 50530]
    assert [v.V for v in path] == [5, 31, 879, 2591, 5658079]
    assert [vp(v.V, 3)-2*vp(v.M, 3) for v in path] == [0, 0, 1, 0, 0]
    assert all(not sq(879*prod(c)) for k in range(5)
               for c in combinations([5, 31, 2591, 5658079], k))
    print("negative controls: both filter columns active; bad factors 2,3; splice 15 != 2; 16 subsets rejected")


def mul(x, y, d):
    a, b = x
    c, e = y
    return a*c+d*b*e, a*e+b*c


def first_above(start, unit, d, coord, limit):
    jumps = []
    step = unit
    while mul(start, step, d)[coord] <= limit:
        jumps.append(step)
        step = mul(step, step, d)
    for jump in reversed(jumps):
        trial = mul(start, jump, d)
        if trial[coord] <= limit:
            start = trial
    ans = mul(start, unit, d)
    assert start[coord] <= limit < ans[coord]
    return ans


def sparse():
    sizes = []
    for j, extra in [(i, False) for i in range(1, 6)]+[(1, True)]:
        k = 739 if extra else 19+240*j*j
        s, t = 3**k, 17**j
        # Newton doubling, then direct CRT with b=91 mod 105.
        b, mod = 1, 17
        while mod < t*t:
            mod = min(mod**2, t*t)
            b = (b-(b*b+1+s*s)*pow(2*b, -1, mod)) % mod
        b += mod*((91-b)*pow(mod, -1, 105) % 105)
        mod *= 105
        if extra:
            for p, root, add in [(13, 5, 1), (19, 9, -24), (11, 4, 1+s*s)]:
                target = next(x for x in (root, root+p) if vp(x*x+add, p) == 1)
                b += mod*((target-b)*pow(mod, -1, p*p) % (p*p))
                mod *= p*p
        assert b > 5 and b % 15 == 1 and not b % 7 and (b*b+1+s*s) % t**2 == 0
        U, Z = b*b+1, b*b-24
        V = (s*s+U)//t**2
        if extra:
            for j0, p in enumerate([11, 13, 19]):
                assert [vp(x, p) for x in (V, U, Z)] == [int(j0 == i) for i in range(3)]
        assert [[char(x, p) for x in (V, U, Z)] for p in (3, 5, 7)] == [
            [-1, -1, 1], [1, -1, -1], [-1, 1, 1]]
        assert not square_here(U*Z, 3) and not square_here(U*Z, 17)
        unit = mul((b, 1), (b, 1), U)
        g, T = first_above((5, 1), unit, U, 0, s*t*Z)
        assert gcd(g, T) == gcd(g, s*t) == 1 and g*g+Z == U*T*T
        r, q, w = walk(g*s, V, 3)
        assert (r.n, r.g, r.s, r.t, r.U) == (g*t, g, s, t, U)
        assert (q.n, q.g, q.s, q.t, w.V) == (s*t*T, s*t, g, T, Z)
        assert 1600*V*V > r.n*U*U and q.n < 10*g*g
        if not extra:
            sizes.append((j, b, r.n.bit_length(), q.n.bit_length()))
    assert str(sizes[:4]) in paper
    print("linked P=1: four sizes exact + j=5 + fresh pivots (11,13,19)")


def stress():
    # Independent simultaneous triggers: s fixed to a 2-power, n to a 3-power.
    seen = []
    for a in range(1, 9):
        n, s = 3**(105*a+25), 2**(270*a+6)
        U = (n*n+5)//49
        V = (s*s+U)//9
        M = n//3*s
        assert 49*U == n*n+5 and 9*V == s*s+U and gcd(M, V) == 2
        assert (U % 8, V % 8, U % 11, V % 11) == (6, 6, 10, 4)
        assert not square_here(5*U, 2) and square_here(5*U, 3) and square_here(-5, 3)
        if (n-1)**2*V >= M*M:
            assert a in (1, 2)
            continue
        r, q, w = walk(M, V, 3)
        assert (r.n, r.s, r.t, r.U, q.n, q.s, q.t, w.V) == (n, s, 3, U, 7*s, n, 7, 5)
        assert 3**8 < n and n**5 < r.L**2 and q.n < 10*n*n
        assert n*U*U < (360*V)**2
        seen.append(a)
    assert seen == list(range(3, 9))
    print("two growing LCMs: a=1,2 rejected; a=3..8 independent, P=3 and P_L=n")


def pell(d):
    # Product of complete-quotient matrices; square a negative unit if found first.
    a, b, c, e = 1, 0, 0, 1
    offset, denom = 0, 1
    while True:
        digit = (isqrt(d)+offset)//denom
        a, b, c, e = digit*a+b, a, digit*c+e, c
        norm = a*a-d*c*c
        if abs(norm) == 1:
            return (a, c) if norm > 0 else mul((a, c), (a, c), d)
        offset = digit*denom-offset
        denom = (d-offset*offset)//denom


def unlinked():
    labels = [2]
    for _ in range(8):
        labels.append(4*labels[-1]-1)
    assert [kernel(x) for x in labels] == [2, 7, 3, 107, 427, 1707, 6827, 27307, 109227]
    assert all(not sq(prod(c)) for i in range(1, 10) for c in combinations(labels, i))
    old, seen = 0, {2}
    for v, u in zip(labels, labels[1:]):
        assert primes(kernel(u))-seen
        seen.update(primes(u))
        unit = pell(v)
        assert unit[0]**2-v*unit[1]**2 == 1
        s, t = first_above((1, 2), unit, v, 1, max(u**64, old))
        r, q = walk(s, v, 2)
        assert s > old and r.n == t and r.g == 1 and r.L == s*t and r.U == u
        assert t >= v**64 and q.n >= u**64
        old = r.L
    print("unlinked: 511 nonsquare products; eight light edges; seven failed joins")


def odd():
    heads = (8, 11, 16, 13, 16, 11, 8, 13)
    seeds = (63081551245, 362129395029389)
    assert seeds[1]-seeds[0] == 134*176*123904**2
    for i, seed in enumerate(seeds):
        b, rem, fees = seed, [], []
        for j, a in enumerate(heads):
            r = heads[(j+1) % 8]
            rem.append(b % 13)
            fees.append(gcd(r, b*b))
            c = Q(b*b+b*r, a)
            assert c.denominator == 1 and 0 < r < 2*a
            if i == 0:
                n = 2*((b+a)//(2*a))+1
                assert gcd(a, b) == 1 and a*n-b == r
                assert Q(a, b)-Q(1, n) == Q(r, int(c))
            assert all(symbol(-b*r, a*int(c), p) == 1 for p in (2, 11, 13))
            b = int(c)
        assert rem == ([0]*8 if i else [11, 1, 11, 10, 9, 8, 1, 5])
        assert (fees[2] == 13 if i else fees == [1]*8)
        assert Q(b-seed, seed**2).denominator == (13 if i else 1)
    print("Odd: both symbol laps pass; row-2 fees and reduced denominators 1 vs 13")


if __name__ == "__main__":
    coverage()
    signs()
    locals_test()
    grid()
    controls()
    sparse()
    stress()
    unlinked()
    odd()
    print("R14-RT-F PASS (finite checks; endpoint qualification required)")
