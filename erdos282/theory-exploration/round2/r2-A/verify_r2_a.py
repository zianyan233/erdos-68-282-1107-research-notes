# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""[EXACT COMPUTATION] Standalone arithmetic companion to the R2-A report."""
import sys
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, isqrt, comb, lcm

if not __debug__:
    raise RuntimeError("assertions must be enabled")
sys.dont_write_bytecode = True


class Form(tuple):
    """[EXACT COMPUTATION] Linear forms in unshifted lab coordinates."""
    def __add__(self, other):
        return Form(x + y for x, y in zip(self, other))

    def __neg__(self):
        return Form(-x for x in self)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, q):
        return Form(x * q for x in self)

    __rmul__ = __mul__

    def __truediv__(self, q):
        return self * Q(1, q)

    def __call__(self, pt):
        assert len(self) == len(pt) == 12
        return sum(x * y for x, y in zip(self, pt) if x)


axes = tuple(Form(int(i == t) for i in range(12)) for t in range(12))
j, w, y, k, a, b, c, u, h, z, l, r = axes
O = j * 0
s, v, U, e, P = j+w+y, j+k+w, j+h+c, b+c+z, a+w+z
B, S = h+l+a+e+u, v+y
X1, X2, n = h+l+a+u+v, k+l+b+U+y, k+l+b+P+y
a1, a2 = 2*(e-v), 2*(P-y)
G, F2 = 3*X1-2*X2, 3*X2-2*n
gamma, mu = 2*(X2-X1), 2*(n-X2)
calE, base = w+z+y-gamma-2*j, a1+j+k-z
L0, L1, L2 = 2*calE/9, (10*calE-mu)/36, (10*calE-2*mu)/29
D0 = calE-3*L1
g = P-U
core = l+a2-B
floor1, floor2 = y-g, b+u-2*(j+w)
joint = tuple(core+i+t for i in (O, floor1) for t in (O, floor2))
rational = tuple(core+i+t for i in (O, y+2*U-P) for t in (O, floor2))


def rotated(M, X, Y, T):
    """[EXACT COMPUTATION] Same angular argument in any dictionary direction."""
    return tuple(l+2*(X-M)-B+i+t for i in (O, M+Y-X) for t in (O, T-2*(s-M)))


assert rotated(y,P,U,b+u) == joint
rotW = rotated(w,b+y+z,h+u+j,c+a)
rotJ = rotated(j,b+c+y,a+u+w,z+h)
square_gap = e-a2-2*u
F = (0,1978537,2804050,0,0,0,584334,0,0,1978537,0,241179)
FEND = F[:10]+(841157,F[-1])
SHIFT = (0,3208251,4584950,0,0,0,995236,0,0,3208251,1535619,381463)
POSK = (0,13,19,1,0,0,4,0,0,14,0,1)
FULL = (22610,53740,66465,0,0,0,25450,0,0,71533,0,9885)
EDGE = (0,45480882,65711170,0,0,0,2510153,0,0,54837458,0,0)
OLD = (0,1002486,1448398,0,0,0,55331,0,0,1190582,0,0)
THETA = Q(57347611,166029510)


def cubic(two):
    """[EXACT COMPUTATION] OR alternatives, left minus right."""
    limits = [base, base+calE/4, base+(14*calE-mu)/48, base+calE/3-a1/2]
    if two:
        limits.append(base+calE/12+3*L2/4)
    return [r-q for q in limits] + [2*mu-3*calE if two else 43*mu-70*calE]


def menus():
    """[EXACT COMPUTATION] Rebuild notes 03 Sections 5-8, 04 and 05.
    No imports of project scripts. Singletons and ORs are both tuples.
    """
    m = {}

    def add(name, *forms):
        assert name not in m and forms
        m[name] = tuple(dict.fromkeys(forms))

    def bound(name, *limits):
        add(name, *(r-q for q in limits))

    for key, f in (("G", G), ("F", F2), ("order1", X1-X2), ("order2", X2-n),
                   ("size1", -a1), ("size2", -a2)):
        add(key, f)
    bound("P1", a1+a2-e)
    bound("P2", j+w+P-2*y)
    bound("step", v-y/2-u, -v-y/2)
    bound("reverse", a1)
    bound("first", v)
    bound("second", a2)
    bound("back", a2-v, a2+v-e)
    bound("spacing", a1-e, a1+v-gamma)
    triples = (("V", y, P, U, b+u, O, e, b, (z,c)),
               ("W", w, b+y+z, h+u+j, c+a, h+u, a+u+z, c, (z,u)),
               ("J", j, b+c+y, a+u+w, z+h, u, h+u+c, z, (c,u)))
    for tag, M, X, Y, T, content, omit, lock, res in triples:
        d = s-M
        add("size"+tag, M-X)
        add("order"+tag, Y-X)
        bound("norm"+tag, a1+2*(X-M)-omit)
        bound("crt"+tag, d-lock, -d)
        bound("hyper"+tag, a1+k+M)
        for i, loss in enumerate(res):
            bound("res"+tag+str(i), a1+k+M-loss)
        for name, costs in (("div", (O,)), ("pell", (X-2*M,)),
                            ("interval", (-M, M-X)), ("half", (-M/2,)),
                            ("lat", (-M, M-X-Y+content))):
            bound(name+tag, *(d+q for q in costs))
            bound(name+"+"+tag, *(d+q-t for q in costs for t in (T, 2*d)))

        # [EXACT COMPUTATION] Gaussian menus (04:15-16, 05:30-33).
        gap, height = X-Y, 4*X-2*M

        def gaussian(key, widths=(), extra=(), guards=()):
            costs = [O, height/6, (M+gap/3)/2, X-M, *extra]
            for lam in widths:
                costs += [lam, (height-gap+3*lam)/6, (height-2*gap+4*lam)/6]
            add(key+tag, *(r-d+X-q+t for q in costs for t in (T, 2*d)), *guards)

        gaussian("HB", extra=((height-gap)/3, (height-2*gap)/2))
        for deg in (1, 2):
            num = 3*(deg+1)
            price = num*(M+deg*(X-M))
            widths = []
            for i in range(3, num+1):
                for t in range(i+1):
                    d2 = num-i-t
                    if 0 <= d2 <= min(t, 3*(deg-1)):
                        den = sum(comb(val, 2) for val in (i,t,d2))
                        widths.append((price-(t+2*d2)*gap)/den)
            gaussian("HB2"+str(deg), widths)
        knots = (0, Q(7,10), Q(8,11), Q(11,15), Q(4,5), 1)
        for ix, q in enumerate((Q(5,7), Q(16,25))):
            C = 3*(q*M+(X-M)/q)/4
            widths = [(i+t)*C-i*t*gap for i,t in zip(knots,knots[1:])]
            gaussian("Gaus"+str(ix), widths, guards=(gap-C,))

    bound("resVlat", a1+k+y-z-c, a1+k+y-z-c+j+w+2*u-2*y)
    line = (calE+2*j)/3
    add("line", r-base-line, r-base, mu-2*line)
    for name, t, loss in (("E",b,O), ("t",z,O), ("K",c,a)):
        bound("R"+name, s+k-t, s-k+2*loss)
        bound("Rpell"+name, a1+s-t)
    for key, lam in (("conic", 4*(calE+2*j)/15), ("modJ", 4*calE/15)):
        add(key, r-base-lam, r-base, mu-5*lam)
    bound("inverse", *(j+w-z+i+t for i in (O,y-2*j-(12*w-7*z)/36,y-2*j-4*w/42)
                       for t in (O,z-2*w)))
    for tag, M, X, Y, Z in (("JV",j,c,w,z), ("WV",w,z,j,c)):
        D, off = X+Y-2*M, M+y-X-Z

        def fiber(key, limits):
            bound(key+tag, *(off+q+t for q in limits for t in (O,Z-2*y)))

        for d in range(1,7):
            alpha = (2*d*y-(d+1)*Z)/(d*(d+1))
            fiber("L"+str(d), (O,D/2,D-alpha,D-Y))
            fiber("slope"+str(d), (O,D-Y,D-alpha))
            if d in (2,3):
                q, rho = Q(7,10), Q(d,2*d+1)
                L = q*(2*y-Z)-Q(2,3)*q*q*y
                fiber("proj"+str(d), (O,D-Y,D-L,rho*(D-alpha),D-L+rho*(L-alpha)))
    return m


def feasible(pt, menu):
    assert min(pt[:-1]) >= 0 and n(pt) > 0 and S(pt) > 0
    for name, rows in menu.items():
        assert min(f(pt) for f in rows) <= 0, (name, pt, [f(pt) for f in rows])


def dual_at(rows):
    """[EXACT COMPUTATION] Fraction-free dictionary, n <= 1, r = r+ - r-.
    Only unshifted coefficient certificates are accepted (note 05 Section 6).
    """
    forms = list(rows.values()) + [n]
    scales = [lcm(*(t.denominator for t in f)) for f in forms]
    sizes = len(forms)
    tab = [[int(d*q) for q in (*f, -f[-1])] + [int(i == sizes-1)]
           for i, (d, f) in enumerate(zip(scales, forms))]
    cost = 4*n-B
    tab.append([*map(int, -cost), cost[-1], 0])
    free = list(range(13))
    basic = list(range(13, 13+sizes))
    den = 1
    for _ in range(1000):
        entering = [t for t in range(13) if tab[-1][t] < 0]
        if not entering:
            break
        col = min(entering, key=free.__getitem__)
        leaving = [i for i in range(sizes) if tab[i][col] > 0]
        idx = min(leaving, key=lambda i: (Q(tab[i][-1],tab[i][col]), basic[i]))
        row = tab[idx]
        scale = row[col]
        for i, line in enumerate(tab):
            if i == idx:
                continue
            mult = line[col]
            if not mult and scale == den:
                continue
            nums = [scale*t - mult*q for t, q in zip(line,row)]
            assert all(t % den == 0 for t in nums)
            tab[i] = [t//den for t in nums]
            tab[i][col] = -mult
        row[col], den = den, scale
        basic[idx], free[col] = free[col], basic[idx]
    else:
        raise AssertionError("pivot budget")
    primal = [Q(0)]*13
    for i, label in enumerate(basic):
        if label < 13:
            primal[label] = Q(tab[i][-1], den)
    assert min(primal) >= 0
    minus = primal.pop()
    primal[-1] -= minus
    optimum = Q(tab[-1][-1], den) - 4
    assert n(primal) <= 1 and all(q(primal) <= 0 for q in rows.values())
    assert cost(primal) == optimum+4
    names = list(rows)
    dual = {names[t-13]: Q(scales[t-13]*tab[-1][i], den)
            for i,t in enumerate(free) if 13 <= t < 13+len(rows) and tab[-1][i]}
    assert all(t > 0 for t in dual.values())
    surplus = sum((d*rows[key] for key,d in dual.items()), O) + optimum*n+B
    assert min(surplus) >= 0 and surplus[-1] == 0
    return optimum, primal, dual


def threshold(m):
    """[EXACT COMPUTATION] Audit a lower bound by covering *every* OR branch."""
    rows = {name: fs[0] for name,fs in m.items() if len(fs) == 1}
    rows["nonneg"] = -r
    ors = {name: fs for name,fs in m.items() if len(fs) > 1}
    nodes, weights = 0, []

    def walk(node, path):
        nonlocal nodes
        nodes += 1
        val, point, dual = dual_at(node)
        if val <= -THETA:
            weights.append(dual.get("nonneg", Q(0)))
            return
        gap,key = max((min(f(point) for f in fs), name) for name,fs in ors.items())
        assert gap > 0 and key not in path
        for i,f in enumerate(ors[key]):
            tag = key+":"+str(i)
            assert tag not in node
            walk({**node, tag:f}, path+(key,))

    walk(rows, ())
    assert (nodes,len(weights),max(weights)) == (97,87,Q(7095,53))
    feasible(EDGE,m)
    assert r(EDGE) == 0 and Q(B(EDGE),n(EDGE)) == THETA
    print("[EXACT COMPUTATION] two-error threshold", THETA, "nodes/leaves",
          nodes, len(weights), "max -r multiplier", max(weights))


def determinant_checks():
    """[EXACT COMPUTATION] All noisy budgets on the three affine pieces."""
    powers = sorted(i+j0-1 for j0 in range(1,4) for i in range(4-j0))
    assert powers == [0,1,1,2,2,2]
    budgets = [comb(10-i,2)+sum(powers[:i]) for i in range(7)]
    assert budgets == [45,36,29,23,19,16,14]
    knots = (Q(3,2), Q(70,43), Q(2))
    for idx, (lo,hi) in enumerate(zip(knots,knots[1:])):
        for t in (lo,hi):
            lambdas = Q(2,9), (10-t)/36, (10-2*t)/29
            lam = lambdas[2-idx]
            assert lam == max(lambdas)
            assert all(d*lam+i*t >= 10 for i,d in enumerate(budgets))
            assert 0 < 3*lam < 1 and t > 2*lam and t > Q(2,3)
    assert all(2*i+Q(2,9)*d >= 10 for i,d in enumerate(budgets))
    assert L0+(calE-3*L0)/12 == calE/4
    assert L1+(calE-3*L1)/12 == (14*calE-mu)/48
    assert L2+(calE-3*L2)/12 == calE/12+3*(10*calE-2*mu)/116
    assert [f(OLD) for f in cubic(False)] == [703728,43983,Q(184783,8),67495,-883218]
    assert min(f(OLD) for f in cubic(True)) == Q(651438,29)
    assert [f(EDGE) for f in cubic(True)] == [31104000,966843,Q(154597,8),2787853,0,29586864]


def gate():
    """[EXACT COMPUTATION] Interior margins certified on a whole closed tube."""
    # [EXACT COMPUTATION] Disk, determinant, two chart spacings and ratio lock.
    assert g == n-X2 and a2 == 2*(P-y)
    assert P+U-a2-y == floor1
    assert (floor1-y)-(-y) == y+U-P
    assert (b-u)-(2*(j+w)-2*u) == floor2
    assert (2*U-2*y-(P-y))-(-2*y) == y+2*U-P
    assert B+base == l+a+b+c+h+u+j+k+a1
    assert 8**2 * 2**2 < 2 * 16**2
    assert 16*Q(1,2)**4 == 1
    assert (G(F),G(FEND)) == (-841157,0)
    for pt in (F,FEND):
        assert tuple(q(pt) for q in (P,U,g,g-y,a1,a2,B-l,calE,mu,base)) == (
            3957074,584334,3372740,568690,1168668,2306048,2562871,3941430,6745480,-809869)
        assert max(f(pt) for f in joint) == -256823
        assert max(f(pt) for f in rational) == -241179
        assert (y+2*U-P)(pt) == 15644
        assert (L1(pt),D0(pt)) == (Q(8167205,9),Q(3657085,3))
        assert (base+L1)(pt) == Q(878384,9)
        assert (base+L1+D0/12)(pt) == Q(2390207,12)
        assert (base+calE/3-a1/2)(pt) == -80393
        assert square_gap(pt) == 256823
        assert (core+D0/12)(pt) == -Q(5588543,36)
        assert (a2+D0/12)(pt) == Q(86674813,36)
        assert (base+L1-core)(pt) == Q(3189791,9) > Q(2390207,12)
        assert (a2-L1)(pt) == Q(12587227,9) < (a1+c)(pt) == 1753002
        assert (j+w+y+c)(pt) == 5366921 > 2*(B-l)(pt)
        assert a2(pt) == 4*w(pt)-2*y(pt)
    tests = [calE,43*mu-70*calE,2*calE-mu,L1-L0,L1-L2,D0,
             -floor1,-floor2,square_gap,-core-y/12,-core-D0/12-y/20]
    margins = []
    for f in tests:
        assert f[-1] == 0
        margin = min(f(F),f(FEND))-1000*sum(abs(t) for t in f)
        assert margin > 0
        margins.append(margin)
    assert margins[-3:] == [245823,Q(26471,2),Q(174553,36)]
    assert min((3*y-n)(pt) for pt in (F,FEND)) > 1000*sum(abs(t) for t in 3*y-n)
    assert Q(1,20)-Q(3,600) > Q(1,25)
    assert Q(1,25) < Q(1,20) < Q(1,12)
    print("[EXACT COMPUTATION] F: joint r", core(F), "weighted", (core+D0/12)(F),
          "square gap", square_gap(F), "tube margins", *margins[-3:])


def witnesses():
    """[EXACT COMPUTATION] Check eligibility before applying the new cut."""
    m = menus()
    for pt in (F,FEND):
        feasible(pt,m)
        assert all(any(f(F) <= 0 and f(FEND) <= 0 for f in fs) for fs in m.values())
    feasible(OLD,m)
    feasible(OLD,{"one":cubic(False)})
    m["two"] = cubic(True)
    threshold(m)
    m["one"] = cubic(False)
    survivor = (0,13,18,0,0,0,3,0,0,14,0,1)
    table = [(SHIFT,4203487,3663104,836316,-540383,Q(381463,7793201)),
             (POSK,18,16,4,-2,Q(1,33)),
             (survivor,17,18,6,1,Q(1,31)),
             (FULL,96983,117616,10748,20633,Q(659,9521)),
             (EDGE,57347611,69214340,32097017,11866729,0)]
    for pt, budget, amount, gap, cap, ratio in table:
        feasible(pt,m)
        assert ((B-l)(pt),a2(pt),(g-y)(pt)) == (budget,amount,gap)
        assert Q(r(pt),S(pt)) == ratio
        assert max(q(pt) for q in joint) == cap == amount-budget
        assert max(q(pt) for q in rational) >= cap
        if pt in (SHIFT, POSK):
            assert cap < 0 < r(pt)
        else:
            feasible(pt,{tag:[r-f for f in caps] for tag,caps in
                         (("joint",joint),("rational",rational),("W",rotW),("J",rotJ))})
    assert [(max(f(pt) for f in rotW),max(f(pt) for f in rotJ))
            for pt in (survivor,FULL,EDGE)] == [(21,25),(71533,41627),(92787881,79095035)]
    assert j(survivor) == 0 and k(POSK) > 0 and j(FULL) > 0
    print("[EXACT COMPUTATION] witness caps (shift, k>0, replacement, full, small):",
          *(row[4] for row in table))


class Poly(dict):
    """[EXACT COMPUTATION] Sparse polynomial over Z; keys are sorted letters."""
    def __add__(self, other):
        out = Poly(self)
        for t,val in other.items():
            out[t] = out.get(t,0)+val
            if not out[t]:
                del out[t]
        return out

    def __neg__(self):
        return Poly({t:-val for t,val in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if isinstance(other,int):
            other = Poly({"":other})
        out = Poly()
        for key,v0 in self.items():
            for t,v1 in other.items():
                out += Poly({"".join(sorted(key+t)):v0*v1})
        return out

    __rmul__ = __mul__

    def __pow__(self, degree):
        out = Poly({"":1})
        for _ in range(degree):
            out *= self
        return out

    def diff(self, t):
        return Poly({key.replace(t,"",1):key.count(t)*v
                     for key,v in self.items() if t in key})


def rank(mat):
    basis = {}
    for row in mat:
        vec = list(map(Q,row))
        for i in range(len(vec)):
            if not vec[i]:
                continue
            if i not in basis:
                basis[i] = [p/vec[i] for p in vec]
                break
            vec = [p-vec[i]*q for p,q in zip(vec,basis[i])]
    return len(basis)


def identities():
    """[EXACT COMPUTATION] Coefficient checks, not numerical interpolation."""
    def letters(names):
        return [Poly({t:1}) for t in names]

    A,B0,C,D0_,M,H0 = letters("abcdmh")

    def pair(x,y0):
        return M*(x*x-y0*y0)-2*H0*x*y0, H0*(x*x-y0*y0)+2*M*x*y0

    x1,t1 = pair(A,B0)
    x2,t2 = pair(C,D0_)
    dot, det = A*C+B0*D0_, B0*C-A*D0_
    norm = M*M+H0*H0
    assert dot**2+det**2 == (A*A+B0*B0)*(C*C+D0_*D0_)
    assert x1**2+t1**2 == norm*(A*A+B0*B0)**2
    assert x1*x2+t1*t2 == norm*(dot**2-det**2)
    assert t1*x2-t2*x1 == 2*norm*dot*det

    W,V,t,K,D,E,H,J,u0 = letters("WVtKDEHJu")
    N0 = (E*K*t*V)**2+(D*u0*t*W)**2+(H*u0*K*J)**2
    NW, NV = (E*t*V)**2+(H*u0*J)**2, (D*t*W)**2+(H*K*J)**2
    assert N0 == (E*K*t*V)**2+u0**2*NV
    assert N0 == K**2*NW+(D*u0*t*W)**2
    assert NW*NV == (E*D*t**2*W*V)**2+(H*J)**2*N0
    one = Poly({"":1})
    assert (K+t)**2-K**2 == t*(2*K+t)
    # [EXACT COMPUTATION] Dense family: positive coefficients after x = 2+t.
    xx = 2*one+t
    assert min((2*(xx**4-one)-xx**3).values()) > 0
    assert min((xx*(2*xx-one)-2*(xx-one)**2).values()) > 0
    assert 2*2 < 5

    # [EXACT COMPUTATION] Split test: equality and Jacobian ideal in degree 4.
    Lp = 13*W-5*V-t
    lifted = 3*W*V+t*Lp
    cubic0 = -6*W*V*Lp-t*(W**2+V**2+Lp**2)
    phi = 9*W**2*V**2-t**2*(W**2+V**2)
    assert phi-lifted**2 == t*cubic0
    quadratics = (W**2,V**2,t**2,W*V,W*t,V*t)
    jac = [cubic0.diff(name)*mon for name in "WVt" for mon in quadratics]
    keys = sorted(set().union(*jac))
    assert len(keys) == 15 and rank([[p.get(key,0) for key in keys] for p in jac]) == 15


def greedy(xs):
    assert all(x0 >= 2 for x0 in xs) and all(x0 < x1 for x0,x1 in zip(xs,xs[1:]))
    rem = Q(0)
    for x0 in reversed(xs):
        rem += Q(1,x0*x0)
        assert Q(1,x0*x0) <= rem < Q(1,(x0-1)**2)
    return rem


def exact(numer, denom):
    res, left = divmod(numer, denom)
    assert left == 0
    return res


def split_example():
    t,W,V,K = 14,5,13,1
    qV = exact((t*W)**2+K*K,V*V)
    qW = exact((t*V)**2+1,W*W)
    A = exact((K*t)**2+qV,W*W)
    assert (A,qV,qW) == (9,29,1325) and qV*qW == t**4+A
    assert K*K*((t*V)**2+1) == W*W*(A*V*V-t*t)
    Lp = 13*W-5*V-t
    assert 3*W*V+t*Lp == -1 and -6*W*V*Lp-t*(W*W+V*V+Lp*Lp) == 0
    xs = W,K*V,t*W*V
    assert xs == (5,13,910)
    assert greedy(xs) == Q(A,(K*t)**2) and gcd(A,K*t) == 1
    assert greedy(xs[1:]) == Q(qV,(K*W*t)**2) and gcd(qV,K*W*t) == 1
    assert qV == 2*K*t+1
    print("[EXACT COMPUTATION] split: A1=9 qV=29 qW=1325; Jacobian rank 15")


def orientations():
    """[EXACT COMPUTATION] Independently enumerate a finite unit V-square list."""
    fibers, by_norm = {}, {}
    hits = 0
    for V in range(1,97,2):
        dirs = [(a0,b0) for a0 in range(1,isqrt(V)+1) for b0 in range(isqrt(V)+1)
                if a0*a0+b0*b0 == V and gcd(a0,b0) == 1]
        for x in range(2,257):
            for T in range(1,min(x,65)):
                if (x*x+T*T) % (V*V) or gcd(x,T) != 1 or gcd(x*T,V) != 1:
                    continue
                lifts = []
                for a0,b0 in dirs:
                    f0,g0 = a0*a0-b0*b0,2*a0*b0
                    re,im = x*f0+T*g0, T*f0-x*g0
                    if re % (V*V) or im % (V*V):
                        continue
                    i0,j0 = re//(V*V),im//(V*V)
                    assert (i0*f0-j0*g0, i0*g0+j0*f0) == (x,T)
                    assert (i0*i0+j0*j0)*V*V == x*x+T*T
                    lifts.append((i0,j0,a0,b0))
                assert len(lifts) == 1
                i0,j0,a0,b0 = lifts[0]
                hits += 1
                key = (i0,j0,V.bit_length()-1,x.bit_length()-1,T.bit_length()-1)
                fibers.setdefault(key,[]).append((a0,b0,x,T,V))
                norm = i0*i0+j0*j0
                by_norm.setdefault(norm,set()).add((i0,j0))
                assert (norm*V*V-x*x) == T*T and gcd(x,V) == 1
    for norm, values in by_norm.items():
        tau = sum(1+(d*d != norm) for d in range(1,isqrt(norm)+1) if norm%d == 0)
        assert len(values) <= 4*tau

    pairs = short = 0
    for (re,im,Y,X,Z), points in fibers.items():
        if X-Z-Y >= 4:
            assert len(points) == 1
            short += 1
        for (a0,b0,x,T,V),(a3,b3,x3,T3,V3) in combinations(points,2):
            pairs += 1
            det, dot = abs(a0*b3-a3*b0), a0*a3+b0*b3
            assert 2*dot*dot > V*V3
            assert 2*(re*re+im*im)*abs(dot)*det == abs(x*T3-T*x3)
            assert 0 < det*2**X < 16*2**(Y+Z)
            if (a0 >= b0) == (a3 >= b3):
                pivots = max(a0,b0)*max(a3,b3)
                assert 2**Y <= 2*pivots < 4*2**Y
                assert Q(1,2**(Y+1)) <= Q(det,pivots) < Q(32*2**Z,2**X)
    assert (hits,pairs,short) == (9607,2,1622)
    print("[EXACT COMPUTATION] finite lifts / same-bin pairs / thin fibers", hits,pairs,short)


def families():
    """[EXACT COMPUTATION] Note 02, a small Pell edge, and T-C Section 4.5."""
    t,U0 = 5,1
    for i in range(1,30):
        assert t*t+1 == 26*U0**2
        d = 4*t*t+3
        zz = t*d
        L = 4*zz*zz+3
        b0 = zz*L
        gg = 2*U0*(4*t*t+1)*(4*zz*zz+1)
        assert zz*zz+1 == (t*t+1)*(4*t*t+1)**2
        assert 2*(b0*b0+1) == 13*gg*gg
        num,den = (36*t*t+1)*L*L+234,36*b0*b0
        rem = greedy((d,6*zz,gg,gg*b0))
        assert rem == Q(num,den)
        assert (num-81*d) % (d*d) == 0 and gcd(num,d*d) == d*gcd(d,81)
        assert gcd(num,den) % d == 0 and (rem*(6*b0)**2).denominator == 1
        if i == 1:
            assert rem.denominator == 104335256760414300
        if i == 29:
            assert t == 876768728709462987643125734145262226733982861942779707285
            assert d % 361 == 0 and gcd(num,den) == d
            assert (rem*exact(6*b0,19)**2).denominator == 1
        t,U0 = 51*t+260*U0,10*t+51*U0

    assert [x for x in range(59) if (36*x+29)%59 == 0] == [50]
    assert pow(50,29,59) == 58
    for s0 in range(1,501):
        x = s0*s0
        v0,f,A = 16*x*x+12*x+1,16*x*x+20*x+5,9*x*x+9*x+1
        b0 = s0*f
        assert b0*b0+1 == (x+1)*v0*v0
        M1 = 3*s0*b0
        M2 = M1*v0
        xs = (v0,M1,b0*v0)
        assert greedy(xs) == Q(A,M1*M1) and gcd(A,M1) == 1
        assert greedy(xs[1:]) == Q(v0*v0+9*x,M2*M2) and gcd(v0*v0+9*x,M2) == 1

    x,V = 1,1
    for _ in range(32):
        assert x*x+1 == 2*V*V and gcd(x,V) == 1
        x,V = 3*x+4*V,2*x+3*V
    for t in (31,32,33):
        assert greedy((5,35,7*t)) == Q(2*t*t+1,(7*t)**2)
        assert gcd(2*t*t+1,7*t) == gcd(t*t+25,35*t) == 1

    # [EXACT COMPUTATION] Growing Pell ladder, k=0,...,4.
    for depth in range(5):
        for seed in (5,515,52525):
            tt = seed
            uu = isqrt((tt*tt+1)//26)
            assert tt*tt+1 == 26*uu**2
            roots,prod = [],1
            for step in range(depth):
                d = 4*tt*tt+3
                assert gcd(prod,d) == 1
                roots.append(3**(depth-1-step)*d)
                prod *= d
                tt,uu = tt*d,uu*(4*tt*tt+1)
            L = 4*tt*tt+3
            b0,gg = tt*L,2*uu*(4*tt*tt+1)
            assert 2*(b0*b0+1) == 13*gg*gg
            rem = greedy(roots+[6*tt,gg,gg*b0])
            num = rem*36*9**depth*b0*b0
            assert num.denominator == 1 and gcd(num.numerator,prod**2) == prod

    assert Q(1,625**2)+Q(1,(625*7)**2) >= Q(1,624**2)
    for length in range(3,8):
        prefix = [5]
        while len(prefix) < length-1:
            prefix.append(prefix[-1]**2)
        end = prefix[-1]
        A = sum((end//m)**2 for m in prefix)
        assert A % 25 == 1 and 7**2 % 25 == 24
        for i in range(7):
            q = end+25*i+7
            assert q % 25 == 7 and q >= end
            rem = greedy(prefix+[end*q])
            assert rem == Q(1+q*q*A,(end*q)**2)
            assert gcd(q,1+q*q*A) == 1 and (1+q*q*A) % 25 == 0
            assert rem.denominator % (q*q) == 0
            assert (end*q//5)**2 % rem.denominator == 0
    print("[EXACT COMPUTATION] Chebyshev 29; quintic 500; Pell 32; cross-prime 3;"
          " ladder 15; dense 35")


def word_scan():
    """[EXACT COMPUTATION] Reconstruct small triples from ordinary tails."""
    def minimal(xs):
        M = lcm(*xs)
        A = sum((M//x)**2 for x in xs)
        for p in range(2,max(xs)+1):
            if p*p > A:
                break
            while M%p == 0 and A%(p*p) == 0:
                M //= p
                A //= p*p
        assert all(M%p or A%(p*p) for p in range(2,min(isqrt(A),max(xs))+1))
        return M,A

    def step(M,Mnext,x):
        f = gcd(M,Mnext)
        u0,v0 = M//f,Mnext//f
        d = exact(x,u0*v0)
        return d,exact(f,d),u0,v0

    def check(x1,x2,end):
        M1,A1 = minimal((x1,x2,end))
        M2,A2 = minimal((x2,end))
        d1,e1,u0,v1 = step(M1,M2,x1)
        d2,e2,U0,V = step(M2,end,x2)
        J = gcd(v1,U0)
        R,H = gcd(v1//J,d2),gcd(U0//J,d1)
        L = gcd(d1//H,d2//R)
        W,K = exact(v1,J*R),exact(U0,J*H)
        D,E = exact(d1,H*L),exact(d2,R*L)
        t = exact(e2,D*W)
        assert E*K*t == e1 and e2 > U0
        assert gcd(J*W,V) == gcd(J,W) == gcd(E,u0) == gcd(K,D) == gcd(t,H) == 1
        assert gcd(e2*U0,V) == gcd(e2,U0) == 1
        assert gcd(E*K*V*D*u0*W,J) == gcd(E*t*V*H*u0*J,W) == 1
        assert ((E*K*V)**2+(D*u0*W)**2) % J**2 == 0
        qW = exact((E*t*V)**2+(H*u0*J)**2,W**2)
        for mod, num, den in ((J**2,D*W,K*V), (W**2,H*J,t*V)):
            if mod > 1:
                ratio = E*pow(u0,-1,mod) % mod
                assert (ratio**2+(num*pow(den,-1,mod))**2) % mod == 0
        assert e2**2+U0**2 == V*V*A2
        assert e1**2+A2*u0**2 == A1*(R*J*W)**2
        assert qW*A2 == A1*R**2*H**2*J**4+(E*D*t*t)**2
        if isqrt(A1)**2 == A1:
            diff = isqrt(A1)*R*J*W-e1
            assert diff >= 1 and A2*u0**2 == diff*(2*e1+diff) >= 2*e1+1
        return V

    count = 0
    for x1,x2,end in combinations(range(2,113),3):
        if (x2*x2+end*end)*(x2-1)**2 >= (x2*end)**2:
            continue
        if ((x2*end)**2+(x1*end)**2+(x1*x2)**2)*(x1-1)**2 >= (x1*x2*end)**2:
            continue
        check(x1,x2,end)
        count += 1
    assert count == 9401
    assert check(5,13,910) == 13 and check(13,119,5304) == 17
    assert check(5,25,5450) == 5
    print("[EXACT COMPUTATION] reconstructed greedy triples", count, "+ 3 targeted")


def lift():
    """[EXACT COMPUTATION] Suffix attachment and all adjacent-Pell rows."""
    assert B(EDGE) == 57347611 and n(EDGE) == 166029510
    assert G(EDGE) == 0 and F2(EDGE) < 0 and 4*w(EDGE) > 3*B(EDGE)
    assert min((a1+a2)(EDGE),(c+a2)(EDGE)) >= B(EDGE)
    assert Q(1,4) < Q(2,7) < THETA < Q(8,9)
    assert 16*THETA/3*Q(3,4)**3 < 1
    for length in range(3,81):
        k0 = length-3
        L = length-1
        H = Q(2**k0+1,2)
        scale = H/B(EDGE)
        m = [Q(1)]
        xs,ss,qs = [],[],[]
        for _ in range(k0):
            xs.append(m[-1]-Q(1,2))
            ss.append(Q(1,2))
            qs.append(0)
            m.append(m[-1]+xs[-1])
        assert m[-1] == H
        xs.extend(f(EDGE)*scale for f in (X1,X2,n))
        qs.extend([0,c(EDGE)*scale])
        m.extend([(B+w)(EDGE)*scale,n(EDGE)*scale])
        ss.extend([m[-3]-xs[-3],m[-2]-xs[-2],0])
        assert H >= 1 and xs[-1] == H/THETA and min(ss) >= 0
        weight = [2**(L-i) for i in range(1,L+1)]
        lam = [Q(weight[min(i+1,L)-1],2) if i%2 else Q(0) for i in range(1,L+1)]
        for i in range(L):
            assert 3*xs[i] <= 2*xs[i+1]
            assert m[i+1] == m[i]+xs[i]-2*qs[i]
            assert 2*m[i] >= 2*ss[i+1]+2*qs[i]
            assert sum(qs[:i+1])+2*(ss[i]+ss[i+1]) >= (1 if i < k0 else H)
            assert 2*(lam[i]+(lam[i-1] if i else 0)) <= weight[i]
            assert lam[i] <= weight[i] and sum(lam[i:]) <= 2*weight[i]
        D = 2**L-sum(lam)
        upper = 2*THETA/(2**k0+1)
        prefix = 3*Q(2,3)**length
        assert Q(1,2**L) <= 1/D <= upper < prefix
        assert upper/prefix <= 16*THETA/3*Q(3,4)**length
    print("[EXACT COMPUTATION] suffix attachment and prefix gap: lengths 3..80")


if __name__ == "__main__":
    identities()
    gate()
    determinant_checks()
    witnesses()
    orientations()
    split_example()
    word_scan()
    families()
    lift()
    print("[EXACT COMPUTATION] R2-A checks passed.")

