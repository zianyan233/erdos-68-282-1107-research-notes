# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


from itertools import product
from fractions import Fraction as Q
from math import sqrt


def literal_words():
    for family in ("M", "A", "E"):
        x, y = (1, 2) if family == "E" else (2, 3)
        labels = []
        for i in range(7 if family == "E" else 14):
            if family == "E":
                z,rem = divmod(y**4-1,x)
                assert not rem and x*z == y**4-1
                labels += [x*x+1,x**4+1]
            elif family == "A":
                z = x*y-1
                assert (z+1)//y == x
                labels += [x*x+1+(i%2)]
            else:
                z = x*y
                labels += [x*x+1+(i%2)]
            x,y = y,z
        # Work backwards to check exact ordinary inequality for each finite tail.
        r = Q(0)
        for n in reversed(labels[5:]):
            r += Q(1,n*n)
            assert r*n*n >= 1 and r*(n-1)**2 < 1
        print(family, "tail roots", len(labels)-5, "last bit length", labels[-1].bit_length())


def pole_paths(H, kind):
    """Explore valuation paths that never leave [-H,H] and have a central pole."""
    triples = set()
    for x, y in product(range(-H,H+1),repeat=2):
        for d in ((3,4,5) if kind == "E" else (1,2,3)):
            if kind == "E":
                if y > 0:
                    vals = [d*y-x]
                elif y == 0:
                    vals = list(range(-H, -x+1))
                else:
                    vals = [j*y-x for j in range(d+1)]
            else:
                p = x+d*y
                vals = [p, max(0,p)] if p != 0 else range(-H,1)
            triples.update((x,y,z) for z in vals if abs(z) <= H)
    pairs = set(product(range(-H,H+1),repeat=2))
    rounds = 0
    while any(x>0 or y>0 for x,y in pairs):
        good = [(x,y,z) for x,y,z in triples if (x,y) in pairs and (y,z) in pairs]
        pairs = {(x,y) for x,y,z in good} & {(y,z) for x,y,z in good}
        rounds += 1
        assert rounds < 40
    print(kind, "no surviving central pole, bounded-order pruning rounds", rounds)


def monomial_crossing():
    # Exact finite logarithmic boundary interpolation, verified against both recurrences.
    ds = [1,2,1,3,1,1,2,3]*8
    a,b = Q(2,7),Q(-1,3)
    # Affine dependence on the unknown second coordinate.
    pol = [(a,Q(0)), (Q(0),Q(1))]
    for i,d in enumerate(ds):
        p,q = pol[-2]
        u,v = pol[-1]
        pol.append((p+d*u+Q((-1)**i,8), q+d*v))
    h = (b-pol[-1][0])/pol[-1][1]
    path = [p+h*q for p,q in pol]
    assert path[0] == a and path[-1] == b
    assert max(map(abs,path)) <= 2
    assert all(path[i+2] == path[i]+d*path[i+1]+Q((-1)**i,8) for i,d in enumerate(ds))
    print("M mixed nonautonomous log crossing",len(ds),"steps")


def saddle_crossing():
    # Contraction check on a moving family near xy-1. Floats for this illustration only.
    t = (1+sqrt(5))/2
    lam = (t-sqrt(t*t+4*t))/2
    mu = (t+sqrt(t*t+4*t))/2
    N = 140
    path = [(0.,0.)]*(N+1)
    for _ in range(200):
        new = [[0.,0.] for i in range(N+1)]
        new[0][0],new[-1][1] = 0.01,-0.01
        for i,(s,u) in enumerate(path[:-1]):
            x,y = t+s+u,t+lam*s+mu*u
            c = 1+((-1)**i)*1e-5
            # Subtract the linear part and convert physical error to the eigenbasis.
            err = c*x*y-1-t-lam*lam*s-mu*mu*u
            new[i+1][0] = lam*s-err/(mu-lam)
            new[i][1] = (path[i+1][1]-err/(mu-lam))/mu
        path = new
    traj = [(t+s+u,t+lam*s+mu*u) for s,u in path]
    for i,(x,y) in enumerate(traj[:-1]):
        c = 1+((-1)**i)*1e-5
        assert abs(y-traj[i+1][0]) < 1e-12
        assert abs(c*x*y-1-traj[i+1][1]) < 1e-12
    assert max(abs(v-t) for p in traj for v in p) < .03
    print("A moving nonlinear saddle crossing",N,"steps")


if __name__ == "__main__":
    assert __debug__
    literal_words()
    pole_paths(12,"A")
    pole_paths(12,"E")
    monomial_crossing()
    saddle_crossing()

