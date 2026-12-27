# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Polynomial telescopes on x -> x^d; project a finite list to the quotient."""
from functools import lru_cache
from fractions import Fraction as F
import itertools
import random
import sys

p = 1000000007


def prod(a, b):
    c = [0] * (len(a)+len(b)-1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                if v: c[i+j] += u*v
    return tuple(c)


def quotient(a, b):
    assert b[-1] == 1
    c = []
    a = list(a)
    while len(a) >= len(b):
        q = a[-1]
        c.append(q)
        for j in range(len(b)): a[-j-1] -= q*b[-j-1]
        a.pop()
    assert not any(a)
    return tuple(c[::-1])


def cycle(n):
    return (-1,) + (0,)*(n-1) + (1,)


@lru_cache(None)
def phi(n):
    f = cycle(n)
    for i in range(1, n):
        if n % i == 0: f = quotient(f, phi(i))
    return f


def dicts(L):
    names = [i for i in range(1, L+1) if L%i == 0]
    for mask in range(1<<len(names)):
        s = tuple(i for j, i in enumerate(names) if mask>>j&1)
        P = (1,)
        for i in s: P = prod(P, phi(i))
        K = quotient(cycle(L), P)
        yield s, len(P)-1, [(j,z) for j,z in enumerate(prod(K,K)) if z]


def annihilator(d, L, coeff, k=3):
    assert not L%d
    M = L//d
    gen = random.Random(917)
    offset = 4*L
    out = []
    for _ in range(k):
        U = [gen.randrange(p) for _ in range(6*L)]
        for i in range(-(4*L//d), 2*M):
            u = coeff * U[d*i+offset]
            for j in range(2*d-2):
                u -= min(j+1,2*d-1-j) * U[i+j*M+offset]
            U[i+2*(d-1)*M+offset] = u % p
        out.append(U)
    return out


def sig(L, terms, a, U):
    return tuple(sum(z*V[4*L-2*a+j] for j,z in terms) % p for V in U)


def unit(v):
    t = next((u for u in v if u),0)
    if not t: return v
    h = pow(t,-1,p)
    return tuple((u*h)%p for u in v)


def run(d, L, scale):
    lam = scale**2
    U = annihilator(d, L, lam.numerator*pow(lam.denominator,-1,p)%p)
    table = {}
    total = 0
    for s, e, terms in dicts(L):
        for a in range(0, 2*L+1):
            r = e+a
            if r == 0: continue
            v = sig(L, terms, a, U)
            k = unit(v)
            if not any(k):
                print("single", d, L, scale, s, a, flush=True)
                continue
            for R, S, A, V in table.get(k, []):
                r1,r2=sorted((R,r))
                if 2*r2 < 3*r1 or 2*d*r1 < 3*r2: continue
                if 2*max(A,a)%d: continue
                print("pair", d, L, scale, S,A,s,a,R,r, next((-u*pow(w,-1,p))%p for u,w in zip(V,v) if w),flush=True)
            table.setdefault(k, []).append((r,s,a,v))
            total += 1
    return total

if __name__ == '__main__':
    d,Lmax = map(int, sys.argv[1:3])
    scale = [F(x) for x in sys.argv[3:]] or [F(1), F(d), F(1,2)]
    for L in range(d, Lmax+1, d):
        total = sum(run(d,L,c) for c in scale)
        print("done",d,L,total,flush=True)

