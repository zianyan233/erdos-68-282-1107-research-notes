# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Unnormalized integer-coordinate check; test exact images rather than assuming finite-field separation."""
from fractions import Fraction as F
from math import gcd,prod,lcm,comb
from pathlib import Path
import ast
if not __debug__:raise RuntimeError("assertions required")
archive=Path(__file__).resolve().parents[4]/"math-sprint-20261215/sync-erdos282-odd-greedy-notes/updates/2026-12-21/atg-witt-jets-and-carries/experiments/residues.py"
words=ast.literal_eval(next(s for s in archive.read_text().splitlines() if s.startswith("WORDS =")).split("=",1)[1])
assert words==((8,11,16,13,16,11,8,13),(19,20,29,20,19,34,25,34),(16,19,32,29,26,23,34,29),(23,24,25,36,23,30,37,30),(24,35,36,37,40,27,32,37))
tests=0;coll=None
for a in words:
    for s in range(8):
        portraits=[]
        for age in range(1,10):
            i=(s-age)%8
            b=-F(a[(i+1)%8],2)
            for j in range(age):
                k=(i+j)%8
                b=b*(b+a[(k+1)%8])/a[k]
            assert b<0
            portraits.append(b/a[s])
        assert len(set(portraits))==9
        assert min(portraits[1:])>-F(27,100)
        assert max(portraits[:2])<-F(12,100)
        assert min(portraits[5:])>-F(12,100)
        assert all(2*F(a[i],a[(i+1)%8])*F(27,100)<1 for i in range(8))
        for p in (3,5,7,11,13,17,19,23,29,31,37,43,73,127):
            if prod(a)%p==0:continue
            if len({r.numerator*pow(r.denominator,-1,p)%p for r in portraits})<9:
                coll=coll or (a[0],s,p)
            def lap(b):
                for j in range(8):
                    i=(s+j)%8
                    b=b*(b+a[(i+1)%8])*pow(a[i],-1,p)%p
                return b
            ls=[lap(b) for b in range(p)]
            image=set(ls)
            for b in range(p):
                seen=set()
                while b not in seen:
                    seen.add(b);b=ls[b]
                assert len(seen)<=1+len(image)
                tests+=1
assert coll
print("PASS: raw critical orbits 40 x 9, finite orbit-image tests",tests,"small-prime collision",coll)
acc=1;vals=[1]
for r in range(1,401):
    acc=lcm(acc,r);vals.append(acc)
for j in range(1,201):assert comb(2*j,j)%(vals[2*j]//vals[j])==0
# enumerate fixed masks of all full binary tree automorphisms recursively.
counts=[1];total=1
for h in range(1,5):
    masks=[a|(b<<(2**(h-1))) for a in counts for b in counts]+[0]*(total*total)
    prob=F(sum(bool(t) for t in counts),total)
    total*=2*total
    assert F(sum(bool(t) for t in masks),total)==prob-prob*prob/2
    counts=masks
print("PASS: lcm quotients 1..200, binary fixed-leaf recurrence through height 4")
