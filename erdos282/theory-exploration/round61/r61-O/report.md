SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R61-O | A density obstruction for isolated lane changes

This is a structural alternative, **not** an unconditional enlargement of [R60](../../round60/r60-O/report.md). Use the capped unbounded odd greedy setting and the prime-pair parameters of [R54 §§1–2](../../round54/r54-O/report.md). Fix $0<\rho<5/13,\ 0\le\kappa<\rho/2$, and fixed $C>0,\ 0<\lambda<1$. For $L=\log X$, use the same $J\sim L^\rho/3$ intervals for
$$ X\le P<2X,\qquad 0<Q-2P\le C\sqrt X L^\kappa . $$
Outside a set of $O(X\exp[-c L^\rho\log L])$ prime pairs, **every realization** has more than one jump different from +3 in at least $(1-\lambda)J$ of the indicated crossing words. More strongly, in those intervals it cannot even contain any one of the following patterns with the tested centers internal:
$$
 (+3,+1,+3),\quad (+3,-v,+3,+3),\quad (+3,-v,+3,+1)
 \quad(v>0,\ 3\nmid v).
$$
Here v denotes a jump length, not the rectangle coordinate of R54. Every word is taken from the last entry before first exit as there. The bound allows the pair not to occur at all. Multiple returns without these patterns are not excluded.

## 1. The third center

Write B for the height before $-v$, and $Y=B-v+3$. The two adjoining turns at B and $B-v$ each require $-3v$ square at their own center, by the two-step congruence. If the jump at Y is +1, it requires 3 square there as well. If instead it is +3, write g,h for choices leaving B and $B-v$. Modulo any sufficiently large prime dividing Y,
$$ h^2=1,\qquad (v-3)g^2+3g+3h=0 . $$
Indeed $Bg^2-(B-v)g=(B-v)h-Y$. Thus at least one of
$$ 45-12v,\qquad 12v-27 $$
is square. Neither is a rational square for positive odd $v$ prime to 3: the first is negative from 5 onwards and 33 at 1; the second has 3-adic valuation one. Hence at least one quarter of the reciprocal prime mass is forbidden by the simultaneous nonsquare condition, by the two-character calculation in [R27 §1](../../round27/r27-O/report.md). The two classes may coincide, which only increases this saving. The three centers are distinct as $v\ne3$. Dropping the restriction on v is unsafe: e.g. at $v=9$ the second discriminant is 81.

For the pattern with +1 between threes both centers require 3 square. Its position costs $O(D)$ possibilities, $D=\lfloor L^\rho\rfloor$, for total test density 1. The negative patterns cost $O(D^2)$ possibilities including v, for density at least $5/4$.

## 2. Counting and the boundary of the pattern

Choose $b=\lceil\lambda J\rceil$ intervals with patterns, fixing one pattern in each. With $a$ positive patterns and $b-a$ negative ones, retain the R54 sieve primes with even $K$ just above $10000b\log L$ and $\tau>0$ sufficiently small. As in [R60 §2](../../round60/r60-O/report.md), different internal centers give the required intersection control; character conductors are bounded by a fixed power of L, including products of the two discriminants. Thus the reciprocal savings exponent in units of $\log L$ is at least
$$ (1-\rho-\tau-o(1))(a+5(b-a)/4), $$
whereas the choices cost at most $(\rho+o(1))(a+2(b-a))$. Both comparisons are strict since $5(1-\rho)/4>2\rho$ and $1-\rho>\rho$. The same Bonferroni remainder and rectangle errors as in R60 apply, now at most three centers per selected interval. Selection and type costs $O(1)^J$ are absorbed. This proves the pattern assertion.

Finally a word with exactly one departure from +3 must use +1 or a negative jump with $3\nmid v$ by the differing entry and exit lanes. In the negative case there must be at least two subsequent +3 steps counting the exit. Otherwise the landing offset is $d-\ell$, $\ell=d\bmod3$ in $\{1,2\}$. The preceding internal offset $d-\ell+v<d$ forces $\ell=2,v=1$. But then the starting height of the negative jump is $T_d+d-1\equiv0\bmod3$ and the preceding +3 came from a multiple of three, violating adjacent coprimality. Thus all required centers are internal. No such reasoning asserts a third test if the next outgoing jump at Y is negative.
