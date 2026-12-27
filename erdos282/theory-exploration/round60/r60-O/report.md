SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R60-O | Compressing returns by signed square classes

## 1. Enlarging the simultaneous exclusion range

In [R54-O](../../round54/r54-O/report.md) replace the range $0<\rho<1/5$ by
$$ \boxed{0<\rho<1/3,\qquad 0\le\kappa<\rho/2.} $$
Specifically, write $L=\log X$. For fixed $C>0$ among primes
$$ X\le P<2X,\quad 0<Q-2P\le C\sqrt X L^\kappa $$
the union over all original fresh odd greedy unbounded-numerator suffixes with rises at most three of pairs satisfying $a_n<P,\ PQ\mid b_n$ at the entrance has cardinality
$$ O\big(X\exp[-c L^\rho\log L]\big). $$
Here Q is prime too. The finite excess-rise version in R54 under its short-obstruction and persistence hypotheses has the same extension. This excludes more configurations, not every exceptional pair. In particular the argument does not show that an unbounded trajectory must encounter this range.

Use [R54 §§1–2](../../round54/r54-O/report.md) with $D=\lfloor L^\rho\rfloor$. The parameter rectangle, choice of disjoint intervals $[T_d,T_d+d+3]$, and $J\sim D/3$ intervals use only $\rho>2\kappa$ and polylogarithmic sizes, not the old upper limit. In each unpaid interval the last entry before first exit and the exit itself have jump +3, but not all jumps between are +3. The intervening heights are strictly internal, changes are odd nonzero with unit cancellation and bounded in magnitude by d, and positive changes are 1 or 3.

**A shorter certificate for a long descent.** Fix an integer $s\ge2$. Start at the first departure from +3. A change from incoming U to outgoing V at $T_d+j$ forces $UV$ to be a square modulo this height, by $V\equiv U f^2$ there for the preceding odd choice f. Store only transitions between *different signed rational square classes*, recording the offset and the two classes. For a nonzero integer z represent its class by its signed squarefree kernel. The very first departure is recorded. Stop at the first positive outgoing jump starting with that departure, or at s records, whichever comes first. A positive outgoing jump exists by exit and is recorded: either it is an immediate +1, or it follows a negative jump.

For r records, $1\le r\le s$, the tests have **distinct** offsets in strictly decreasing order, all between 1 and $d-1$. If the last outgoing jump is positive, the number of possible lists is
$$ O_{s,\epsilon}(D^{r+\epsilon}). $$
Indeed choose the offsets first. Between consecutive records all intervening jumps, including the jump leaving the earlier record and ending with the jump entering the next, are negative with common signed kernel $-e$. Thus **e divides the difference of the two recorded offsets**, regardless of how many jumps or their sizes. The divisor bound gives the claim, since the outer classes are 3 and one of 1,3. If stopped still descending, $r=s$ and we pay at most an extra $2D$ possibilities for the last outgoing kernel. The cost for either kind is therefore at most
$$ O_{s,\epsilon}(D^{(1+1/s)r+\epsilon}). \tag{1} $$
No claim that the omitted same-class jumps can actually be reconstructed is needed. Without stopping at the first positive jump, repeated centers could invalidate the count of distinct tests.

## 2. Sieve with a variable number of tests

Select $b=\lceil J/2\rceil$ unpaid intervals, fixing one list on each, with total length $b\le R\le sb$. Each record forbids divisibility of its center by primes where the product of its two signed kernels is a nonresidue. The product is nonsquare over the rationals and has magnitude at most $4D^2$. Choose s large and $\tau>0$ small with
$$ (1-\rho-\tau)/2>\rho(1+1/s). \tag{2} $$
Take even K just above $1000 sb\log L$ and primes $\exp(L^\tau)<p\le X^{1/(10K)}$. The curve proof in [R54 §3](../../round54/r54-O/report.md) applies unchanged: all stored offsets are internal. For centers from the **same** d and different offsets the zero sets are disjoint at these primes by subtraction. Different d have bounded intersections as there. Thus at p with h active records the union has $hp+O(h\sqrt p+h^2)$ pairs. No independence between symbols is necessary.

By the character estimate in [R27 §1](../../round27/r27-O/report.md) as applied in R54 §4, each record contributes reciprocal mass $((1-\rho-\tau)/2+o(1))\log L$, uniformly. Only one quadratic character at a time is estimated. The union errors summed after division by $p^2$ are negligible. Upper inclusion-exclusion through K as in R54 §4 gives main proportion at most
$$ 2\exp[-((1-\rho-\tau)/2+o(1))R\log L] $$
and absolute rectangle error $X^{.6+o(1)}$ per fixed selection, since $(O(sb))^K=X^{o(1)}$. At each R the total cost for choices of intervals, lengths and lists is bounded by
$$ \exp\{[\rho(1+1/s)+o(1)]R\log L\} $$
using (1) with the divisor bound in its $D^{o(1)}$ form and absorbing $2^J s^b$. Now (2) pays for this, with room for all the polylogarithmic parameter and area factors. Summing over R proves the result. Fewer than b unpaid intervals force the same excess-rise lower bound $\gg L^\rho$ under the finite hypotheses by disjointness as in R54.

## 3. Additional restrictions on individual near pairs

For the more special [R59 hypotheses](../../round59/r59-O/report.md), use $C=Q(P-dk)-3$, $d=7,10,13,16$. Let r,f,g,h be the successive choices leaving $C-6,C-3,C,C-1$. The incoming denominator identity gives
$$ (C-6)r^2-(C-3)r=(C-3)f-C. $$
Consequently at any prime $p>5$ dividing C we need $3(2r^2-r)^2+1=0$ modulo p, and at $p>5$ dividing $C-1$ we need
$$ (2f^2+f)^2+3=0,\qquad f=(5r^2-2r-1)/2\pmod p. $$
For $d\ge10$ we may substitute $r=((C-9)s^2-(C-6)s+C-3)/(C-6)$ where s is the preceding choice. This gives degree 8 and 16 tests respectively.

There is a third moving level, not one of the two switch heights. For $p>5$ dividing $C+2$, the change $3\to3$ gives $h^2=1$, and
$$ Cg^2-(C-1)g=(C-1)h-(C+2)\quad\Longrightarrow\quad 2g^2-3g-3h=0\bmod p. $$
Thus **at least one of 33 and $-15$ must be square modulo p**, including zero. The simultaneous nonsquare condition has density $1/4$ by the two independent classes, but is not needed for §§1–2. This does not require p to be a unit in every denominator. None of these residue tests is a sufficient condition. The [small-divisor scan](centers.py) concerns only the old split and quartic tests; the [independent check](../r60-redteam/returns.py) also tests these extra identities.
