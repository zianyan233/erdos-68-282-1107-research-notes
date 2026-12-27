SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R82-O | A uniform bound on every two-prime height excursion

**Theorem (paper).** On any finite segment of the original fresh reduced odd greedy algorithm, suppose the numerators are above one and the union of their odd prime divisors has size at most two. No condition is imposed on denominators, the primes of fees, cancellation sizes, the rise ratios, period, or lengths of excursions. Then

1. between any two pure even numerators $2^u,2^v$ in that order one has $v-u\le8$;
2. if the first numerator is A, every numerator on the segment is $<36864A$.

These are **single-integer** statements, not density bounds. In particular a hypothetical unbounded trajectory must introduce at least three odd numerator primes within every excursion gaining the indicated factor, even if the pair of allowed primes changes between excursions. An infinite tail with at most two odd numerator primes has bounded numerators. A bounded nonterminating tail is **not** ruled out: for example the old local word $(8,11,16,13,16,11,8,13)$ lies in exactly this strip. This is a restriction on the original problem, not a solution.

## 1. Two local signs

Write $x\xrightarrow{g}y$ for a genuine row with fee g as in [R81-O, §1](../../round81/r81-O/report.md). Then $gy<2x$, $(x,gy)=1$, x and y have opposite parity, g is odd, and the squarefree kernel $\mathrm{sf}(g)$ is coprime to y. For
$$
 x\xrightarrow{g}y\xrightarrow{f}z
$$
one has
$$
 gfz<4x,\quad
 -xz\,\mathrm{sf}(g)\mathrm{sf}(f)\ \text{is a unit square at every odd prime of }y.
 \tag{1}
$$
If y is even, then
$$
 gf xz\equiv -1 \pmod{\gcd(8,2y)}. \tag{2}
$$
For completeness, the digit equations give $xn^2/g+fz=y(n+n')$ with both digits odd. One has $g\mid n^2$ since a common prime of denominator and digit has fee order equal to the smaller order when unequal, at most twice the order when equal. So $n^2/g$ is $\mathrm{sf}(g)$ times a square. Reduce at each odd prime of y, using coprimality with $fz$, for (1); multiply by g and use odd squares modulo eight for (2). A prime in both g and y has even order in g because $g=\gcd(gy,b^2)$. These signs are necessary even with unrestricted cancellations.

A prime is called **eligible** here if it is 1 or 3 modulo eight, equivalently $-2$ is a square modulo the prime. Fill a support of size less than two with arbitrary additional distinct odd primes to give a pair.

## 2. Between pure even numerators

Call even heads of the form $2^u$ pure. Between two **consecutive** pure heads $D=2^u$, $D'=2^v$ write the list of intervening odd heads as $X_0,\ldots,X_k$, in order. This portion is a bridge. Every intervening even head is nonpure. If $k\ge1$ then all these odd heads are positive powers of one and the same odd prime p: the odd prime in a nonpure even head excludes itself from both neighbors, and the common odd head of consecutive pairs propagates the restriction. Each internal even head has form $2^t q^b$ with q the other prime and $t,b\ge1$. For $k=0$ the single odd head can also be mixed.

Within the single-prime list an increase must be $3^c\to3^{c+1}$ by (1). Both fees then equal one. Write Y for the intervening even head. Equation (2) forces $v_2(Y)=1$ since $3^{2c+1}=3\bmod8$. By (1), $-3$ is a square modulo q, so $q=1\bmod3$ (equivalently the quadratic $T^2+T+1$ has a nontrivial cube root of unity modulo $q\ne3$). Thus
$$
 Y=2q^b,\qquad q\ge7,\qquad q^b<3^c<4q^b/3. \tag{3}
$$
Two increases cannot be consecutive: at the shared 3-head the two intervening Y's are both 2 modulo 3 and all fees are one, contradicting (1). Nor can two successive powers of 3 be equal. Equality of odd heads forces $gf=3$ by (1),(2) modulo four; 3 cannot leave a 3-head as a fee or enter one as the squarefree part of a fee.

Hence in **every sublist** of such an odd list the last head is at most three times the first: for the prime 3 each increase except possibly the first is separated from the preceding one by at least one strict exponent decrease. For all other primes there is no increase.

Call a bridge exceptional if it has an internal odd-head increase. Otherwise $X_k\le X_0$, so $D'<4D$ and $v-u\le1$. If such an ordinary bridge has $D'\ge D$, its two endpoint fees have product less than four by the same calculation:
$$
 D'/D<4X_k/(X_0\,g_{\rm first}g_{\rm last}).
$$
Each endpoint fee is therefore 1 or 3; for $D'=2D$ they are both one. In this last case $D<X_k\le X_0<2D$, and actually all odd heads agree since distinct powers of one odd prime have ratio at least three. A **single** odd head in this rising bridge can use only eligible primes by (1) at that head, since $-DD'=-2D^2$.

For an exceptional bridge take any one of its increases, denoted as in (3). By the sublist bound $X_0\ge3^c$ and $X_k\le3^{c+1}$. Consequently
$$
 D>3^c/2,\qquad D'<6\cdot3^c . \tag{4}
$$

## 3. Covering levels

Fix pure endpoints of the segment with $v>u$. Every level $j=u,\ldots,v-1$ must be crossed in the upward direction by some consecutive-pure bridge: its endpoints satisfy $D\le2^j<D'$. In particular $2^j\le D'/2$. Apply the following case split to the **whole list** of these levels.

### A. Both primes eligible

For each $j$ except the last use the **last** upward crossing before the final endpoint. If exceptional, (4) supplies
$$
 3^c/4 < 2^j < 3\cdot3^c . \tag{5}
$$
If ordinary it must end at $2^{j+1}$. A next bridge exists and cannot decrease, by lastness. If that next bridge were ordinary as well, at this common even head (divisible by four) the two odd neighbors and both incident fees would all be 1 or 3 modulo eight. Their product cannot be 7 modulo eight, contrary to (2). Thus the next bridge is exceptional. Apply (4) to it with starting pure head $2^{j+1}$ and ending pure head at least $2^{j+1}$; (5) still follows.

If exceptions exist, one support prime is 3 and the other is eligible and 1 modulo three, thus $q\ge19$. For each b, (3) gives at most one c. Successive distinct $3^c$ in this list have ratio $>3q/4\ge14.25$, hence at least 27 since the ratio is a power of three. The windows in (5) have ratio 12, contain at most four powers of two each, and consecutive windows have intervening ratio at least $27/12>2$. Thus at least one dyadic level is missed between windows. A consecutive covered interval before the last level has length at most four. This gives $v-u\le5$ (at most one if there is no exception).

### B. Some ineligible prime, neither prime is 3

There are no exceptional bridges. Every increasing bridge has one odd prime power in the bin $(2^j,2^{j+1})$: a mixed head would have to be single in the bridge and would require both primes eligible. Four successive occupied bins would require alternating primes since successive powers of either prime have ratio at least five. Both primes would have to be below eight because each recurs two bins later. Thus the pair would be $\{5,7\}$.

But 7 cannot supply a rising bin for this pair. A single head would require 7 eligible. A longer ordinary rising bridge repeats the same power of 7; an internal even head then has the form $2^t5^b$. At that center the two fees have product 3 by (2) modulo four, so (1) forces $-3$ a square modulo 5, false. This proves $v-u\le3$.

### C. Prime 3 and one ineligible prime q

An ordinary rise crosses only a bin containing a power of 3. Indeed a single odd head is supported only on eligible primes, and a longer ordinary rise with constant $q^a$ would require fee product 3 around an internal even head divisible by three. Neither an outgoing fee 3 nor an incoming squarefree fee 3 is possible there.

Call a level j a hole if its bin contains no $3^a$. A crossed hole therefore requires an exceptional bridge. By (4) its increase satisfies
$$
 3^c/2<2^j<3\cdot3^c.
$$
The power $3^c$ cannot be in the j-bin and the next power cannot be there either. It follows that
$$
 \tfrac23\,2^j<3^c<2^j,\qquad 2^{j-1}<q^b<3^c<4q^b/3. \tag{6}
$$
In particular the preceding bin contains the marked $3^c$.

Adjacent holes are impossible: the next power after the marked $3^c$ lies in the next bin. Likewise this holds for any hole at positive level, by taking the largest power below the bin (allow $3^0$ to handle level one). No three adjacent bins are all occupied by 3-powers since $3^2>2^3$. Thus consecutive holes are two or three levels apart. In the first case their marked 3-powers have ratio 3; in the second they have ratio 9, since each intermediate bin contains exactly one power. The corresponding marked q-powers are increasing. Their ratio is strictly between three quarters and four thirds of the ratio of the 3-powers, by (6). The first case is impossible since $q\ge7$ whenever an exception occurs. The second forces $q=7$ and a q-power ratio exactly seven. Three holes in the interval are then impossible: the ratio $3^c/q^b$ would increase by $(9/7)^2>4/3$ while always in $(1,4/3)$. Hence at most two holes occur, with at most two ordinary bins in each of the three complementary stretches. This gives $v-u\le8$.

## 4. End segments and consequences

Before the first pure head (or if none occurs), the odd heads form the same single-prime list whenever there are two or more of them. The first odd head is at most $2A$, every later one in the list at most $6A$, and every subsequent even head through the first pure head is $<12A$. If the segment starts at a pure head this last bound holds trivially for it. By §3 each pure head is $<12\cdot2^8 A$. Starting from each such D, the same list argument bounds every odd head up to the next pure head or the end by $6D$, and every subsequent even head there by $12D$. This proves the stated constant.

A useful independent variant needs **no** limit of two on the odd support when every even head is pure. Any upward bridge then has $\Delta u=1$, endpoint fees one, and an odd head composed entirely of eligible primes. If there is at most one eligible prime, no three consecutive levels can be crossed by the power-bin argument. If there is no ineligible prime, two levels cannot be gained by the last-crossing argument in case A. Thus an unbounded all-pure-even trajectory would require at least two eligible odd primes and one ineligible odd prime in its tail.

**Boundaries.** The proof is elementary and does not rely on the computation or the probabilistic part of R81. The finite tests below are for error detection. In particular an unbounded odd support or three carefully chosen primes are not covered by the two-prime theorem, and the reduction to a bounded trajectory does not itself settle the bounded case.

## 5. Independent diagnostics

[check.py](check.py) enumerates literal digit residues modulo twice the raw gap to build a turn graph (no Legendre symbols or squarefree compression), then propagates the lowest previous dyadic level through arbitrary paths and cycles. With all heads at most 256 and all 1378 pairs it tests 423130 row vertices and 1031913 arcs. The maxima of nonnegative dyadic gain were 0 for 369 pairs, 1 for 1001 and 2 for eight. This finite result cannot replace the height-free proof. In the much weaker case-C bin cover the eight consecutive levels starting at 821 are all covered for q=7 (pattern ppqppqpp, q meaning a charged hole), so the window count alone will not sharpen the theorem.

A genuine fresh start $64/1281647$ has numerators $64,81,158,243,256$, checked by exact rational subtraction. Thus a blanket assertion that no two levels can be gained would be false.
