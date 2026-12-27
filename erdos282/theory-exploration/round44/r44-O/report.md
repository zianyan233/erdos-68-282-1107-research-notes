SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R44-O | A directional obstruction at the first-power scale

Use the [fresh step laws](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT.md) on a hypothetical infinite original odd greedy orbit. Put $E=\sum(a_{i+1}-a_i-3)_+$. The following is a paper deduction using the progression sign sieve in [R42 §1](../../round42/r42-O/report.md). We target first powers, where individual CRT progressions for two primes can have only one point. We obtain a restriction on **where** the exceptional rises must occur and an inverse result on clustering, not an unconditional logarithmic improvement in total E.

## 1. Oriented forbidden pairs

Fix large X, $D=\lfloor(\log X)^{1/100}\rfloor$. Take a segment from below X to at least $2X^2$ with k primes $\mathcal P\subset[X,11X/10]$ persistent in the reduced denominator, $k\ge X/(\log X)^{11/10}$. For each unordered pair p,s and each $8\le d\le D$ congruent to 2 modulo 3, choose the smaller y of the two CRT solutions in $[0,3ps)$ satisfying
$$ y\equiv 2\bmod3,\qquad p\mid y,\ s\mid y+d\quad\text{or the reverse assignment}. $$
Both are positive and $y+d<3ps$ for each solution: in the last d positions before the period boundary no positive multiple of its assigned prime is possible. Reflection $y\mapsto3ps-d-y$ interchanges the assignments. Hence $X\le y<3ps/2$, and $t=y+d$ satisfies $t+4<2X^2$. Both y and t are forbidden numerator values. Count triples with their assignments, so multiplicities are allowed.

**Claim.** All but $o(k^2D)$ triples have an integer in $[y,t+4]$ crossed by a rise greater than three. The bound on the number of exceptions is independent of the path and its duration. It is important that the lower forbidden level is **2**, not 1, modulo three.

## 2. Why a crossing without excess supplies weight greater than one

Suppose no such integer is crossed by an exceptional rise. Take the first crossing of $t+4$, and the **last** crossing from below y to above y before or at that time. Then take the first crossing of t after this last y crossing. The walk between the y and t crossings stays strictly above y after entry, and until the t crossing strictly below t. Any relevant rise is 1 or 3. A forced crossing of y is $y-1\to y+2$ by 3; the other possible landing $y+1$ would require a jump between multiples of 3, forbidden by adjacent coprimality. Likewise t forces $t-2\to t+1$. Include one step after the t crossing: it exists since $t+1<t+4$, and cannot drop to or below y since another y crossing would then be necessary. All steps in the selected word have cancellation one since their heights are in $[y-1,t+4]$, $g a_{\rm out}<2a_{\rm in}$ and g is odd. All jumps are odd.

A change of rational square class of successive signed jumps U,V at a center b gives weight $1/2$ there: $U d_{\rm prev}^2\equiv V\bmod b$. Here b denotes a numerator height, not a denominator. Three changes at **distinct heights** suffice. Consider first the word through the crossing of t, without the extra step. It starts and ends with +3, and cannot stay in its class since the residue lane changes. All jumps in any one class have the same sign, hence runs are strictly monotone and successive change centers are distinct. There must be at least two change heights. If there are exactly two, write P for the first and Q for the last. The initial and final +3 runs give $P\equiv1,\ Q\equiv2\bmod3$, so P and Q are different. The change centers must alternate. If the extra step is not +3 we get a third change at $t+1$, beyond both heights. Otherwise there are at least two final +3 steps starting at Q.

Write V for the jump into Q just before the final +3 run. From the preceding change at P to Q all jumps have a single class.
* If $P<Q$, these are +1 since a change into +3 occurs at Q. Thus $V=1$.
* If $P>Q$, write $V=-u$. The total descent $P-Q\equiv2\bmod3$. Since $Q>y$ and $Q\equiv2\bmod3$, $Q\ge y+3$, so $P\ge y+5$. The initial run from $y-1$ has at least two +3 steps. They put 3 into the denominator: at unit heights modulo 3 the ratio of denominator to numerator evolves by $w\mapsto w(w+1)$, whose second iterate is zero. No cancellation follows in the word. In particular **every subsequent height is a unit modulo 3**. All magnitudes on the descent have common squarefree part e. At least one magnitude is a unit modulo 3, so $3\nmid e$. The first unit descent from lane 1 must have magnitude 2 modulo 3. Hence $e\equiv2\bmod3$, and $u=e l^2$ even when the last descent is itself a multiple of 3.

At the new center $Q+3$ test the two integers
$$ A=45+12V,\qquad B=-27-12V . $$
At any sufficiently large prime dividing that center, the denominator before the second +3 must be $-3$ modulo the prime. Reversing the first +3 shows that the denominator at Q was $w=\pm3$. The preceding denominator z satisfies
$$ z^2-3z+(3+V)w=0, $$
by the uncancelled step. Thus one of A,B must be square modulo the prime. There is no zero offset $3+V$: $u=3$ is not of the required class.

Both integers are rational nonsquares. For $V=1$ they are 57 and $-39$. For $V=-u$ with $3\nmid u$, both have 3-order one. Otherwise $u=9r$ with $r\bmod3$ either 0 or 2, so $A<0$ and $B=27(4r-1)$ has 3-order three. These tests therefore contribute at least $1/4$ (even if the two classes coincide). The center $Q+3$ differs from P by residue and from Q by size. Total weight is at least $5/4$ in all cases. Reversing the prescribed orientation would allow $u=9$ and $B=81$, so the last inference cannot just be symmetrized.

## 3. The saving is on one-prime progressions

Fix the prime dividing y and d. Use **all** multiples y of that prime with $X\le y\le 2X^2$; this gives $\asymp X$ levels. Do not impose a second prime condition before sieving. Each change test is specified by a center offset and two jumps of size $O(D)$, hence there are $O(D^9)$ choices for three tests; the two changes and extra inverse test are covered by the same bound. The latter uses the V at Q. The word may be arbitrarily long; only these offsets and jumps are counted. The [R42 progression sieve (4)](../../round42/r42-O/report.md) gives, for the union, at most
$$
 X D^9(\log X)^{-5/4+o(1)} .
$$
Its sign-test argument applies directly to a progression of levels: at most three centers, fixed list lengths, distinct offsets of polylogarithmic size, bad primes dividing bounded products of the small data removed. The possible denominator of the jump reversal is a unit at the large sieving primes. The second prime has only $O(1)$ choices for each remaining $y+d<3X^2$ since it is at least X. Thus the number of unpaid triples is at most
$$
 k D X (\log X)^{-5/4+9/100+o(1)}=o(k^2D).
$$
The power margin is $5/4-9/100-11/10=0.06$. This proves the claim, including for $D$ replaced throughout by any fixed integer at least 8.

## 4. What prevents turning this count into extra total excess?

Define $F$ to be the set of positive multiples of primes in $\mathcal P$. For an integer z put $r(z)=\#(F\cap[z-D-4,z+D+4])$. Let H be the union of **integer levels** crossed by exceptional rises. Then $|H|\le3E$ by oddness of rises. Assign each paid triple to one such z in its interval. Each endpoint has at most two prime divisors in the band, so at most $4r(z)^2$ triples can be assigned to z. Consequently
$$
 \sum_{z\in H,\ X\le z\le 2X^2}r(z)^2\gg k^2D.
$$
If $E\le B k^2$ for fixed B, a positive proportion of all triples must lie within $D+4$ of a charged level with $r(z)\gg_B\sqrt D$: discard the smaller counts by bounding their total by $12 B k^2$ times the squared threshold. Conversely, if only $o(k^2D)$ triples have even one level in their interval with $r(z)>R$, then $E\gg k^2D/R^2$. An estimate on this clustering for arbitrary sets of primes has **not** been proved. Counting overlapping intervals as distinct payments would be invalid.

## 5. First-power erasures

Start below X with $k\ge 3X/(\log X)^{11/10}$ tracked primes in this narrow band. Run through the step leaving at most one never-erased prime, if such a step occurs. For the first $\lfloor k/2\rfloor$ stages of [R41](../../round41/r41-O/report.md), if a peak reaches $X^3/2$, that stage already costs $\gg X k^2$ by R41. Otherwise there is exactly one loss per stage and the next stage starts below X. Each low stage of peak below $2X^2$ costs $\gg kX$ by **the full low-peak count** of R41 §1, which remains valid on this narrower band. All other stages satisfy §§1–4 above.

In particular if total excess is $\le Bk^3$ for a fixed B, then for large X there is no tall stage ($k\ll X/\log X$), only $O_B(k^2/X)=o(k)$ low stages, and $\gg k$ intermediate stages of cost $O_B(k^2)$ by summation. Each of those stages requires the clustering in §4 for the remaining primes. No such dense starting band, or upper bound for E, is assumed available on every trajectory.

[Initial failed shortcut](candidate.md) · [finite tests](corridor.py) · [review](../r44-redteam/report.md)
