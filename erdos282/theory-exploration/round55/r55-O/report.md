SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R55-O | Fix the smaller prime: a uniform companion bound

Use the original odd greedy rule on a fresh reduced suffix. Fix $C>2$, $0<\rho<13/24$. For **each** sufficiently large prime P, there are
$$
 \boxed{ O_{C,\rho}\big(P/(\log P)^{1+\rho}\big) }                         \tag{1}
$$
possible primes $P<Q\le CP$ that occur with $a_n<P,\ PQ\mid b_n$ on any orbit with unbounded numerators and subsequent rises at most three. The union over orbits and n is taken before counting. This differs from [R54](../../round54/r54-O/report.md), where the stronger joint saving in a narrow range allowed exceptional P.

**Finite form.** Except for (1) many Q, on *any* segment from below $P^2/2$ reaching $2P^2$ with P and Q persistent, at least $c_{C,\rho}(\log P)^\rho$ disjoint intervals in $[P^2/2,2P^2]$ each have an integer crossed by a rise greater than three. These intervals are specified by P,Q alone. In particular the cumulative excess above three is at least a constant times $(\log P)^\rho$. The same large jump can pay at several places; the conclusion about excess uses their disjointness, not a claim of distinct jumps. Under the hypotheses of (1), [G8 and R53 §1](../../round53/r53-O/report.md) give persistence up to the first crossing of $2P^2$, so the finite form suffices.

## 1. Many separated crossings, and what has to fail

Write $L=\log P,\ D=\lfloor L^\rho\rfloor,\ m=4D$. Use a fixed finite partition of $Q/P\in(1,C]$ into intervals $[c_1,c_2]$ of ratio at most $6/5$, allocating boundaries once. For each choose a fixed interval $I\subset(0,2)$ of positive length such that $[c_1,c_2] I\subset(3/4,3/2)$. Take the unique $0\le v<3P$ with
$$ Qv\equiv1\bmod P,\qquad Qv\equiv2\bmod3.$$
For $D\le d\le2D,\ d\equiv2\bmod3$ seek j with
$$ 3j-dv/P\in I,\qquad T=Q(3jP-dv),\qquad X=T+d. $$
Then T is 2 modulo 3 and forbidden by Q; X is 1 modulo 3 and forbidden by P. The protection intervals $[X-3(m+3),X+3]$ lie in the stated height range. For two choices of d the coefficients $3jP-dv$ are distinct by reduction modulo P, so the intervals are disjoint.

Suppose no exceptional rise crosses a level in one such interval. At the first crossing of X, the last $m+2$ jumps are ordinary odd uncancelled jumps bounded above by 3, by [R42 §1](../../round42/r42-O/report.md): work backwards from that crossing, since all earlier inputs are below X; the height range ensures unit cancellation and enough steps. The last m cannot be equal. They cannot be +1 through a forbidden level, and a run of +3 covering both forbidden levels would have to change lane: crossing T lands at $T+2$, crossing X starts at $X-2$, as the alternative in each case joins two multiples of three. A run of m threes ending at the first crossing of X begins below T.

Use **only the local tests and pattern counts** of [R52 §§1–5](../../round52/r52-O/report.md), not its progression conclusion. To state the input precisely: fixing the final run and the jumps just before it produces one of finitely many rows, with $O(m^{a+o(1)})$ possible patterns in a row. Each pattern has a bounded number of distinct offsets from X, each an actual numerator height. At each such center a list of forbidden prime divisors is specified by the jumps; summed over the centers the forbidden reciprocal mass on
$$ \exp(L^\tau)<p\le P^{1/(40K)},\quad K\asymp\log L $$
is at least $((1-\tau)w-o(1))\log L$, for any fixed small $\tau>0$. This is the [quadratic sign estimate](../../round27/r27-O/report.md) and, for the additional test at the last turn, [R51 §2](../../round51/r51-O/report.md); the upper cutoff has $\log\log$ equal to $\log L-o(\log L)$. Recall the pairs $(a,w)$:
$$
 (0,1/2),\ (1,139/256),\ (3,13/8),\ (2,3/2),\ (2,9/8),\
 (7/4,1),\ (5/2,11/8),\ (3/2,5/4),\ (5/3,1),\
 (3/2,7/8),\ (4/3,3/4).
$$
The first is the short-run case and the second the exceptional descent sizes. The test descriptions depend on offsets and jumps, not absolute position. All use the same $m+2$ steps. Choose $\tau$ so small that $\gamma=\min ((1-\tau)w-\rho a)>0$. The minimum is over these rows.

## 2. Rotation and the exceptional inverse arcs

Choose a fixed integer B so large that $B\gamma>5+5\rho$. Except for $O(1)$ intervals in $v/P$ of total length $O(1/D)$, there are at least $\xi D$ choices of d for a fixed $\xi>0$ depending only on I. Indeed for $d=d_0+3i$ the test modulo 3 becomes a rotation modulo one by $-v/P$ on an arc of length $|I|/3$. Approximate $v/P$ by a reduced rational $a/b$ with $b\le\lfloor D/10\rfloor$ and error at most $1/(b\lfloor D/10\rfloor)$ by pigeonholing. Remove intervals within $20/D$ of rationals of bounded denominator. If b exceeds a sufficiently large constant depending on I, each consecutive group of b steps lies within $1/\lfloor D/10\rfloor$ of an equally spaced grid translated to its starting point. Counting whole groups proves the assertion.

Enlarge the finite list of removed rationals so each slope $j/d$ occurs at most $\xi D/(4B)$ times. Indeed if the reduced denominator of that slope is r then $d$ is a multiple of r and $v/P$ is within $2/D$ of $3j/d$. Taking $r>10B/\xi$ suffices. Thus if at least half the intervals are unpaid, B unpaid ones can be chosen with distinct slopes. The removed arcs contain at most $O(P/(D\log P))$ prime Q by the [inverse interval sieve of R46 §1](../../round46/r46-O/report.md) with residue 1: project $v/P$ modulo one and divide the Q interval into $O_C(1)$ pieces of length at most P. That proof applies unchanged with the same modulus P and upper scale $CP$ (the divisor multiples intersect a single interval of length at most P).

## 3. A joint sieve with P fixed

Fix those B choices of $(d,j)$ and their patterns. There are $O(D^{2B})$ possible tuples of gaps and translations **if counted independently**. To avoid this cost, partition $[0,3)$ at all boundaries of $3j-dv/P\in I$; there are $O(D^2)$ cells including singleton boundaries. For each cell, the available gaps and their translations are fixed. Instead of summing over all B-subsets without a denominator, use multiplicity: if at least half are unpaid there are $\gg_{B,\xi}D^B$ ordered choices with distinct slopes by §2. Divide the sum of the counts over $O(D^B)$ tuples in that cell by this lower bound.

A center in a chosen pattern is
$$ Q(3jP-dv)+c,\qquad |c|=O(D). $$
If $c=0$, it is a forbidden height since Q persists; discard that pattern. For each sieve prime p the zero condition cuts out $p-1$ pairs in $(Q,v)\bmod p$: Q is nonzero and v is then determined. Distinct centers for the same gap are disjoint modulo p. For different gaps the two equations intersect at most once since the determinant of their linear parts in $Q,Qv$ is $\pm 3P(jd'-j'd)$, nonzero modulo p by the distinct slopes and the cutoff. No probabilistic independence of sign tests is needed. If $f_p$ center tests are active the number of forbidden pairs is $p f_p+O_B(1)$.

For completeness, let r be squarefree with $r\le P^{1/40}$. In a cell with integer v length V and integer Q length U the count for a prescribed pair of residues modulo r subject to $Qv\equiv1\bmod P$ is
$$ \frac{UV}{P r^2}+O_C(\sqrt P\log^2 P).                               \tag{2} $$
We drop the mod-three constraint and primality for this upper sieve. For each rectangle of side lengths at most P, the selected residues give arithmetic progressions of step r, invertible modulo P. Their normalized additive Fourier coefficients have absolute sum $O(\log P)$ by the geometric series bound and permutation of frequencies. Complete the inverse relation on nonzero residues. The constant term is $(P-1)/P^2$ times the two progression sizes; rounding it costs $O(1)$. With one zero frequency the sum has modulus one, with neither it is at most $2\sqrt P$ by [Kopparty §4, Theorem 5](https://www.math.toronto.edu/swastik/courses/rutgers/finitefields-F13/polycharsum.pdf#page=5). Splitting the original box into boundedly many rectangles proves (2).

Use upper Bonferroni with K the next even integer above $10^5 B\log L$, on the primes in §1. For all the fixed patterns together the sum of forbidden proportions is at least $((1-\tau)\sum w-o(1))\log L$ and at most $20B\log L$ by the bounded number of centers. Truncation costs at most $\sum_{i>K}(20B\log L)^i/i!$, smaller than $L^{-20B}$. By CRT, for a product r of at most K primes, at most $(C_B)^K r$ residue pairs occur. Thus the total error in (2) is $P^{1/2+2/40+o(1)}$, still negligible after all polylogarithmic choices. Upon summing pattern costs each of B factors saves at least $L^{-\gamma+o(1)}$. The multiplicity argument and the cell lengths summing to $O(P)$ now give
$$ O(P L^{-B\gamma+o(1)}+P^{.55+o(1)}) . $$
This is smaller than (1). Away from arcs around a suitable finite set of rationals one could demand any fixed inverse logarithmic saving by increasing B. On the other pairs at least $\xi D/2$ disjoint intervals are paid. Since a rise of size $u>3$ crosses $u\le3(u-3)$ integer levels, the excess conclusion follows.

**Limit.** This does not yet improve the multiplicity of charges across *different* companions, and does not force two comparable denominator primes on every surviving orbit.
