SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R62-O | A second thinning of the near-diagonal prime pairs

Use the original fresh odd greedy suffix with unbounded numerators and subsequent rises at most three. Count the union over all realizations of prime pairs $a_n<P<Q,\ PQ\mid b_n$. Set $L=\log X,\ D=\lfloor L^\rho\rfloor$, with
$$ 0<\alpha\le\rho,\qquad \rho<(1-\alpha)13/24. \tag{1} $$
For $X\le P<2X$ and $U<Q-2P\le2U$, uniformly in
$\sqrt X\le U\le X/(100D)$, the number is
$$
 \boxed{ O_\epsilon\left(U^2\exp(-cL^\alpha\log L)
 +{\bf1}_{10U^2\ge XD}\, U^2 L^{-2-\rho+\epsilon}\right). } \tag{2}
$$
Here $\epsilon>0$ is arbitrary. More precisely, **only** the very short inverse displacements $|v|\le 4U/D$ defined below need the second term. For each fixed prime P in the band, if $U\ge X^{4/5}$, the same assertion holds with $U^2$ replaced by $U^2/P$ and $-2-\rho+\epsilon$ replaced by $-1-\rho+\epsilon$. No necessity of occurrence of such pairs on an actual orbit is claimed.

Thus the saving relative to raw pairs in a band of width U includes the factor $U/X$ from the short test **and** a further inverse-logarithmic factor approaching exponent $13/24$ beyond the cost of both primalities. For $0\le\kappa<13/48$ and $Q-2P\le C\sqrt X L^\kappa$ the second term can be removed, with some $\alpha>0$: choose $\rho>2\kappa$ satisfying (1) and sum dyadic bands, using [R53 (1)](../../round53/r53-O/report.md) for the lower endpoint. For equal exponents $\alpha=\rho$ the range is $\rho<13/37$ (compare [R60](../../round60/r60-O/report.md), $\rho<1/3$). The larger $\kappa$ range requires a tradeoff; it does not give exponent $13/24$ on the exponential saving.

## 1. Localizing the last return, not the first one

By [R53 §1](../../round53/r53-O/report.md) and [R54 §1](../../round54/r54-O/report.md), the primes persist through the crossing of $2P^2$. With the lower reflected height Z of R54, $M=PQ,\ \delta=Q-2P,\ e={\bf1}_{P\mid Z},\ y=Z-M$, we have
$$ -P\delta<y,\quad 2(y+1)<P\delta,\quad y+e=Qv,\quad
 \delta v=mP+2e-1,\quad 0<|v|\le 2U,\quad m\ne0 . \tag{3} $$
The [initial search](avoid.py) allows returns that evade the three short patterns of [R61](../../round61/r61-O/report.md). To handle **all** returns take $|v|>4U/D$, and the first $b=\lfloor L^\alpha/10\rfloor$ integers d in $[D,2D]$ of the following class:
$$
 \begin{array}{c|cc}
 &d\bmod3&T_d\\\hline
 v>0&2&M-d(y+1)\\
 v<0&1&M+dy .
 \end{array}
$$
The intervals $[T_d,T_d+d+3]$ lie strictly between P and $2P^2$: $M-T_d\ge D Q|v|>4UQ>P\delta+2D+3$, and $M-T_d\le2D(2UQ+1)<M/10$. Both endpoints $T_d,T_d+d$ of the forbidden gap are multiples of one of the primes; $T_d\equiv d\bmod3$.

As in R54 §2 use the last entry before first exit. Entry and exit are +3 and the lanes force a change. All interior heights are strictly internal and all steps here have unit cancellation. Look at the **last** non-three change leading to height Y, followed by k jumps of +3 including exit. Its predecessor exists because of entry. If $k<10$, Y has bounded distance from exit, and the jump into Y is bounded since its source is below the upper endpoint. Otherwise all shifted tests $Y+3r,\ 1\le r\le9$, are internal, as is the source of the jump to Y. This is why one can use the entire [R52 last-run table](../../round52/r52-O/report.md) without asking for a quiet stretch before the lower endpoint. Its d and e are **signed drop lengths**, unrelated to (3) and our gap d. The table needs only arrival into the last exceptional jump's source, not an extra turn before entry. All offsets in a pattern are $T_d+j$ with $0<j<d$; if several conditions concern one height we use only the combined weight certified by that table.

Explicitly the cost/weight pairs $(a,w)$ are
$$
 (0,1/2),(1,139/256),(3,13/8),(2,3/2),(2,9/8),(7/4,1),
 (5/2,11/8),(3/2,5/4),(5/3,1),(3/2,7/8),(4/3,3/4).
$$
There are $O(D^{a+o(1)})$ choices per row (the distance of Y from exit determines k). The short-run row needs only the adjacent product at Y. Each pattern has boundedly many distinct centers. Put $K$ even just above $10^5 b\log L$, and sieve with
$$ \exp(L^\tau)<p\le X^{1/(100K)} $$
for fixed sufficiently small $\tau>0$. By the [quadratic sign estimate](../../round27/r27-O/report.md) and the [one-sided complete splitting estimate](../../round51/r51-O/report.md) used in R52, the sum of the forbidden reciprocal masses is at least
$((1-\alpha-\tau)w-o(1))\log L$ per pattern. Indeed the upper endpoint has log-log $(1-\alpha+o(1))\log L$ and all field data remain polylogarithmic. Summing only separate one-center estimates requires no joint field estimate. Choose $\tau$ so that
$$ \min_{\rm rows}((1-\alpha-\tau)w-\rho a)>0 . \tag{4} $$
This uses exactly (1).

## 2. The joint count below the completion range

Assume $U\le X^{4/5}$. Fix e, the sign of v and a nonzero m. By (3) $|m|\le 5U^2/X$, and $|v|\le 3|m|X/U$. For fixed m impose **before sieving**
$$ \delta v\equiv 2e-1\bmod |m| . $$
There are at most $|m|$ residue pairs, including the trivial case $|m|=1$. On each write the variables as progressions of step $|m|$ in the enclosing rectangle $U<\delta\le2U,\ 0<|v|\le3|m|X/U$ of the fixed sign. Their index lengths are $\asymp U/|m|$ and $\asymp X/U$, both $\gg X^{1/5}$, with product $\asymp X/|m|$. This keeps the entire count at cost $O(X)$ per m, without losing a factor m. At sieve primes omit divisors of m; they cost $o(1)$ reciprocal mass even summed over b patterns for a single fixed m, since $|m|\ll X$ and the cutoff is exponential in a power of L.

For $|v|>4U/D$ apply §1. In the index variables modulo p the change to $\delta,v$ is bijective. The center has shape $Q(P+kv)+c$ with $(k,c)=(-d,j-d(1-e))$ or $(d,j-de)$ in the two signs. Thus $k,c,c+k(2e-1)\ne0$. The [R54 §3 curve calculation](../../round54/r54-O/report.md) holds uniformly once $p\nmid m$: its discriminant argument requires $km\ne0$ in the field, not a small integer m. Different d have bounded intersections; different j at one d are disjoint. With h active centers the forbidden set has $hp+O(h\sqrt p+h^2)$ pairs. All errors in the reciprocal sum are negligible. For the small-v count use instead just primality of P and Q. For $p\nmid2m$ the two zero conditions $\delta v=2e-1$ and $\delta(2v+m)=2(2e-1)$ give disjoint sets of $p-1$ pairs each. Here use $b=1$ in the cutoff, taking $\tau<\epsilon/4$, for main proportion $O(L^{-2+\epsilon})$.

For clarity, in either sieve the sum S of forbidden proportions is $O(b\log L)$ with constant at most 100. Upper Bonferroni through K costs at most $e^{-S}+\sum_{j>K}S^j/j!\le 2e^{-S}$ on the main term. Each squarefree product r used is at most $X^{1/100}$ and has at most $(O(b))^K r$ joint residue pairs. Per pair the error in a rectangle of side lengths I,J is $O(I/r+J/r+1)$. Summed over r the relative error is $O(X^{-1/6})$ for large X, since $I,J\gg X^{1/5}$ and $(O(b))^K=X^{o(1)}$. The joint choice of rows and patterns costs $X^{o(1)}$ even on the errors. On the main term (4) leaves $\exp(-cL^\alpha\log L)$ after summation. Sum over the $O(U^2/X)$ choices of m. In the small-v case $|m|\le(8U^2/D+1)/X\le10U^2/(DX)$, so there are no such nonzero m when the indicator vanishes. This proves (2) in this range.

## 3. The individual smaller-prime bound

For $U\ge X^{4/5}$ fix P. Use $\delta,v$ as coordinates with $\delta v\equiv 2e-1\bmod P$ on the rectangle of sides $O(U),O(U)$. For each prescribed pair of residues modulo $r\le X^{1/100}$ use [R55 §3 completion](../../round55/r55-O/report.md), with the inverse multiplier $2e-1=\pm1$. The main term is area divided by $P r^2$, error $O(\sqrt P\log^2 P)$. Crucially, modulo each sieve prime the center is a linear equation in $Q,Qv$ with coefficients $(P,k)$, constant c nonzero. Because the coordinates are **centered at the short obstruction**, any two different d already give nonzero determinant $P(k'-k)$ modulo p. No deletion of rational arcs or loss for repeated slopes is needed. Each center cuts out $p-1$ pairs; two different j for one d do not intersect. Use the same Bonferroni estimate, with total absolute error $X^{1/2+2/100+o(1)}$ even after summing patterns, negligible compared with $U^2/P\gg X^{3/5}$.

For $|v|\le4U/D$ use a rectangle of area $O(U^2/D)$ and sieve just Q for primality with the $b=1$ cutoff: one residue of $\delta$ per p, giving the factor $L^{-1+\epsilon}$. This proves the fixed-P assertion. Summing over $O(X/L)$ possible prime P (the elementary prime-count upper bound used in [R40 §2](../../round40/r40-X/report.md)) gives the remaining range of (2). No orbit equidistribution assumption or independence between distinct companions has entered the proof.
