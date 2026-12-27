SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R63-X | Many delayed double returns from the original denominator

## 1. Statement

Use the [R62 ordinary pair sample](../../round62/r62-X/report.md) uniformly in $1\le w\le Q^{1/21-\epsilon}$ for fixed $0<\epsilon<1/21$. That is, sample distinct reduced starts $S=a/q,\ q\le Q$ with first two ordinary choices $5\le n<m$ and the indicated $w=q/(q,nm)$. Translation by one gives the second window after choosing root one. Put $L=\log\log Q$ and
$$ P_0=\exp(L^4),\qquad P_1=Q^{1/L}. $$
For **each fixed** C at least one, stop just after the last root $\le Q^C$ and let U be the rational remainder there. The assertions below hold with probability tending to one, with asymptotic errors interpreted in probability. For any fixed C we obtain a list of
$$ \boxed{(1/2+o(1))L\text{ distinct primes }p\equiv3\bmod4,\quad
 P_0<p\le P_1,\quad p\Vert q,\quad p\Vert n.} \tag{1} $$
None divides any other root through this cut. For each selected prime the reduced denominator of U has p-order two and
$$ R_p=-p^2 U\bmod p^2 $$
is a unit square. The least representatives $R_p/p^2$ are jointly sampled in the sense of an **empirical uniform distribution within a typical word**. If the word terminates, **at least two later roots** must be divisible by each selected prime. This does not require different primes to return at different indices.

The primes here are in q itself, unlike [R41](../../round41/r41-X/report.md). Even though the initial denominator has p-order one, the original input term affects the second residue digit. We prove the assertion on the full stated w range, not just fixed w. It is not a nontermination theorem.

## 2. Local prescription

Retain the [R60 notation](../../round60/r60-X/report.md): $A=t/w=nmS$, $X=w^2 J,Y=w^3 G$, $g=(t,XY)=(t,nm)$,
$$ w^4 n=X t^2-Yt-w^2 X,\quad w^5m=t w^4n-w^2(t X-Y),\qquad q=wnm/g.$$
We can discard $t<200w^4$ by R62. Write $\Delta=Y^2+4w^2X^2$. Take the primes of the range and parity in (1) with $p\nmid wXY\Delta$ and $p\Vert n$. If $\Delta$ is an integer square, keep only the smaller positive t-root modulo p. Then t and m are p-units: if $tX=Y\bmod p$ the equation for n fails. Thus $p\Vert q$. For $h=n/p$ and any cut after m with no further p-divisible roots through that cut, the exact identity is
$$
 -p^2 U\equiv h^{-2}-p\,t/(whm)\equiv
 (h^{-1}-p\,t/(2wm))^2\bmod p^2 . \tag{2}
$$
In particular omitting S is wrong even on the four $w=1$ progressions.

There are $r_p=1+(\Delta/p)$ simple choices of $t\bmod p$ making $p\mid n$, where the symbol is Legendre's. For each such choice, the lifts modulo $p^3$ give **all** values of $h\bmod p^2$ once each. Indeed a lift by $j p^i$ changes the digit of n at position i by j times a unit for $i=1,2$. On the unit lifts the translation of $h^{-1}$ in (2) is fixed modulo $p^2$ by the first t digit and is divisible by p. Hence every unit square occurs exactly twice per first digit. The local selection probability is $r_p(p-1)/p^2$.

More generally, prescribe sets of unit squares separately for each $Q,w,X,Y,g,p$ and each retained root class $u=t\bmod p$, not depending on the two lift digits or further orbit data. Let $\alpha_{p,u}$ be their proportions. The empirical hit count differs from
$$ \sum_{p}\frac{p-1}{p^2}\sum_{u}\alpha_{p,u} \tag{3} $$
by $o(L)$ in probability; p here ranges over the eligible primes before testing n. We prove this first for the formula on the right of (2), then justify transport to U.

## 3. Averaging with the exact denominator restriction

All estimates use unnormalized counts until dividing by the size of the sample. Put $M=Q^{1/5}w^{4/5}$, $T_X=(Qw^8/X^2)^{1/5}$. A useful normalization is
$$ \text{sample size}\gg M/(\log(2w))^2 . $$
Indeed in [R60 §3](../../round60/r60-X/report.md) keep $X,Y$ coprime to w separately. Use $w/\varphi(w)\le\sum_{d\mid w}1/d\cdot\prod_{p\mid w}(1-p^{-2})^{-1}\ll\log(2w)$ by the geometric product over prime powers. The error $w^5 Q^{o(1)}$ is negligible since $w^5/M\le Q^{-21\epsilon/5}$.

Fix X,Y in $[1,2w^2]\times[1,2w^3]$, one of at most $d=(X,w^5)=(Y,w^5)$ admissible classes modulo $w^5$, and $g\mid XY,\ (g,w)=1$. Here and below omit incompatible pairs. The exact condition is $g\mid t,(t/g,XY/g)=1$. The size bound is an interval in t on $t\ge200w^4$ (both n and m increase there by their formulas), with upper endpoint $\le2T_Xg^{1/5}$. In this cell every class modulo a product of one or two distinct eligible prime cubes has the expected count (cell size divided by modulus) up to $O(\tau(XY))$ by CRT and inclusion-exclusion; $\tau$ counts divisors. The total additive cost even after listing all pairs of primes and all residues is $w^5 Q^{o(1)}$: $P_1=Q^{o(1)}$ and $\sum d\le w^5 Q^{o(1)}$ by summing common divisors of $w^5$.

Under the corresponding uniform residue model the different indicators are pairwise independent by CRT and their total variance is $O(L)$ by the reciprocal prime bound in [R40 §2](../../round40/r40-X/report.md). Thus summing the squared discrepancy from (3) cell by cell gives mean square $O(L)+o(1)$ after normalization. This proves the prediction estimate. With all sets full, on nonsquare cells its mean expression is
$$ \tfrac12 L+o(L)+\sum_{P_0<p\le P_1,\ p\equiv3(4)}(\Delta/p)/p . \tag{4} $$
Here $p\mid wXY\Delta$ costs $O((\log Q)/P_0)$, and $\log\log P_0,\ L-\log\log P_1=o(L)$.

For later use the mass assigned to any subset of X,Y divided by M is bounded above, up to $w^5 Q^{o(1)}/M$ in total, by the measure
$$
 \mu(X,Y)=C_0\,w^{-21/5} d X^{-2/5}\tau(X)\tau(Y) . \tag{5}
$$
Indeed sum $d(1+2 T_X g^{-4/5}/w^5)$ over g. This bound also works if the coprimality condition on $t/g$ is dropped for each g separately, with multiplicity. For $\mu_0=w^{-21/5}d X^{-2/5}$, the sum $\sum\mu_0\tau(X)^2\tau(Y)^2$ is at most a fixed power of $\log(2w)$. Majorize d by the sum of common divisors e dividing $w^5$, put $X=e x,Y=e y$, and use submultiplicativity. The cost per e is at most $\tau(e)^4/e$ times a log power. For each fixed j, $\tau(n)^j$ is bounded by the number of ordered $2^j$-factor decompositions: at each prime encode the j exponents by the subsets of indices exceeding each successive level, recording the multiplicities of subsets. Summing the resulting divisor function up to z gives $O_j(z(1+\log z)^{2^j-1})$ by harmonic sums. Partial summation handles the weights above.

## 4. A varying discriminant: two complementary averages

On nonsquare cells the last sum in (4), defined to be zero elsewhere, is $o(L)$ in probability. For $w\le(\log Q)^{10}$, fix an arbitrarily small $\lambda>0$. Above $\exp((\log Q)^\lambda)$ use the [R27 §1 Siegel–Walfisz estimate](../../round27/r27-O/report.md) by partial summation, since the conductors divide $8\Delta\ll(\log Q)^{60}$. If $\Delta$ is nonsquare both quadratic characters from the restriction to $3\bmod4$ are nonprincipal (the second uses $-\Delta$). The discarded mass is at most $O(\lambda L)+o(L)$. For fixed w there **can** be square discriminants when $w>1$; these require a separate qualification below.

For $w>(\log Q)^{10}$ split into three prime ranges. Between $w^{1/4}$ and $w^{22}$ the sum is $O(1)$ by the reciprocal prime estimate, also if clipped to the selected band.

* Below $w^{1/4}$ omit primes of w at negligible cost. In $\sum\mu_0|\sum(\Delta/p)/p|^2$ expand d by its common-divisor majorant **before** expanding the square. Divisors $e>w^{1/4}$ cost at most $O(L^2 w^{-1/4+o(1)})$. Otherwise fix X a multiple of e and sum over $Y=e y$. For distinct primes p,r the complete average over y modulo pr is the product of the single averages, each $-1/p$ at p if $p\nmid X$, and bounded by one otherwise. Indeed $\sum_y(y^2+c\,/p)=-1$ for nonzero c, by counting the solutions of $(z-y)(z+y)=c$. The interval average differs from the complete one by $O(pr e/w^3)$. The diagonal contribution is bounded by $\sum_{p>P_0}p^{-2}$, and $\sum_{p\mid X,p>P_0}1/p\ll(\log Q)/P_0$. Thus the mean square with weight $\mu_0$ is smaller than every negative power of $\log Q$ whenever the small-prime range is nonempty ($w>P_0^4$). Apply Cauchy with (5) and its log moment bound.
* Above $w^{22}$ put $D=\operatorname{sf}(\Delta)$, the positive squarefree kernel. For each fixed D the total mass (5) is $\le w^{-3+o(1)}$ by the following count. For each X, $Y^2-Dz^2=-4w^2X^2$ has $w^{o(1)}$ solutions of the relevant sizes by the [R51 §3 primitive norm argument](../../round51/r51-O/report.md), factoring for D=1. To retain the factor d, sum over $e\mid w^5$ dividing both X and Y, keep the original equation for each X and sum $e\sum_{e\mid X} X^{-2/5}\ll w^{6/5}$ per e. This proves the stronger bound without any condition on z.

  For clarity, uniformly over squarefree D up to $20w^6$ let $\chi_D(n)=(D/n)$ on odd n, zero on even n. On an integer band $N<n\le2N$ with $N\ge w^{22}/2$, the matrix of these characters has row Gram matrix with diagonal $\le 2N$ and off-diagonal $O(w^{12})$ by complete-period orthogonality and the periods dividing $8D$. The absolute row sums are $O(N)$, hence $\sum_D|\sum_n a_n\chi_D(n)|^2\ll N\sum_n|a_n|^2$ by the quadratic form bound and duality. Use $a_p=1/p$ on the indicated primes not dividing w, zero elsewhere. Each band costs $O(1)$ even without primality estimates. By the triangle inequality in Euclidean norm the sum of squares for the whole range is $O((\log Q)^2)$. The primes dividing $\Delta$ but not D cost $O((\log Q)/P_0)$ pointwise. Multiplication by the maximum D mass and the normalization factor $O(\log^2(2w))$ gives $o(1)$.

**Qualification and exact version of (1).** For a square $\Delta$ the local count in (4) has main term **L**, not $L/2$. To retain (1) uniformly including bounded w, on such a cell select only the **smaller positive root class** modulo each eligible prime, and in (3) sum only over that class. This fixes (4) there by replacing $r_p=2$ with one. The conditional moment proof is unchanged. Alternatively keep both classes on square cells and double (1) on those cells. For $w\to\infty$ their probability tends to zero by the D=1 mass bound. For $w=1$ the four discriminants are $5,8,17,20$ and none is square. The selection convention is fixed before observing the lift digits. For interval tests on $R_p/p^2$, unit squares have uniform limiting proportions: conditional on the first digit the second is uniform since the derivative of squaring is a unit. The error for any interval is $O(1/p)$ by partition into p equal bins, and a fixed finite mesh suffices for uniformity.

## 5. Transport beyond any fixed power

Fix k large enough in terms of C by [R62 §2](../../round62/r62-X/report.md). Discard its negligible parameter exceptions: $g\le K$, $T_X/K\le t\le 2T_Xg^{1/5}$, $X=w^2Q^{o(1)},Y=w^3Q^{o(1)}$, with $K=\exp(\log Q/L^{3/4})$. To test an individual p, in each class modulo $w^5$ keep $g\mid t$ and one of the at most two n-root classes modulo p. **Do not** pay for enlarging the t cutoff from g to K here. This gives stride $w^5gp$. Cover the displayed t range by full dyadic intervals enlarged by at most a factor two at either end. Each has a positive power of Q many indices, since $gp=Q^{o(1)}$ and $T_X/w^5\gg Q^{21\epsilon/5}$. Thin the index progression exactly as in [R62 §4](../../round62/r62-X/report.md) to avoid integral derivative ratios, now including gp in the old step. The same inverse-root derivative bounds hold. Apply the [R41 fixed prime estimate, after the crossing](../../round41/r41-X/report.md) with scale Q: the proportion with a p-divisible root among the next k steps or premature termination is $O_k(1/P_0)$. Uniformity follows by the same convergent-subsequence argument. The prime is fixed on this progression, not selected after applying the estimate.

The total progression count for each p is $O(M(\log(2Q))^{O(1)}/p)+w^5Q^{o(1)}$ by (5) and the geometric sum of dyadic lengths; here the additive term may be summed even over $Q^{o(1)}$ primes. Thus the total failure fraction is $o(1)$ by the log moment bound and $P_0$. With probability tending to one the kth later root is above $Q^C$, and (2) holds through the cut. Finally a terminating continuation with just one root divisible by p must have it to order one by denominator valuation, and its p-scaled inverse square would be a square modulo p. But $p^2 U=-R_p$ is a nonsquare modulo p. Zero such roots is impossible by the same valuation. This proves the claimed double return without presuming that an infinite real series is a p-adic identity.
