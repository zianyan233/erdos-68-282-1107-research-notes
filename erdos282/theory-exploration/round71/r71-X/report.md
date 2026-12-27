SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R71-X | Counting across all scales, including unrelated starting rationals

Use two consecutive strict ordinary square choices $n,m$, with $n\ge5$, starting remainder $R=V/M^2$, positive integers V,M. Let
$$
 g=(M,n),\quad M=gs,\quad n=gt,\quad M'=gst,\quad
 U=t^2V-s^2,\quad S/T=M'/m\ \text{in lowest terms},\quad Z=T^2U-S^2 .
$$
These are the actual LCM lifts, with M allowed to include past history. A shape is $(V,s,t,S,T)$, so it remembers all three lifts but forgets one common scale. Require $[V]\ne[U]$ in rational square classes. There is **no agreement condition** on $[Z]$.

**Paper claim.** For $B\ge2$, the number of shapes over **all roots, orbits and seeds** with $V,U,Z\le B$ is
$$
 \boxed{O(B^3\log^2(2B))}. \tag{1}
$$
More precisely, for a fixed triple the number in the large-root range of §2 is $O(\tau(U)\tau(Z))$, where $\tau$ counts divisors. This is a count, not an effective bound on the largest n. It uses the first quantitative cover from [R18 §§2–3a](../../round18/r18-X/report.md), not its single-trajectory conclusion. Pair repetition along one trajectory is different from counting all possible shapes at unrelated comparable heights. We use a unit equation and a separate treatment of monomials involving only one coordinate.

## 1. The omitted scale is exact

For a shape the possible g are multiples of $g_0=S/(S,st)$ because $m=gstT/S$. In fact $\gcd(M,n,m)=\gcd(g,m)=g/g_0$ by reducing $stT/S$. Divide M,n,m by this common factor q, and multiply both remainders by $q^2$. Both strict ceiling gaps are divided by q, so the ceiling choices persist. Both LCM updates divide by q and the lifts are unchanged. This is an ordinary two-step state, not necessarily an admissible start in an original input window. Conversely scaling that primitive state by q is valid exactly when both scaled gaps remain below 1. In particular if initial and primitive first roots are required to be at least 5, the latter condition on the primitive root needs separate checking. An arbitrary prior history need not scale.

## 2. A uniform list of relations

Take $L=\log n\ge10^{16}$, $\eta=10^{-14}$, $V,U,Z\le n^\eta$. Both V and U are nonsquares: e.g. if $\sqrt V$ is integral, $t\sqrt V-s$ is a positive integer, $g<\sqrt V$, and $U\ge2s+1$ with $s>n-1$, impossible. Likewise for U using $m>n^{3/2}/2$. Work in the totally real biquadratic field $K=\mathbb Q(\sqrt V,\sqrt U)$ with
$$
 X=((t\sqrt V+s)^2/U)^2,\qquad Y=(T\sqrt U+S)^2/Z,\qquad J=(st,S).
$$
The two flips invert X and Y independently. By the R18 estimates (our bounds imply those lift hypotheses),
$$
 L\le\log X,\log Y\le5L,\qquad \log J\ge.24L,\quad
 \log(st),\log S\le 4L.
$$
Indeed $S\mid gst$, $S>(m-1)/\sqrt{2m}$ from the second gap and $g^2U<2nV$ from the first. Also $m\le M'\le n^2\sqrt V$; for the log bounds use $2n-1<(n+x)/(n-x)\le4n^2V$ at $x=M/\sqrt V$ and its shift.

For this fixed field and choice of positive roots there are at most $10^{2000}$ nonzero polynomials over K of bidegrees at most 40, at least one vanishing at each such $(X,Y)$. Precisely, import R18 through §3a only: its grid has entries $X^a Y^b$ for $0\le a,b\le40$. The common finite-order gain is at least $.24L$ after subtracting the denominator costs as in R18, the grid height at most $320L$ and the first cover cost $320L/1680$ plus rounding and finite errors. The hyperplanes on the 1680 nonconstant entries minus 1 give the asserted polynomials. The [Evertse–Ferretti Theorem 2.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=8) cover uses the same field and finite list of rounded weights, not chronological spacing. This application relies on the internal R18 argument; it is not a Lean verification.

## 3. From a relation to a binomial constraint

Fix V,U,Z. The algebraic integers $s+t\sqrt V$ and $S+T\sqrt U$ have norms $-U,-Z$ in their respective quadratic fields. Their principal ideals admit at most $\tau(U)\tau(Z)$ ordered possibilities: at a split prime of order e there are $e+1$ distributions; inert or ramified primes give at most one. Fix both ideals. Relative to one row, the two elements now vary by units in the respective fields, so $(X,Y)$ varies in a coset of a group of rank at most two by the quadratic unit theorem.

Fix one covering relation and a minimal vanishing subsum of its nonzero terms. There are at most $2^{1681}$ supports. Divide by one term and absorb a base point of the coset into the coefficients. The other monomial ratios as a tuple range in the image of a group of rank at most two, regardless of their number. No nonempty subsum of the resulting left side vanishes. By [Evertse–Schlickewei–Schmidt, Theorem 1.1](https://arxiv.org/pdf/math/0409604#page=2), the possible tuples are bounded in number by an absolute constant (for a two-term relation this is immediate). Thus the rows lie on an absolutely bounded list, per ideal pair, of equations
$$ X^aY^b=c,\qquad (a,b)\ne(0,0). $$
If both exponents are nonzero, two solutions would have the same monomial ratio 1 after division. Flipping just X shows their X coordinates coincide by positivity, and likewise Y. With fixed lifts, X determines s,t and Y determines S,T by the positive formulas. It is essential to handle zero exponents separately.

## 4. Vertical and horizontal fibers

Fix X or Y. Let F be the log of the fixed coordinate. Then $F/5\le L\le F$. All J divide a common integer W: take $st$ if X is fixed, S if Y is fixed. We have $\log W\le4F$ and $\log J\ge.048F$. For two rows write $J_*=(J_1,J_2)$, and denote the **varying** coordinate by w. For fixed X we have $S_i\mid Z(Y_i-1)$ in the quadratic integer ring. For fixed Y we have $s_i t_i\mid U^2(X_i-1)$ by expanding the fourth power (or multiplying the two signs of the first square). Thus $J_*$ divides $D(w_1-w_2)$ in the varying quadratic field, where $D=Z$ or $U^2$ respectively. For distinct shapes the difference is nonzero and conjugation inverts w, giving
$$
 \log J_*\le\log D+\tfrac12|\log w_1-\log w_2| .
$$
Partition $[0,5F]$ into 50,000 intervals of length $.0001 F$. Within one interval $\log J_*<.000051 F$. If there were 100 rows in it, their J's would have LCM of log at least
$$
 (100\cdot .048-\tbinom{100}2\cdot .000051)F>4F,
$$
impossible. This uses the primewise union lower bound (sum of valuations minus all pairwise minima), not pairwise coprimality. This handles both coordinate fibers uniformly and proves the large-root count.

## 5. Summing, including small roots

Summing the large-root estimate uses $\sum_{d\le B}\tau(d)\le B(1+\log B)$. For the other roots $\log n\ll\log(2B)$ with an absolute but very large constant, and similarly for m since $m\le n^2\sqrt V$. For nonsquare V,U the same ideal choices give at most $O(\log(2B))$ possibilities for each element: both positive embeddings used for the elements themselves have size at least 1 and at most polynomial in B, and two distinct values with the same ideal and norm have ratio a positive norm-one unit. If above 1 its integral trace is at least 3, yielding absolute separation in log. Here “positive embeddings” means the chosen real embedding of each of the two different fields, not positivity of the conjugate of a negative-norm element. For square V or U use the factorization $(t\sqrt V-s)(t\sqrt V+s)=U$ or its shift instead. This already gives a bound with four logs.

To get (1) with two logs, count the small-root range without fixing U,Z. For each V and dyadic t range $[H,2H)$, the reduced fractions $s/t$ lie within $B/(\sqrt V H^2)$ below $\sqrt V$ and have spacing at least $1/(4H^2)$. There are $O(1+B/\sqrt V)$ pairs, each fixing U. For each such pair and dyadic T range there are at most $O(1+B)$ possibilities for $S,T$ by the same argument. Both dyadic counts are $O(\log(2B))$. Summing over V gives $O(B^{5/2}\log^2(2B))$, enough for (1).

## 6. Unbounded lifts on fixed support

For the large-root regime of §2 fix the ordered pair of square classes and a finite set of rational primes $\mathcal P$. If all prime divisors of U and Z lie in $\mathcal P$, without an absolute bound on the three lifts, the number of distinct **pairs $(X,Y)$** is
$$
 \le C^{1+|\mathcal P|}
$$
for an absolute C. This statement counts ratios, not shapes. In §3 use instead the product of the two groups of units outside primes above $\mathcal P$ in the respective quadratic fields. Its rank is at most $2+4|\mathcal P|$ by mapping to finite orders; the trace formulas in R18 or the displayed elements of norms $-U,-Z$ show membership. The bound of Theorem 1.1 is exponential in rank for each fixed dimension, so the non-axis part follows.

For the axis fibers use a common integer after normalization. For fixed X write $V=D a^2$, D squarefree. The ratio $s/(ta)$ is fixed by X and D; write $s=d r, ta=d l$ with $(r,l)=1$. Then $d^2\mid U$ and $st\mid d^2rl$. Replace J by $J/(J,d^2)$, which divides the fixed $rl$ of log at most $4F$ (indeed $sta\le n^2 V$), losing at most $\log U$. For fixed Y instead write $U=E b^2$ and $S=d r,Tb=d l$ with $(r,l)=1$. Then $d^2\mid Z$ and $J/(J,d)$ divides fixed r. In both cases retain one row per distinct pair and use the nonzero difference with common multiplier $Z_1 Z_2$ or $U_1^2 U_2^2$. Its log is at most $4\eta F$, and the union argument works unchanged with $.047F$ in place of $.048F$. This variant does not count separate occurrences along a single orbit.

**Boundary.** Even for small fixed lifts, the primitive representative need not have bounded scale by this proof. We do not infer a computable list, a bound on prefixes reaching these states, a contradiction to the existence of an infinite orbit, or a result for unrestricted lifts. Matches are separate: [R70](../../round70/r70-X/report.md) treated the 3:2 resonance per dyadic root interval, not over all heights.
