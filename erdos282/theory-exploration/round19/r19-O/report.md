SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R19-O | Distinct minimal common periods at arbitrarily many fixed cuts

Internal paper argument on the ordinary U branch of the eight-head word $(8,11,16,13,16,11,8,13)$. The only imported project input is the [R17 two-lag lemma and return factorization](../../round17/r17-O/report.md), including its finite 13-adic certificate. No distribution theorem about primes in pairs is needed.

## 1. Claim

At a sufficiently late phase-four cut $k$, write $X_k=b_{8k+4}$ and $z_k=-X_k-11$. The lap map $P$ composes eight steps $b\mapsto b(b+a_{i+1})/a_i$ starting at phase four. Let $\mathcal D_k$ contain the **distinct** least positive return times $d>1$ of $z_k$ modulo rational primes $q$ such that
$$
 q\notin\{2,11,13\},\quad q\nmid 2X_k+11,\quad q^{12}\not\equiv1\pmod{2197}.
$$
For a finite tuple $K$ of cuts form the set of lcms of one member of each $\mathcal D_k$, then keep only the minimal elements under divisibility, with duplicates removed. Call this antichain $\mathcal M(K)$. Such an lcm is the joint least lap period on the product of the selected cycles, not necessarily any one constituent's least period.

On U, there exist increasing fixed cuts $k_1,k_2,\ldots$, starting arbitrarily late, and a common sequence $T\to\infty$ such that for each fixed $r\ge1$ and each fixed $Z\ge2$, eventually on that sequence,
$$
 \sum_{\substack{m\in\mathcal M(k_1,\ldots,k_r)\\m\le T,\ P^-(m)>Z}}\frac1m
 \ \ge c_r\log\log\log T,\qquad c_r>0. \tag{1}
$$
Here $P^-$ is least prime divisor. The joint periods count only once, even if many different prime tuples give them. For $r=1$ this counts base periods rather than primes weighted by their periods or prime-power layers. For larger $r$ each joint period requires distinct primes at the different cuts. This does not assert divergence on prime periods alone; it complements rather than replaces R18.

## 2. Getting rid of imprimitive and inherited levels

R17 gives disjoint ordered seven-cut blocks $G_j$, arbitrarily late, each with the following property for **every** $n\ge1$: some cut $k$ in the block is marked at $N=n$ or $n+2$. Explicitly, write $L_{k,N}$ for $X_k+X_{k+N}+11$ stripped of 13, and marking means $(L_{k,N}/L_{k,1})^{12}\ne1\bmod2197$. The R17 graph starts with 12587 admissible edges, leaves 16 after three simultaneous deletions, forcing local period two when both lags are unmarked across the block. Eventual period two of the whole coding contradicts real growth and the unit secant law. The graph is rerun both ways in this round.

For $N$ with all prime factors greater than a sufficiently large fixed $W_k$, a mark guarantees a divisor $d\in\mathcal D_k$ of $N$. Indeed $P^N(z_k)-z_k=X_{k+N}+X_k+11$; every exterior prime power dividing it has least return time dividing $N$. A mark needs a prime $q$ with nontrivial twelfth power and some valuation level not already present at lag 1. At a prime with base period one, all finite higher periods exceeding one are multiples of the **first** such period, since the levels form a divisibility chain. There are finitely many such primes, all dividing the fixed lag-one difference. Exclude one prime factor of that first higher period when it exists. Also exclude one factor of each finite base period greater than one at the finitely many primes dividing $2X_k+11$. Increasing $W_k$ covers these exclusions. For a surviving prime, the actual point and $z_k$ are distinct with the same successor. A cycle has a unique periodic predecessor, hence the actual input first enters at row $8k+5$ with phase-marked period $8d$. Two different cuts cannot use the same prime.

Consequently if the same $N$ is marked at every cut of a fixed tuple, with $N$ sufficiently rough, some member of $\mathcal M(K)$ divides $N$. Descending through proper divisors terminates and preserves roughness. One must take the threshold after fixing the finite tuple.

## 3. An elementary weighted two-residue sieve

For large real $W$ set $w=\log W$, $U=\exp(w^2)$, $T=\exp(w^{10})$, and
$$
 \rho=\prod_{p\le W}(1-\nu_p/p),\quad \nu_2=1,\quad \nu_p=2\ (p>2).
$$
For any family of forbidden classes of these cardinalities, the count of positive survivors up to $y\ge U$ lies between $\rho y/2$ and $2\rho y$, uniformly in the classes. Here is a proof to specify the range. The Euler product at $1+1/w$ and the integral upper bound for its series give $\sum_{p\le W}1/p\le e\log(1+w)$. Expanding the logarithm after separating 2 and 3 and bounding the quadratic tail by a convergent series gives $\rho\gg w^{-6}$. Truncate inclusion-exclusion at two successive orders $\lfloor w/8\rfloor$ and one higher. The Bonferroni bounds follow pointwise by partial binomial sums. The omitted product tail is bounded by $\sum_{j>\lfloor w/8\rfloor}(2e\log(1+w))^j/j!=o(w^{-6})$. The combined rounding error in either sum is at most $\sum_{j\le\lfloor w/8\rfloor+1}(2W)^j\le U^{1/4}$ eventually by CRT. This proves the claimed uniform bounds.

Take positive $n\le T-2$ for which both $n,n+2$ are $W$-rough; give each mass $1/n$. By partial summation their total mass is at least $\rho\log T/3$ for large $W$. For a **fixed** $W$-rough $m>1$ and fixed side $e\in\{0,2\}$ the mass with $m\mid n+e$ is at most
$$
                     12\rho\log T/m. \tag{2}
$$
Indeed write $n+e=mt$; then $1/n\le 2/(mt)$ and $mt,mt\pm2$ must be rough. Invertibility of $m$ modulo every sieving prime gives the same local cardinalities. The harmonic sum for $t<U$ is at most $1+\log U$ even with no sieve, and for $U\le t\le T$ it is at most $2\rho(1+\log T)$ by partial summation. The first term is $o(\rho\log T)$. This pays for the dangerous case $t=1$; simply applying a density factor at all scales would be false.

## 4. Fixing one infinite sequence of cuts

Let $W_{j+1}=\exp((\log W_j)^{10})=T_j$ from a sufficiently large initial $W_1$. At each scale $j$ normalize the preceding harmonic masses to a probability measure. For every sample $n$ and each block, record one marked cut and side by a deterministic choice (14 possibilities). For each horizon $J$ take the uniform mixture of the first $J$ scale measures, remembering the scale. Choose the most frequent label in block one, then the most frequent label in block two conditional on the first, and continue. Any prefix of length $h$ obtained this way has mass at least $14^{-h}$. By successive infinite pigeonholing and an increasing diagonal of horizons, each finite chosen prefix stabilizes. In the limiting sequence some side occurs infinitely often. Keep its cuts in order.

For the first $r$ retained cuts let $h$ be the block number of the last. Along this diagonal the average mass hitting all of them on that one side is at least $14^{-h}$. Removing the finitely many initial scales below all necessary thresholds and $Z$ leaves at least $14^{-h}J/2$ in the **sum** of the scale probabilities, eventually. By §2 every such hit supplies an $m$ in the fixed antichain with $W_j<m\le T_j$ and $P^-(m)>W_j$. By (2) each candidate accounts for at most $36/m$ of the scale probability. The bands $(W_j,T_j]$ are disjoint, so the reciprocal sum up to $T_J$ is at least $14^{-h}J/72$. Since $\log\log\log T_J=J\log10+\log\log\log W_1$, this proves (1).

The result is not a contradiction. There is no established convergent upper bound for this antichain, and minimality in the divisibility order alone is inadequate (consider all primes). No claim is made about the other low words, the high-head case, or first entry for an arbitrary composite modulus with bad reduction.
