SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R21-O | From two shifted lags to density one at one fixed cut

Conditional on survival of the ordinary 13-unit branch U of (8,11,16,13,16,11,8,13). This does not treat the other words. Inputs: [R17-O §§1–3](../../round17/r17-O/report.md) and [R19-O §§1–2](../../round19/r19-O/report.md), not its sieve. We give the density argument in full. The terminology “Behrend” is for a set whose multiples have density one, as in [Ensembles de multiples de suites finies](https://www.sciencedirect.com/science/article/pii/S0012365X98003276).

## 1. Quantifiers

Write $X_k=b_{8k+4}$ and $z_k=-X_k-11$. One lap $P$ from phase four uses eight successive rows $b\mapsto b(b+a_{j+1})/a_j$. Let $\mathcal D_k$ consist of distinct least positive periods $d>1$ of $z_k$ modulo primes $q$ outside $2,11,13$ satisfying
$$ q\nmid 2X_k+11,\qquad q^{12}\not\equiv 1\pmod{2197}. $$
The actual trajectory first enters its phase-marked cycle at row $8k+5$ with row period $8d$: the two distinct inputs have identical successor, only one can be its periodic predecessor. In particular different cuts cannot use the same prime.

**Claim.** From each of the disjoint seven-cut witness blocks of R17 one can select a single cut $k$ such that, for **every** fixed $Z\ge2$, the squarefree members of $\mathcal D_k$ with least prime factor $>Z$ divide a set of lags of natural density one. More precisely the union of their multiples has finite subunions of density arbitrarily close to one.

For any fixed finite list of selected cuts, even with repetitions, almost every positive integer $n$ has **pairwise coprime** squarefree divisors $d_j>1$ from the respective lists, all $Z$-rough. They therefore require distinct exterior primes even for repeated cuts. For distinct cuts their product divides $n$, and the minimal joint periods of R19 also have a squarefree $Z$-rough subfamily whose multiples have density one. This last statement follows by taking a divisibility-minimal joint period dividing the product; it need not retain the original tuple.

This replaces a subsequence lower bound for reciprocal mass by a full natural-density assertion for **multiples**, not for the period set itself. It is not a statement about primes as lags or the full-product mark being nontrivial at almost every lag.

## 2. A transfer lemma for shifted divisibility covers

Use an auxiliary probability model with independent nonnegative integer coordinates $V_p$ at each prime, $\Pr(V_p\ge a)=p^{-a}$ for $a\ge0$. A family $D$ of integers has event $M(D)$ that at least one member divides the coordinate vector (all its orders are available). For a finite family its probability equals the natural density of its multiples by CRT. For infinite families take increasing finite unions.

Suppose all elements of $D$ are $W$-rough, $W\ge2$, and whenever $n,n+2$ both avoid primes $\le W$, at least one is in the multiples of $D$. Then
$$ \Pr(M(D))=1. \tag{1} $$

**Finite joint lower bound.** For any finite $F\subset D$ let $\delta_F=1-\Pr(M(F))$. The natural density of $n$ obeying the small-prime exclusions and missing $F$ on both sides is at least
$$
 \rho_W C_W\delta_F^2,\qquad
 \rho_W=\tfrac12\prod_{2<p\le W}(1-2/p),\qquad
 C_W=\prod_{p>W}\left(1-\frac1{(p-1)^2}\right)(1-p^{-2})>0. \tag{2}
$$
Here both factors at each $p$ are inside the product. For each relevant $p>W$, compare the pair of valuations of $n,n+2$ under uniform residues with two independent model vectors. A simultaneous positive pair is forbidden. The probability ratio at $(0,0)$ is $(1-2/p)/(1-1/p)^2$; for one positive coordinate it is $1/(1-1/p)$. These formulas also hold after truncation at the largest needed order. Thus on pairs with no simultaneous positives the likelihood ratio is bounded below by the product of the first ratios. In the independent pair model, missing both lists and having no simultaneous positives are both decreasing events, hence positively correlated. Indeed for one coordinate the covariance of two decreasing functions is half the expected product of their differences on two independent draws. Induction by conditioning on the last coordinate proves the product-measure version. The disjointness probability is the product of $1-p^{-2}$ on the relevant primes. Multiplying in the independent small-prime restrictions gives (2). Positivity follows from convergence of the sum of the deficits.

**Passing to the whole family.** One cannot simply intersect the periodic sets and retain their natural densities. Instead sample positive integers with mass $n^{-s}/\zeta(s)$, $s>1$. Prime valuations are independent with tails $p^{-as}$ by summing over multiples, so the probability of $M(D)$ is at most its model probability by monotone coupling, first on finite unions and then in the limit. Every periodic set tends to its natural density as $s\downarrow1$ by summing residue classes (or bounded discrepancy and partial summation). Consequently the limsup probability of $M(D)\setminus M(F)$ is at most $\Pr(M(D))-\Pr(M(F))$. This bound also holds on the shifted side: shifting $n$ by 2 changes the distribution by total variation $(1+2^{-s})/\zeta(s)\to0$, by monotonicity of the weights.

By the covering assumption, every finite miss from (2) must belong to one of these two differences. Hence
$$ \rho_W C_W\delta_F^2\le 2(\Pr(M(D))-\Pr(M(F))). $$
Exhaust $D$ by finite $F$ to obtain (1). This proof makes no independence assumption for the shifted **integer** tests.

## 3. Applying the lemma and fixing the cut

For each witness block $K$ of seven cuts, R17 gives, for every $n\ge1$, a cut with a mark at $n$ or $n+2$. Recall that a mark at $N$ means
$$
 \left(\frac{(X_k+X_{k+N}+11)_{\rm stripped}}{(X_k+X_{k+1}+11)_{\rm stripped}}\right)^{12}\ne1\bmod 2197,
$$
stripping all factors of 13. For sufficiently rough $N$ this forces a member of $\mathcal D_k$ dividing $N$: the reflected displacement $P^N(z_k)-z_k$ factors by exact prime-power returns. The finitely many primes of period one have higher periods either one or multiples of their first nontrivial period; exclude one prime divisor of each such first period. Also exclude one factor of each nontrivial base period at primes of $2X_k+11$. The remaining marked prime has the required base period. See R19 §2 for the unit checks. The roughness cutoff is fixed after choosing $K$.

Apply (1) to the union of the seven $W$-rough lists for every sufficiently large $W$. If all seven individual miss probabilities were positive, their simultaneous miss probability would be positive by decreasing-event correlation, exhausting by finite lists. Thus at least one list has probability one. Since the lists shrink as $W$ increases and there are seven cuts, one fixed cut works for unbounded $W$ and hence for every $Z$.

Nonsquarefree $W$-rough divisors require some $V_p\ge2$ at $p>W$, an event of probability at most $\sum_{p>W}p^{-2}\to0$. Letting $W$ increase beyond any fixed $Z$ proves the squarefree claim. Finite approximants now prove natural density one. To realize $r$ prescribed slots, choose finite sublists of density $>1-\eta/r$ successively, increasing the cutoff beyond every prime used earlier. Their simultaneous intersection has lower density $\ge1-\eta$. Let $\eta\downarrow0$. One may even delete periods meeting any fixed set of primes of convergent reciprocal sum, by the same tail union bound.

**Remaining issue.** Multiples of the primes themselves give a density-one model even after removing all bounded primes. There is no contradiction until one controls which periods the genuine reflected orbits can supply. No assertion that the same period works at all cuts, or that an individual fixed lag works for infinitely many slots.
