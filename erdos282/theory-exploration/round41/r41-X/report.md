SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R41-X | How many different prime returns a terminal suffix must carry

**Paper result for the original square problem.** Take reduced starts with denominator q in the two [original windows](../../../../math-sprint-20261215/sync-erdos282-square-greedy-notes/docs/THEORY_REPORT.md). Write $L=\log\log q$, $P=\exp(L^4)$ and
$$ K_q=\frac{L^2}{4\log(3/2)} . $$
Fix any $C\ge1$ and cut just after all roots $\le q^C$. Let S be the rational remainder there (zero if already finished). The following holds outside $o(\varphi(q))$ starts, in the sense of convergence in probability as the integer q tends to infinity:

* An explicitly selected list of early roots, all $\le q^{1/20}$, contains **$(1+o(1))K_q$ distinct primes** of the type specified below. Each $p>P$ is 3 modulo 4, does not divide q, and occurs in exactly one root n through the cut, there to exponent one.
* The unit-square residues
$$ R_p=-p^2 S\bmod p^2=(n/p)^{-2}\bmod p^2 \tag{1} $$
satisfy the prediction law in §1. In particular, $R_p/p^2$, with least nonnegative representatives, are asymptotically uniformly distributed on $[0,1)$ **within a typical word**. Preassigning even a fixed fraction of all unit squares at each p can cover at most that fraction plus $o(1)$ of these primes. The precise allowed dependence is important.
* If the word terminates, **each** of these primes must divide at least two later roots above $q^C$. Equation (1) concerns their total contribution, not a limit in a local field. For a nonterminating trajectory (1) concerns just the rational state. There is no assertion that an infinite reciprocal sum converges p-adically.

This strengthens the fixed-number conclusion of [R40 §5](../../round40/r40-X/report.md). The early estimates below use its elementary counts. To carry the uniqueness of each occurrence past $q^{1/3}$ we use the progression argument of [R38](../../round38/r38-X/lifting.md) only for **previously fixed primes**, not a substitution of a shrinking tolerance into R39.

## 1. Selecting and testing primes

Set $u=L^4/\log q$, $H=\log(1/u)$, $\rho=3/2+1/H$, $r=\lfloor\log(1/(20u))/\log\rho\rfloor$, $U_i=q^{u\rho^i}$. Take the first root at least $U_0=P$ and the following $r-1$ roots, indexed from 1. By [R40 §3](../../round40/r40-X/report.md) they exist, are ordinary and at most $U_i$ at index i, apart from a vanishing fraction. Ignore index 1. For $2\le i\le r$ write n for that root, T for the power of two with $T\le n<2T$. Select **all** primes in
$$ \mathcal P_T=\{P<p\le T^{1/10}: p\equiv3\bmod4,\ p\nmid q\} $$
with $p\Vert n$. Small initial bands may select nothing. Write $\mathcal Q_p$ for the unit squares modulo $p^2$.

For every prefix w **strictly before** n, allow arbitrary sets $A(w,T,p)\subseteq\mathcal Q_p$, prescribed for the entire grid in advance. The rule can depend on q, i, w, T and p, but not otherwise on n, the input numerator, or later digits. Set $\alpha(w,T,p)=|A|/|\mathcal Q_p|$. The law, with the inner index w and T taken along the actual orbit, is
$$
 \sum_{i=2}^r\sum_{p\ {\rm selected\ at}\ i} \mathbf1_{R_p\in A(w,T,p)}
 =
 \sum_{i=2}^r \sum_{p\in\mathcal P_T}\alpha(w,T,p)\frac{p-1}{p^2}
 +o(K_q). \tag{2}
$$
The error divided by $K_q$ tends to zero in probability with bounds independent of the prescribed rule. This does **not** mean the same exceptional set works for all rules chosen afterwards.

## 2. Early incidence moments on integer intervals

Initially count $R'_p=(n/p)^{-2}\bmod p^2$ instead of $R_p$. For each fixed w and dyadic interval $[T,2T)$, the summand for p is a periodic indicator on n modulo $p^3$. It has exactly $2|A|$ acceptable classes: each unit square has two inverse square roots since p is odd and coprime factors up to a factor 2 in a difference of squares cannot share p for units. Thus its density is $\alpha(p-1)/p^2$. Write F for the sum of the indicators and $\mu$ for the sum of their densities in this band.

Over one period any pair of distinct indicators has product of densities as its mean by CRT. On $[T,2T)$ instead, the mean squared deviation from $\mu$ is bounded by
$$
 T^{-1}\sum_{T\le n<2T}|F(n)-\mu|^2
 \le \sum_{p\in\mathcal P_T}\frac{1}{p} + O(T^{-1/5})\ll 1+L. \tag{3}
$$
Indeed in the expansion of the centered square there are at most $T^{2/10}$ pairs and the period of each bounded product is at most $T^{6/10}$. The harmonic prime bound follows from [R40 §2](../../round40/r40-X/report.md); use bands $T\le q^{1/20}$. No assumption about independence of the actual greedy roots occurs here.

## 3. Passing the moments to clipped greedy words

Use the full width $\Delta_j=(j-1)^{-2}-j^{-2}$ for a prefix ending at an ordinary root j. A child n must satisfy $1/n^2<\Delta_j$, hence $n>j^{3/2}/2$. For fixed parent w ending at j, sum over complete dyadic bands meeting this child range up to $U_r$, ignoring any actual clipping. By (3) and Cauchy,
$$ \sum_{n\ {\rm possible}}\Delta_n |F(n)-\mu(w,T(n))|
 \ll\sqrt{1+L}\sum_{T\ge j^{3/2}/4,\ {\rm dyadic}}T^{-2}
 \ll\sqrt{1+L}\ \Delta_j . $$
For each actual prefix the position relative to the first root $\ge P$ is unique. Thus one may sum over all parents j in $[P,U_r]$ **once**, using the bound $O(j^2/\log j)$ for the number of ordinary prefixes ending at j from R40 (4). This costs
$$ O\left(\sqrt{1+L}\sum_{P\le j\le U_r}\frac1{j\log j}\right)=O(L^{3/2}). $$
To turn real lengths into counts on the reduced q-grid, each possible child prefix is an interval, and its endpoint error is at most $O(2^{\omega(q)})$ by inclusion-exclusion. There are $O(U_r^3)$ prefixes in total; the weight of one error is $O(\log q)$ since selected primes divide n and $\mu=O(L)$. Normalized by $\varphi(q)$ the aggregate endpoint error is negligible. Markov's inequality proves (2) with $R'_p$, since $K_q\asymp L^2$. One can take error $L^{7/4}$ apart from a vanishing fraction. This proof sums absolute deviations across levels, without asserting independence of levels.

For the all-classes rule the expectation sum at index i is
$$
 \sum_{p\in\mathcal P_T}(p-1)/p^2
 =\tfrac12(i-1)\log(3/2)+O(1). \tag{4}
$$
Indeed the half-log-log estimate of R40 §2 gives half the positive part of $\log((\log T)/(10\log P))$ up to bounded error, including empty bands; divisors of q above P cost at most $(\log_2 q)/P$. The ordinary growth and upper envelope give
$$
 (3/2)^{i-1}(\log P-2\log2)-\log2\le\log T\le\rho^i\log P,
$$
and $i\log(\rho/(3/2))=O(1)$. Now $r=H/\log(3/2)+O(1)$ and $H=L-4\log L$, so summing (4) gives $(1+o(1))K_q$ incidences. Both this rule and any one other rule can be applied by a finite union bound.

## 4. Large prime repetition up to the cut

We must still ensure **distinctness**, including roots not on the early list. In proving the following probability-one asymptotics, use the fixed K initial deletion of [R38 part II §1](../../round38/r38-X/report.md) (unrelated to $K_q$), with limiting cost $O(1/K)$. The initial nonordinary prefix has bounded roots depending on K. Ordinary roots through $q^{1/3}$ have product polynomial in q by backward growth, so at every such prefix the list of primes exceeding P dividing earlier roots has size $O_K(\log q)$.

**Through the crossing threshold.** For a parent ending in an ordinary root $j\ge P$, sum full child widths with $p\mid n$ for any one previous $p>P$. By counting multiples in dyadic bands as above, this sum is
$$ \ll j^{-3}(p^{-1}+j^{-3/2}). $$
Summing over parents and their lists costs $O_K((\log q)(1+L)/P)$ even before reduction. With j below P no such previous prime can occur. For all children up to $q^{1/3}$ the aggregate endpoint cost **counted only once per bad prefix** is $O_K(q/\log q)$ using the $O_K(n^2/\log n)$ bound. Here use all integer points, not inclusion-exclusion, and $q/\varphi(q)\ll\sqrt{\log q}$ from [R37](../../round37/r37-X/report.md). Both errors are $o(\varphi(q))$ in counts.

**After the crossing.** At the first root above $q^{1/3}$ freeze the set of previous primes $p>P$ for this crossing prefix. We only test this fixed list against the next fixed number k of roots, including the crossing. Here are the quantitative details for a single such prime on the smooth grids of [R38 part I](../../round38/r38-X/lifting.md), with $Q=q,\ \eta=\exp(-\log q/\sqrt L)$. For parameters $A>b>0$ as there and phase X, the fraction with $p\mid\lceil X\rceil$ is $O(1/P)$:
* Put $U=q^A/p$. When $U\ge q^{b/2}$ use R38 §2's derivative estimate for $l X/p$ with size $|l|U$ between $q^{b/2}$ and $q^{A+1}$ for $1\le |l|\le q$. The identical differencing and arc conversion gives power-small discrepancy. The target $\|X/p\|\le1/p$ has length at most $2/P$. This argument uses derivative size, not that the multiplier of X is integral.
* For $U<q^{b/2}$ use monotonicity. The range has length at most $Uq^{o(1)}$ and derivative size $(U/N)q^{o(1)}$ on a grid of length $N=q^{b+o(1)}$. The fraction is at most $q^{o(1)}(1+U)(1/N+1/(Up))$. This is power-small since $Up=q^A$ and $A>b$.

Induct on k with the ordinary inner/outer progression selection of R38 §§3–5. The fraction with a hit in any of the k places or premature termination is $O_k(1/P)$ with parameters fixed. In detail, the first test uses the displayed estimate; bad offsets and endpoints cost $O(\eta)=o(1/P)$. Each retained point with a later hit supplies $\gg H_0 V L_*$ triples in the notation of R38 (writing $L_*$ for progression length). There are $O(N H_0V)$ outer pairs and each contributes at most $O_k(L_*/P)$ indices by induction on the next smooth phase (7) there, with the **same prime p**. Uniformity follows by passing to a violating sequence of progressions if necessary. This does not assert independence from a prime chosen as a function of the variable grid argument.

Finally use the retained crossing bands of R38 part II §§2–3 with $M\asymp X$ there, $T_*=q/M^2$. On each interval of input numerators longer than $\eta T_*$ the compact-subsequence argument there gives $O_k(T_*/P)$ failures per fixed p, even counting all integer points. Short intervals cost at most $\eta T_*+1$. With $O_K(M^2/\log M)$ prefixes per band and $O_K(\log q)$ primes per prefix, summing over the $O(\log q)$ bands is $o(\varphi(q))$ because P dominates all powers of $\log q$ and retained $T_*$ is at least a fixed positive power of q. The previously deleted bands, of limiting proportion $O_K(\xi)$, are discarded **once**, not once per p. Let K be large and then the total deleted exponent length $\xi$ small. Take k so large that $(3/2)^{k-1}/3>C$. By ordinary growth the tested roots extend past $q^C$ outside the termination exception (or use R38 directly for survival). This proves no selected prime repeats through the cut with probability tending to one. It uses no bound uniform in C.

## 5. Consequences for the actual remainder and possible returns

Now multiply the exact identity for the starting fraction minus the prefix by $-p^2$. All terms other than the unique n are zero modulo $p^2$ as rational numbers with denominators prime to p, giving (1). It follows that $R_p=R'_p$ and (2) holds as stated. For an interval in the unit circle, the proportion of $\mathcal Q_p$ in it after division by $p^2$ differs from its length by $O(1/p)$: every unit square modulo p has all p lifts square modulo $p^2$, by the invertible linear correction. A fixed finite partition and then refinement yield vanishing discrepancy in probability. This is a statement about ordinary representatives of finite residues, not about approximation in real absolute value.

For any terminal continuation, the maximum p-order among **all** roots is attained at least three times, by [R40 §1](../../round40/r40-X/report.md). At most one can occur through the cut. Thus every selected p requires two or more later roots. A prescribed list of $q^{o(1)}$ residue classes per p may exceed $p^2$ near the lower endpoint P; to handle this, one can either use lists of size $o(P^2)$ directly in (2), or restrict to fixed-power markers as in [the refinement](fixed.md). Distinct primes may still use the same late roots. Equation (2) rules out concentrated predictions, **not** the existence of arbitrarily complicated terminal sums. There is no conclusion for all q at once for an individual rational start.

[Local tests](incidences.py) · [review](../r41-redteam/report.md)
