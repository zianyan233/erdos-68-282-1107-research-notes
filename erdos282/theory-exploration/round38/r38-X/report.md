SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R38-X, part II | Beyond every fixed power on each denominator grid

**Status: proposed paper proof, not formal verification.** Let
$\mathcal I=[0,\pi^2/6-1)\cup[1,\pi^2/6)$ and use the [original square greedy rule](../../../../math-sprint-20261215/sync-erdos282-square-greedy-notes/docs/THEORY_REPORT.md) with no repeated roots. Define $N(a/q)$ to be the last chosen root in a terminating expansion, $+\infty$ otherwise. The following is a finite-height statement about the original problem:

> For **every fixed** $C>0$, as the integer denominator $q\to\infty$,
> $$
> \boxed{\quad
> \#\{a:(a,q)=1,\ a/q\in\mathcal I,\ N(a/q)\le q^C\}
> =o(\varphi(q)).\quad} \tag{1}
> $$
> There is no primality or square-class restriction on q.

The underlying result is an asymptotic joint distribution. At the **first** chosen root $>q^{1/3}$ take the inverse square root of the current remainder, denoted x, *before* that subtraction. Use the ceiling offsets $\lceil x\rceil-x$ there and at the next $k-1$ subtractions, padding by zeros after termination or if the crossing does not exist. For uniformly sampled reduced starts on this grid, the resulting vector tends to uniform measure on $[0,1)^k$ for every fixed k.

The proof uses [the progression lemma, part I](lifting.md), not a random-digit assumption. This extends the real-grid analysis past the first sparse cell of [R37](../../round37/r37-X/report.md) without iterating a density estimate on an uncontrolled image. No bound uniform in C is obtained. **Even if every input terminated, (1) could still hold.** For example, the quantifiers do not exclude finite last roots with $\log N/\log q$ tending to infinity. This does not settle the original question.

## 1. Initial deletion and ordinary words

Remove root 1 when present. The two windows then give the same grid in $[0,\pi^2/6-1)$ because translation by one preserves reduced denominator. At any stage, skipping a root j at least 2 implies that the residual is less than $j^{-2}<\sum_{i>j}i^{-2}$. Starting with the defining upper bound of the window, taking or skipping roots in order therefore keeps the residual below the total remaining available mass.

Fix a large integer K. Discard starts taking **all** of $5,\ldots,K$. Their remainder after K is at most $1/K$, and their earlier choice set inside $2,3,4$ has at most eight possibilities. Thus their number is $O(\varphi(q)/K)+O(2^{\omega(q)})$ by inclusion-exclusion. Starts terminating with all roots at most K are a finite set for fixed K. In every remaining word there is an ordinary suffix beginning with a root at least 5 whose immediate predecessor was skipped, preceded by a prefix chosen from a fixed finite list depending on K. Indeed one can take the first chosen root after a skip in $5,\ldots,K$; use a deterministic earliest such skip. Starting at that next root n, the input lies in $[n^{-2},(n-1)^{-2})$ and the residual lies in
$$ [0,\Delta_n),\qquad \Delta_n=(n-1)^{-2}-n^{-2}<\min(4/n^3,1/(n+1)^2). $$
Future roots therefore continue by ordinary ceilings. A particular prefix through any ordinary root cuts out an interval in the original input, since every decision is an interval condition after subtracting a fixed sum. The first crossing of $q^{1/3}$ for these starts is in the ordinary suffix for sufficiently large q.

Let $W_K(n)$ count possible prefixes ending at ordinary n. There is a constant $c_K$ such that
$$
 W_K(n)\le c_K+\sum_{5\le j\le 2^{1/3}n^{2/3}+O(1)}W_K(j)
$$
for sufficiently large n: the first summand allows n to begin the ordinary suffix; for a predecessor j one needs $\Delta_j>1/n^2$. By [R37 §1](../../round37/r37-X/report.md), $W_K(n)\ll_K n^2/(\log n+2)$: the comparison sum for $j^2/(\log j+2)$ is $n^2/(\log n+3+(\log 2-1)/2+O(1/\log n))$, leaving slack $\gg n^2/\log^2 n$ to absorb the additional constant. In particular the total through n is $O_K(n^3/\log n)$. A word terminating before crossing is determined by its prefix, so all such terminations cost $O_K(q/\log q)=o(\varphi(q))$ using $q/\varphi(q)\ll\sqrt{\log q}$ from R37.

## 2. Counting crossing cells and discarding resonances

For each possible prefix **before** the crossing write $S=a/q-C_0$ for its exact residual, and $x=S^{-1/2}$. Include the case where the crossing starts the ordinary suffix. We take positive S and impose $x>\lfloor q^{1/3}\rfloor$, the exact crossing criterion. No earlier digit of the prefix may exceed $q^{1/3}$. Split $x$ into dyadic bands $[M,2M)$ starting at a power of two comparable to $q^{1/3}$. For each prefix and band the integer a is restricted to an interval, possibly clipped, of length at most
$$ T=q/M^2 .$$
In this band the previous ordinary root n, if present, satisfies $1/(4M^2)<S<4/n^3$. Thus the number of intervals per band is $O_K(M^2/\log M)$, including the finitely many possible initial prefixes. All $x\ge\sqrt q$ can instead be counted together: at most two points per prefix by $0<S\le1/q$, giving $O_K(q/\log q)$. In what follows clip the final band at $\sqrt q$.

Write $A=\log_q M$ and $b=1-2A$. The normalized reduced count in **each band** with $M\le\sqrt q\exp(-(\log\log q)^3)$ is $O_K(1/\log q)$. Indeed [R37 (3)](../../round37/r37-X/report.md) gives an upper bound $2T\varphi(q)/q+\exp(O((\log\log q)^2))$ per interval; multiply by the number of intervals. In the top $O((\log\log q)^3)$ remaining bands count even nonreduced points by $T+1$ per interval, for total $o_K(\varphi(q))$. The notation $o_K$ fixes K while q grows.

Consequently one may remove any fixed finite union of intervals in the A coordinate of total length $\xi$ at cost $O_K(\xi)\varphi(q)+o_K(\varphi(q))$. Remove small neighborhoods of $1/3,1/2$ and then of the finitely many points still in range where $A/(1-2A)$ is an integer. Total length can be arbitrarily small. The remaining exponents lie in a compact subset with $A>b>0$ and quotient not an integer. This removes only finitely many resonances **after** excluding the upper endpoint. We do not need an anti-concentration conjecture about the actual root values.

## 3. Apply part I before imposing coprimality

Use the $\eta$ of part I with $Q=q$. On one surviving interval of a, for an integer $l\mid q$ with $l\le\eta^{-1}$ take $a=lw$ and
$$ X(w)=(lw/q-C_0)^{-1/2} .$$
Throughout that interval
$$ |X^{(i)}(w)|\asymp_i M(l/T)^i $$
for every fixed i including zero. If the number of w is at least $\eta T$, the interval and X satisfy the size hypotheses of part I along any subsequence where $A,b$ tend to limits in the retained compact set. Indeed $l=q^{o(1)}$ and the length is $q^{b+o(1)}$ with b replaced by its limit. Hence for any k-dimensional target box, the count on this progression differs from the volume times the progression count by $O(\eta T)$ uniformly. If no uniform constant existed on the compact set, take a subsequence of unbounded error ratios and converging exponents, contradicting part I at the limiting pair. Small intervals use the trivial bound. Large divisors $l>\eta^{-1}$ likewise have at most $\eta T+1$ points.

Now sum by Möbius inversion over $l\mid q$, including endpoint errors. The per-interval discrepancy in **counts** for the reduced grid is at most $O(\tau(q)(\eta T+1))$, with $\tau$ the divisor count. Here $\tau(q)\le\exp(O(\log q/\log\log q))$: for primes up to $\sqrt{\log q}$ use at most $1+\log_2 q$ choices per prime, and for larger primes the sum of exponents is $O(\log q/\log\log q)$. Thus $\eta\tau(q)$ decays faster than any inverse logarithm. On retained bands $T$ is a fixed power or larger. Summing the errors over $O_K(M^2/\log M)$ intervals in each band and $O(\log q)$ bands gives $o(\varphi(q))$.

Every crossing input has only one prefix and one band (use half-open endpoints). The only contributions no longer controlled by these estimates have limiting upper proportion $O(1/K)+O_K(\xi)$. First take K large, then the deleted lengths small, then q sufficiently large. This proves the asserted joint distribution. It also applies inside any fixed positive-length subinterval of either admissible window, since we can intersect the intervals with that restriction.

**Simpler transfer if only survival is wanted.** For fixed k, take the union of the k box faces on which at least one offset is zero. On each retained prefix interval, apply part I just for $l=1$. At most $O_k(\eta T+1)$ integer points (even without coprimality) lie on these faces: for an interval shorter than $\eta T$ this is trivial. Thus their total on the retained bands is $o(\varphi(q))$. No Möbius inversion or lower bound for the number of reduced starts per small cell is necessary for (1). The small removed bands are still handled as in §2.

## 4. Consequences and the remaining gap

A word terminating before the crossing or within k subtractions from the crossing has a zero among the padded offsets. Its limiting fraction is zero by covering the zero-coordinate faces by arbitrarily thin boxes. Restrict as in §1 to a crossing in the ordinary suffix (the removed fraction can be made arbitrarily small). While alive, ordinary roots satisfy $n_{i+1}>n_i^{3/2}/2$. If the crossing root is $m>q^{1/3}$, the root k steps later, when present, is at least
$$ 4(m/4)^{(3/2)^k}. $$
Choose a **fixed** k with $(3/2)^k/3>C$. For large q this lower bound exceeds $q^C$, proving (1). Equivalently $\log N/\log q$ tends to infinity in probability. The same bound in aggregate is $o(Q^2)$ reduced starts of denominator $\le Q$ terminating by $Q^C$: split at $\sqrt Q$ and use (1) with exponent $2C$ above it.

The offsets also give the limiting ratios $n_{i+1}/n_i^{3/2}$ at any fixed number of successive steps from the crossing: their joint law is that of independent $(2U_i)^{-1/2}$ for independent uniform $U_i$ on $(0,1)$. Restrict offsets away from zero, use the exact map of part I and let the cutoff shrink. This does **not** assert independence of entire trajectories, nor control overlap with the newly varying roots. We do not use any estimate for divisibility by the rounded polynomial itself.

**Missing for the original problem:** a lower bound for nontermination at some fixed q, or a bound uniform enough in the number of remaining steps to exclude every finite terminal height for at least one input. The present limiting estimates cannot interchange that quantifier. They do not prove that even one rational survives forever.

[Progression proof](lifting.md) · [exact local checks](lift.py) · [internal review](../r38-redteam/report.md)
