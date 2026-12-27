SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R47-X | A simultaneous obstruction to grouping late returns

This is a paper result for the [original two square greedy windows](../../round40/r40-X/report.md), on the reduced grid of any denominator q tending to infinity. Set $L=\log\log q$. Fix $A>0$, $0<\epsilon<1$, and $C\ge1$. After all chosen roots $\le q^C$ let the remainder be S. Use the [R41 markers](../../round41/r41-X/report.md): p is 3 modulo 4, outside q, and occurs in only one root through this cut, there to order one.

**Sign table.** Outside $o(\varphi(q))$ inputs, S is positive. Simultaneously for every independent list of positive square classes represented by positive integers
$$
 t_1,\dots,t_d,\qquad \prod t_i\le(\log q)^A,\qquad
 0\le d\le(1-\epsilon)\log_2 L,
$$
and **every** sign pattern on the list, at least $c L^2/2^d$ different markers realize that pattern by Legendre symbols. Here c can be an absolute positive constant. Independence is over the two-element field modulo rational squares. In particular the list may be selected *after observing the whole trajectory*. No estimate on a distribution of terminal heights is used.

**Consequence for exact grouping.** Let V be the span of such a list. At each of the indicated all-plus markers, in every finite identity
$$
 S=B_1+\cdots+B_m,\qquad B_j>0\ \text{rational},\quad [B_j]\in V ,
$$
the least valuation is at most $-2$. If it is strictly below $-2$ then at least three blocks have this valuation. If it is $-2$ at least two do. Thus at least two distinct blocks have p in their reduced denominators at each all-plus marker. Any one V-block in a finite partition (even if other blocks are unrestricted) must leave at least $c L^2/2^d$ different markers in the roots of the complement. This bounds numbers of primes, not numbers of positions. A stronger obstruction to **two** blocks, using a different set of primes, is in [the binary theorem](binary.md).

## 1. Obtaining exponentially small miss probabilities before transfer

Use the real-input process in [R45 §2](../../round45/r45-X/report.md) before conditioning on the upper root cutoffs. Its list starts at the first chosen root at least $P=\exp(L^4)$, and has $r\sim L/\log(3/2)$ entries. Discard the exceptional histories before this list as there. At each of the last $\lfloor r/10\rfloor$ list positions the real conditional root distribution satisfies
$$
 |\Pr(\{n\equiv 0\pmod D\}\mid\mathrm{history})-1/D|\ll 1/N,\qquad
 N=\exp((\log q)^{3/4}), \tag{1}
$$
where the event means that D divides n. Indeed the previous root j obeys
$\log j\ge (3/2)^{i-2}(\log P-2\log 2)$ at position i by ordinary growth. Thus $j>N$ for these positions for large q. The residual interval starts at zero with length $b\le (j-1)^{-2}$; summation by parts with the one clipped term gives $O(\sqrt b)$ as in R45. This bound concerns a **single residue**, uniformly in D.

Fix a list and pattern as in the statement. Take primes
$$
 \exp((\log q)^{1/3}) < p\le Z=\exp((\log q)^{1/2}),\quad
 p\equiv3\bmod 4,\quad p\nmid q
$$
realizing the pattern. They exceed P and lie below $T^{1/10}$ for actual dyadic root bands $[T,2T)$ at these positions. Their reciprocal sum is
$$
 \mu=\frac{L}{12\cdot 2^d}+o(1). \tag{2}
$$
For this step use the Siegel–Walfisz input of [R27 §1](../../round27/r27-O/report.md). The common modulus $8\prod t_i$ is at most $(\log x)^{3A+1}$ throughout the prime interval. The d classes together with $-1$ are independent by positivity. By quadratic reciprocity their character map on the unit group has full image: no nonempty product is principal, including products with the sign character. The required fraction of unit classes is exactly $2^{-d-1}$. Partial summation over the interval gives (2); the exponential error absorbs the number of classes uniformly, and the cost of divisors of q is at most $\log_2 q$ divided by the lower endpoint. This uses no growing-conductor theorem beyond the stated polylogarithmic range.

For a single root let F count these primes dividing n, not yet imposing exact order. With $w=1-e^{-1}$ use even upper Bonferroni to degree $k=2\lceil50L\rceil$ on $\prod_p(1-w\mathbf1_{p\mid n})$. This is valid pointwise by independently retaining the events with probability w. For each product of primes apply (1). The omitted absolute tail for the independent model is at most $\sum_{j>k}\mu^j/j!\le e^{-10L}$ for large q, and the total transfer error is $O((1+Z)^k/N)=o(e^{-10L})$. Therefore
$$
 \mathbb E(e^{-F}\mid\mathrm{history})
 \le e^{-w\mu}+O(e^{-10L})\le e^{-\mu/2}.
$$
This estimate uses neither joint uniformity modulo the product of *all* test primes nor independence of successive roots. Iterating it for $m=\lfloor r/10\rfloor$ positions bounds the probability of $\sum F<m\mu/4$ by $e^{-m\mu/4}$. Since $2^d\le L^{1-\epsilon}$ this beats the total number of lists and patterns: even the crude bound $\exp(O_A(L\log L))$ suffices.

## 2. One exceptional set for the grid and all lists

The union is taken on real inputs **before** transferring. The comparison on whole good prefixes of R45 §2 gives the same vanishing failure probability on the reduced grid; its upper cutoff and endpoint errors are paid only once. For the primes in this entire band, the probability of any square divisibility on the tested positions before transfer is $O(r\sum_{n>\exp((\log q)^{1/3})}n^{-2}+rZ/N)=o(1)$ by (1). Transfer this common event too. Now use [R41 §4](../../round41/r41-X/report.md) once to remove repetitions through the cut. On those good words the incidences just counted are distinct markers. The lower bound $m\mu/4$ implies the claimed count, for example with $c=1/1000$ for sufficiently large q. The argument relies on the earlier paper transfer and nonrepetition results, not on an effective value of q.

## 3. From signs to actual finite tails

For each marker the exact prefix identity gives
$$ p^2S\equiv-(n/p)^{-2}\bmod p $$
where n is the unique root there. Thus $v_p(S)=-2$ and its unit is nonsquare, proving positivity since S was nonnegative. Subtracting any rational with denominator prime to p preserves both facts. For an all-plus marker, every member of V has even valuation and square unit. A unique minimum among the blocks would give a square unit at that valuation. Two minima would have nonzero sum of their leading units since p is 3 modulo 4. They could therefore work only at valuation $-2$ itself. The sum of two squares **can** have nonsquare unit, so a uniform three-block deduction here would be wrong. If the complement of a V-block touched fewer than the stated number of markers, one all-plus prime would see only this block, which is impossible.

[Finite test](sign.py) · [Internal review](../r47-redteam/report.md)
