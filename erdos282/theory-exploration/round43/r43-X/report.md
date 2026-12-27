SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R43-X | A simultaneous obstruction to simplifying a terminal suffix

**Paper argument for original square greedy.** Use the [two windows and grid](../../round38/r38-X/report.md) with integer denominator q tending to infinity. Write $L=\log\log q$, $\alpha=1/\log(3/2)$; all logs are natural. Fix $C\ge1$. Take the word of h chosen roots $n_i\le q^C$, then stop **before** the next subtraction. For each subset I form
$$
 R_I=a/q-\sum_{i\in I}n_i^{-2}.
$$
Include the empty subset and count identical formal sums just once as explained below. For a prefix $[j]=\{1,\ldots,j\}$, its edits are measured by $|I\triangle[j]|$.

Outside $o(\varphi(q))$ reduced starts, the cut is reached alive, and all of the following hold simultaneously:

* For **every** prefix, every edit of at most $\lfloor0.12 L\rfloor$ positions leaves a remainder which is **not a sum of two rational squares**. In fact each such remainder has an odd-order witness private against **all** the other distinct subset remainders, not just the nearby edits. Thus a product of distinct remainders involving even one of these is not a two-square norm. With $\lfloor0.30 L\rfloor$ edits the analogous statement holds with “not a rational square” instead.
* For the entire family of N distinct remainders, $N=\exp((\alpha\log2+o(1))L)$. Their rank modulo two-square norms is at least
$$
 N\big(1-(\log q)^{-1/2+o(1)}\big),
$$
and modulo rational squares at least $N(1-(\log q)^{-1+o(1)})$. Here and below rates inside the typical family are **not** bounds for the exceptional fraction of starts.
* For the specific prime sieve below, the **fractions without a private witness** actually have the indicated orders $(\log q)^{-1/2+o(1)}$ and $(\log q)^{-1+o(1)}$. This is **not** a lower bound on the number of relations or of square values. Absence of this certificate need not mean a relation.

In particular if the word terminates later, the entire remaining finite tail, even after putting back **any** $\lfloor0.12L\rfloor$ or fewer earlier terms, cannot be replaced by two rational squares, regardless of their denominators. The assertion concerns additive compressibility of the actual tail, not a restriction to a finite table of proposed roots. It does **not** imply that the tail is infinite.

## 1. The family in a crossing cell

Adopt the fixed K, fixed deleted exponent length $\xi$ and retained crossing cells of the [joint congruence lemma](../../round42/r42-X/lift.md). J roots are fixed before the first crossing above $q^{1/3}$. Work through $J+k$ with fixed k so $(3/2)^{k-1}/3>C$. By [R42 §1](../../round42/r42-X/report.md) the word survives through this test apart from the stated deletions and negligible exceptions; $J\le\alpha L+O_K(1)$ and $J/L\to\alpha$ in probability by R42 §3. Use all $k+1$ possible lengths $J+r$, $0\le r\le k$, **without conditioning on the crossing of the final cut**. This permits selection of the actual h afterwards.

A label is a pair $(c,I')$, with c a **distinct** subset sum of the first J reciprocal squares, $I'\subseteq[1,r]$ a subset of the new indices. The row is
$$
 R=a/q-c-\sum_{t\in I'}m_t^{-2},\qquad m_t=n_{J+t}.
$$
For fixed r the count N is between $2^{J+r-O_K(1)}$ and $2^{J+r}$: on the ordinary suffix each chosen summand exceeds the entire later sum by the [ordinary gap bound](../../round38/r38-X/report.md), so subsets using just the ordinary terms give distinct sums. In particular $N\le\exp(O_K(L))$. Labels with different c cannot accidentally coincide on adding the new terms for typical starts, as proved in §2. We do not need distinctness of every exceptional early subset sum.

## 2. Local events private against the entire family

Take $P=\exp(L^4)$, $Z=\exp(\log q/L^3)$. Use $P<p\le Z$, either only $p\equiv3\bmod4$ (density parameter $\beta=1/2$) or all primes ($\beta=1$). Remove prime factors of q, of any fixed root, and of all nonzero numerator differences of the c's in this cell. Each c has polynomial height since its denominator divides the squared fixed-root product. Hence at most $\exp(O_K(L))$ primes are deleted and their reciprocal mass is negligible. By [R40 §2](../../round40/r40-X/report.md) and its same Euler product computation without the sign restriction,
$$
 \sum_p1/p=\beta L+O(\log L).
$$
All filtering is done **before** seeing the new roots and numerator.

Under independent uniform $(a,m_1,\ldots,m_k)$ modulo $p^2$, require all m units, the selected R zero modulo p but not $p^2$, and every other label nonzero modulo p. The probability is
$$
 \pi_{i,p}=1/p+O_k((N+1)/p^2).
$$
For equal new index sets different constants cannot collide. Otherwise freeze all but one differing m; at most two of its $p-1$ unit residues produce a collision. Sum over competing rows, then use the uniform numerator for the exact-order-one test. At a fixed prime the events for different rows are disjoint. Even one success for row i forces its actual value distinct from every other row. To exclude collisions even among unmarked rows, use just **one** allowed prime in the all-primes test. At that prime the probability of nonunit m or any collision is $O_k((N+1)^2/P)$, and the joint transfer costs a negligible error. Thus apart from negligible exceptions all formal labels are distinct on the actual word. The certificate gives order one at its own row and zero at every other row and every tested root. Orders at inert primes of any nonzero sum of two rational squares are even. This proves the asserted multiplicative implications whenever certificates exist.

## 3. A growing inclusion-exclusion depth is permissible

For a single label, or two different labels, test absence of all their witnesses. In the uniform model at prime p the forbidden probability u is $\pi_{i,p}$ or $\pi_{i,p}+\pi_{j,p}$ respectively. Then $\sum u\le3L$ for large q. Put
$$
 d=\prod_p(1-1/p)=\exp(-\beta L+O(\log L)).
$$
The independent-prime products $\prod_p(1-u)$ equal $d^s(1+O(\exp(-L^4/2)))$ for $s=1,2$: the total quadratic error is $O_k((N+1)\sum_{n>P}n^{-2})$. Products are **not** transferred all at once.

Use the two adjacent Bonferroni truncations at $t=2\lceil50L\rceil$ and $t-1$. In the independent model their gap is at most $(3L)^t/t!<\exp(-200L)$ for large L. For each retained inclusion-exclusion term the distinct prime squares have product
$$
 D\le Z^{2t}\le\exp(\log q/L)
$$
for sufficiently large L. The number of terms is at most $(1+Z)^t=\exp(O(\log q/L^2))$. Use R42 joint transfer (2) separately on each intersection; in the uniform model modulo D the prime coordinates are independent by CRT. The number k of root coordinates is **fixed**, not t. Summing all transfer errors over terms, all labels and pairs, both filters, all r and all retained cells is $o(\varphi(q)e^{-100L})$ by [the final bound there](../../round42/r42-X/lift.md). Use zero padding for missing m and count a nonunit as a failed test; do not condition on survival in this calculation.

Consequently in each cell of reduced population F the number missing s specified rows' certificates is
$$
 F(d^s+O(e^{-90L}))+\text{transfer error},
$$
with absolute transfer errors summable as above. Here “missing s” means all s specified rows lack a private prime. This use of Bonferroni does not assert independence of labels.

## 4. Simultaneity, counts and scope

Let U be the number of rows without a witness. Squaring $U/N-d$, summing on a cell and using the one- and two-row estimates gives at most
$$
 F\left(d/N+O(e^{-90L})\right)+\text{summable error}.
$$
On cells with $J\ge 2L$, $Nd\to\infty$ uniformly even at $\beta=1$. Thus $U/N=(1+o(1))d$ in probability, for example by testing deviations $d/L$. The smaller-J cells can be ignored by the typical length result. Rows having certificates are independent even modulo the subgroup generated by the other rows, as each is the sole nonzero entry in its own valuation coordinate. This gives the two rank bounds.

For radius $\lfloor cL\rfloor$, the number of labels at that distance or less from **some** prefix of a given length-$J+r$ word is bounded by
$$
 (J+r+1)\sum_{i\le c L}\binom{J+r}{i}
 \le\exp\big((\alpha H(c/\alpha)+o(1))L\big),
\quad H(x)=-x\log x-(1-x)\log(1-x).
$$
Use monotonicity in the word length and $J+r\le\alpha L+O_K(1)$. The exponent coefficients are below 0.480 for $c=0.12$ and below 0.914 for $c=0.30$, strictly smaller than the corresponding $\beta$. The one-row estimate and a union bound therefore cover every such edit. Finally release K and $\xi$ as in R42: for each fixed K and then each fixed deletion width the retained failures are negligible; the discarded fraction has limiting upper bound $O(1/K)+O_K(\xi)$. The prime filter at an actual prefix depends on neither parameter. All results concern fixed C. No control is claimed for $C=C(q)\to\infty$.

[Residue experiment](cube.py) · [review](../r43-redteam/report.md)
