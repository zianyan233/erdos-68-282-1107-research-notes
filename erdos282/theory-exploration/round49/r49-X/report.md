SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R49-X | Quotient by every possible one-term deletion at an arbitrary height

Use the original two windows, a reduced start $a/q$ at integer denominator q, $S_i=a/q-\sum_{t\le i}n_t^{-2}$ after i actual roots, $J$ the number of roots $\le q^{1/3}$ and h the number $\le q^C$ for fixed $C\ge1$. Write $L=\log\log q$. All typicality claims below hold outside $o(\varphi(q))$ starts as q tends to infinity. They use the paper grid transfers in R38 and R42. The cut is reached alive with $J<h$ as in [R48](../../round48/r48-X/report.md).

Work in the positive rationals modulo either rational squares ($\beta=1/2$) or the subgroup of sums of two rational squares ($\beta=1/4$). The latter is closed under products and inversion by the two-square identity. Both quotients are vector spaces over the binary field, written multiplicatively below. Define
$$
 V_h=\langle [S_i]:0\le i\le h\rangle,\qquad
 W_j=\langle[S_j-1/n^2]:n\in\mathbb Z_{>0},\ n^{-2}<S_j\rangle.
$$
These are groups, **not** lists of individually forbidden values.

**Exact intersections.** For every subset $D\subseteq\{J+1,\ldots,h\}$ simultaneously,
$$
 V_h\cap\left\langle W_j:j\in D\right\rangle
 =\langle [S_{j+1}]:j\in D,\ j<h\rangle. \tag{1}
$$
In particular $W_h\cap V_h$ is trivial, including modulo two-square norms. The same formula holds if one uses only deletions of actual terms of a hypothetical finite suffix after each j. Thus the product of any nonempty subset of the old states cannot be obtained by multiplying and dividing **arbitrarily many** one-term deletions at h, even up to a two-square norm.

**All subset sums at the cut.** Let
$$ R_I=a/q-\sum_{t\in I}1/n_t^2,\qquad I\subseteq\{1,\ldots,h\}. $$
Count equal values only once, giving $N=\exp((\log 2/\log(3/2)+o(1))L)$ distinct rows. After **also** quotienting by $W_h$, their rank is at least
$$
 N\left(1-(\log q)^{-\beta+o(1)}\right). \tag{2}
$$
Every row within $\lfloor cL\rfloor$ edits of any prefix (symmetric difference) is independent of all other distinct rows in this quotient, where $c=0.12$ for squares and $c=0.05$ for two-square norms. This includes putting any such number of earlier terms back into a finite tail. The matching order $(\log q)^{-\beta+o(1)}$ for the fraction missed by our prime test is **not** a lower bound on actual dependencies.

## 1. Primes that kill an infinite family at once

A private prime of a state or row here has order one in it, zero in every other distinct tested state or row, and divides neither q nor the roots through the test. For the norms quotient use only $p\equiv3\bmod4$; at these primes sums of two rational squares have even valuation by reduction of the leading units. All primes used are odd.

If $v_p(S_j)=1$, then $v_p(S_j-1/n^2)=-2v_p(n)$ for every integer n. The same identity holds if $S_j$ is a unit nonsquare modulo p, since even for $p\nmid n$ there is no cancellation. Thus in either case the parity coordinate vanishes on all of $W_j$. The integer condition matters in the first case.

## 2. Simultaneous signs for (1)

Use [R42's crossing cells and witnesses](../../round42/r42-X/report.md), retaining a fixed k extra roots after J, chosen to go beyond the actual cut. Use inert primes in $P=\exp(L^4)<p\le Z=\exp(\log q/L^3)$, with the R42 deletions fixed in the cell. For each $0\le i\le J+k$, require privacy at i among all those states and additionally nonsquare signs at **every** $S_j$ with $J<j\le J+k$ except $j=i,i-1$. The second exception is necessary, since $S_{i-1}=1/n_i^2\bmod p$ at a private prime of i.

In the independent residue model of R42 first sample the k new roots as units and impose the numerator congruence $a/q=C_i\bmod p$ where $C_i=S_0-S_i$. Exact order one costs $(p-1)/p^2$ out of the uniform numerator modulo $p^2$, regardless of the roots. For $i\le J$ the residue $S_J=C_i-C_J$ is fixed. Start there and move forward by subtracting independent inverse squares. From zero the next sign is negative automatically because p is inert. From any nonzero value, adding or subtracting a uniform inverse square yields a nonsquare with probability $1/2+O(1/p)$ by the character sum in [R48 §3](../../round48/r48-X/report.md). For $i>J$ start instead at the imposed zero $S_i$ and use two independent strings: forwards subtract inverse squares, backwards add them. The first backward step gives the excluded positive square, all further specified steps have the same half-probability estimate. This is an evaluation of the model after integrating out a, not independence on the actual grid.

The probability of any collision of the partial sums before testing the numerator is $O_K((1+L)^2/p)$ as in R48. Restoring privacy and unit conditions therefore leaves success probability at least $c_k/p$ and at most $1/p$ for large q. The total mean is comparable to L for fixed k. Apply the fourth-moment transfer of R42 §2 to these modified tests, which still depend only on residues modulo $p^2$. Failure for one i costs $O_k(L^{-2})$ plus summable errors. Sum over $O_K(L)$ indices then release the fixed deletions. Thus each i has a single parity coordinate killing **all** the indicated groups at once. For i not of the form $j+1$ with $j\in D$, it reads the coefficient of $[S_i]$ on the left of (1) and must be zero. Conversely $S_{j+1}=S_j-1/n_{j+1}^2$ realizes each stated generator. These witnesses also separate all the states.

## 3. A private test for a general row

Use exactly the distinct labels, padding rule, deleted primes and k+1 possible lengths of [R43 §§1–3](../../round43/r43-X/report.md), taking only lengths $J+r$ with $1\le r\le k$. Apply the following test with h temporarily equal to each such length. Apart from the full row $S_h$, let $R_I=S_h+R$ where R is the positive sum of the omitted terms. In addition to privacy at $R_I$ against **all** other labels require
$$ \chi_p(-R)=-1. $$
Indeed $S_h=-R\bmod p$ at that witness, so this kills $W_h$. At the full row require privacy alone. For every nonfull label we may even quotient by all positive $S_h-x^2$ for **rational** x, or by the absolute nonzero values $|u^2-S_h v^2|$ for rational u,v, because these too have even valuation at a nonsquare unit. This strengthening is not asserted at the full row.

For concision put $\lambda=2\beta$ (density of the prime filter). For each row the sum of success probabilities in the model is at least $(\beta-o(1))L$:
* For the full row it is $(\lambda+o(1))L$.
* If R has only previously fixed terms, use the [two-range sign lemma](balance.md). Its good-prefix property concerns only history before the crossing, not the numerator in the new cell. On the qualifying primes the probability is $1/p+O_k((N+1)/p^2)$ as in R43.
* If R contains a new term, freeze all but one included new variable in R. When R has one term only, inert primes qualify and give intensity $L/2+o(L)$ for either filter. Otherwise the sum of the other terms is nonzero modulo p except with probability $O_k(1/p)$: if entirely fixed use the deleted differences, else vary a second new digit. The sign is then negative with probability $1/2+O(1/p)$. The cost of imposing privacy rather than the one-row order test is $O_k((N+1)/p^2)$ after the numerator test, as in R43. Thus when at least two terms are omitted and at least one is new, the intensity is $\beta L+O(\log L)$.

## 4. Counting labels and exceptional starts separately

Apply [R43 §3](../../round43/r43-X/report.md) to these tests. Their one- and two-label intersections over distinct primes are still bounded residue events; successes for distinct labels at the same prime remain disjoint. The same two Bonferroni degrees $2\lceil50L\rceil$ and one less have negligible total errors even after all labels and pairs. In particular the miss probability per row in the independent model is at most $\exp(-(\beta-o(1))L)$, and the actual count is bounded by cell population times that quantity plus summable absolute error. Divide by N within each cell, sum, and use Markov with any fixed slack in the exponent. Release the K and exponent deletions as in R43. The surviving rows supply independent parity coordinates in the quotient, proving (2). The entropy cost of all prefix neighborhoods is at most $\exp((\alpha H(c/\alpha)+o(1))L)$ with $\alpha=1/\log(3/2)$ and natural-log binary entropy H. The coefficients are below 0.480 and 0.245 respectively, so a union bound gives the two edit radii.

For the matching miss order restrict to labels omitting the final new term and some nonempty set of old terms. There are at least a fixed positive fraction of N for fixed k when $J\ge2L$. For each the independent miss product is $\exp(-\beta L+O(\log L))$. For two different such labels the joint miss product equals the product of their individual misses times $1+O(1/P)$, since the single-prime probabilities are at most $1/p$ and events disjoint. Thus the relative variance of the miss count tends to zero by the same transferred second moment as in R43 §4: the diagonal is negligible because $N\ge 2^{2L-O_K(1)}$ and the off-diagonal relative error tends to zero. This is about this filter inside typical words only.

**Unresolved.** Neither (1) nor (2) proves that a finite terminal word forces any of these multiplicative relations. The many restrictions on rational values are compatible a priori with an additive sum of very many reciprocal squares. The claim is uniform over the deleted roots, not a transfer theorem for an unbounded number of sparse digits.

[Preliminary check](span.py) · [Review](../r49-redteam/report.md)
