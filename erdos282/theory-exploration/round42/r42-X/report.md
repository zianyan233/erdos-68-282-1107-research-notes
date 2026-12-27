SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R42-X | Full multiplicative rank through every fixed power

**Paper result on the original two square-greedy windows.** Fix $C\ge1$. Work on the reduced denominator-q grid as q tends to infinity through arbitrary positive integers. Keep the original starting value and **every successive positive remainder** through the subtraction of all roots $\le q^C$, including the remainder at that cut. Also keep the chosen roots in $(q^{1/3},q^C]$. Then outside $o(\varphi(q))$ starts:

1. The cut is reached alive. Each retained **state** has a prime $p\equiv3\bmod4$ of order exactly one in that rational state, of order zero in every other retained state, and dividing neither q nor **any** root through the cut. In fact there are $(1/2+o(1))\log\log q$ such witnesses in the specific filtered range below, simultaneously for all states.
2. Each retained **root** in the specified higher range has such a prime to order one, dividing no other root through the cut and not dividing q. At its prime the orders of all retained states are even.
3. Consequently these states and higher roots are independent modulo products of two-square norms: **no nonempty subproduct is a sum of two rational squares**. In particular the states have full square-class rank, including the earliest and last states, not just an independent subsequence. More strongly, if an integer-exponent product of the retained quantities is a rational $d$-th power for an integer $d\ge2$, every exponent is a multiple of d.

Statement 3 follows by taking the state witness valuations first, then the root valuations. A nonzero sum of two rational squares has even order at each indicated prime: scale out the smaller order of the two arguments and reduce modulo p, using that minus one is not a square there. Equivalently the valuation submatrix has a unit triangular minor. No assumption about an upper bound for class ranks of *all* terminal words has been made.

This goes beyond the [initial opposite-sign strategy](candidate.md). It uses new [joint congruence estimates](lift.md) for the integer ceilings **and the input numerator**. They rely on the paper arguments in R38. The proof does not extrapolate from a random model of the actual infinite sequence.

## 1. Indexing and the local model

Put $L=\log\log q$, $P=\exp(L^4)$, $Z=\exp(\log q/L)$. Use the crossing cells of [the transfer estimate](lift.md) with K and $\xi$ fixed. Let J be the number of roots before the first root above $q^{1/3}$. Denote the full root list by $n_1,n_2,\ldots$ and set $m_j=n_{J+j}$ for $1\le j\le k$, where k is fixed with $(3/2)^{k-1}/3>C$. At present test **all** states
$$ S_i=a/q-C_i,\qquad C_i=\sum_{j=1}^i 1/n_j^2,\qquad 0\le i\le J+k . $$
This includes $C_0=0$ and a possible first root 1. The prefix $n_1,\dots,n_J$ is fixed by the cell. By [R38 part II](../../round38/r38-X/report.md) the exceptional inputs terminating too early can be removed at vanishing cost after the deletions are released. The last tested root exceeds $q^C$ by ordinary growth. The word length through this test is $O_K(1+L)$ and the product of the first J roots is polynomially bounded in q by [R37 §1](../../round37/r37-X/report.md) after the fixed initial portion. This follows also from $n_{i+1}> n_i^{3/2}/2$ on the ordinary suffix, iterated from a root at least 5.

In each cell take $P<p\le Z$, $p\equiv3\bmod4$. Delete prime divisors of q, the first J roots and the nonzero numerators of all differences $C_i-C_j$ with $0\le j<i\le J$. This is a cell-dependent set, fixed **before** varying a within the cell. The log of the product used for deletion is $O_K((1+L)^2\log q)$: each difference has bounded size and denominator dividing the squared prefix product. Hence deleted reciprocal mass is $o(1)$ by the lower threshold P. By [R40 §2](../../round40/r40-X/report.md), the remaining primes have
$$ \sum_p 1/p=\tfrac12(\log\log Z-\log\log P)+O(1)=\tfrac12 L+O(\log L). \tag{1} $$
The prescribed range and these exclusions are the filter in statement 1.

First take independent uniform residues of $(a,m_1,\ldots,m_k)$ modulo $p^2$. If all m are units, all $C_i$ are defined modulo $p^2$ by the summation formula. At a particular index i, impose
$$ a/q\equiv C_i\bmod p,\quad a/q\not\equiv C_i\bmod p^2,\qquad
 C_j\not\equiv C_i\bmod p\quad(j\ne i). \tag{2} $$
This is the state witness test, including the requirement that all m be units. Its probability is
$$ \pi_{i,p}=\frac1p+O_K((1+L)/p^2). \tag{3} $$
Indeed all m are units with probability $(1-1/p)^k$. Among units, two old constants cannot collide, while each difference involving at least one new summand vanishes with probability at most $2/(p-1)$: freeze all other variables and solve for one inverse square. The union bound for a single index i costs $O_K((1+L)/p)$. Given no collision at i, uniform a satisfies the first two conditions with probability $(p-1)/p^2$. Constants here and below may also depend on k.

For a root $m_j$, require $p\Vert m_j$, all other m units, and every state before that subtraction a unit at p. This last test uses $C_i$ only for $i<J+j$. Its probability given these m is at least $1-(J+j)/p$ by varying a. Thus (3) holds for each root test as well. Every state after that subtraction has order $-2$ because precisely one term has order $-2$. In particular the root witness does **not** claim all the states have order zero.

## 2. Simultaneous concentration

Fix one state or one root index and let $I_p$ denote its test. In the product model across the primes, let $\mu=\sum\pi_p$. By (1)–(3) uniformly in the cell and index, $\mu=L/2+O(\log L)$. Independence gives
$$ \mathbb E\left(\sum_p(I_p-\pi_p)\right)^4\le\mu+3\mu^2 . \tag{4} $$
Indeed a prime occurring just once in the expansion contributes zero, and each repeated factor of multiplicity at least two costs at most its success probability. We need independence **only up to four different primes**.

For the actual grid expand the fourth power in each cell. For each ordered quadruple use the [joint transfer (2)](lift.md) with $D$ the product of the **distinct** prime squares appearing in it. This is at most $Z^8$, coprime to q. In the uniform model for this D the probabilities factor across primes by CRT. Every centered product is a bounded function of the tuple modulo D; alternatively expand it into at most 16 indicator events. Pad any missing m by zero for these tests, whether or not that sample will later be removed. The transfer error over $O_K(1+L)$ indices and at most $Z^4$ quadruples per cell, then all retained cells, is $o(\varphi(q))$. This uses $L^{-1}=o(L^{-1/2})$ in the exponents, not a claim of equidistribution modulo the product of **all** witness primes.

Consequently, summing the fourth moments over indices and retained starts and dividing by $\varphi(q)$ costs $O_K(L^3)+o(1)$. The fraction with any deviation above $L^{9/10}$ is $O_K(L^{-3/5})+o(1)$. This proves simultaneous concentration over the retained starts. Add the early termination exceptions and the cell deletion bound $O(1/K)+O_K(\xi)+o(1)$, first taking K large, then $\xi$ small and q sufficiently large. As in R38 the statement about counts uses the given filter at each actual crossing prefix. The filter through J does not depend on K or $\xi$. The estimates give $(1/2+o(1))L$ witnesses simultaneously, even for the full test through $J+k$. When restricting to the cut we retain those same witnesses; no count is claimed for a larger collection under a relaxed filter.

## 3. Interpretation for termination

The full state rank through $q^C$ is asymptotic in probability to $L/\log(3/2)$. The upper length bound follows by ordinary growth after the fixed K deletion; for the lower bound the [R40 §3 list](../../round40/r40-X/report.md) alone has $(1+o(1))L/\log(3/2)$ positions with roots $\le q^{1/20}$. If there is a finite tail beyond the cut, its sum must have all the stated properties of the cut state. In particular it cannot consist of one or two reciprocal squares, **even allowing arbitrary rational squares in their place**. A hypothetical finite solution with an arbitrarily long remaining tail is not excluded. The product argument does not convert an additive representation by many squares to a multiplicative relation.

[Return-sign constraints](returns.md) · [small residue model](witness.py) · [review](../r42-redteam/report.md)
