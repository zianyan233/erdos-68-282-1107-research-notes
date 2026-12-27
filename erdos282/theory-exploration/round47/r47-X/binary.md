SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Two-block compression requires a large ratio class or many common primes

Use the same q, L, C and windows as [the sign table](report.md). Let $S_j$ be the rational remainder after any prefix through the $q^C$ cut, including the empty and full prefix. Write $\mathrm{sf}(x)$ for the unique positive squarefree integer representing a positive rational x modulo squares.

Fix $0<B<\log 2$. There exists $\gamma_B>0$ such that, except on $o(\varphi(q))$ inputs, simultaneously at every such j:

* For every decomposition $S_j=U+V$ with U,V positive rationals, either $\mathrm{sf}(U/V)>(\log q)^B$, or **at least** $\gamma_B L$ distinct primes $p>\exp((\log q)^{\delta_B})$ have both $v_p(U),v_p(V)$ positive odd and $\min(v_p(U),v_p(V))=1$, where $\delta_B>0$ is fixed. These primes are outside q and all roots through the cut. In fact they are private against the other distinct subset remainders of [R43](../../round43/r43-X/report.md).
* In particular, $S_j$ cannot be written as $u x^2+v y^2$ with positive integer weights $uv\le(\log q)^B$ and rational x,y. Also for **every** rational x with $0<x^2<S_j$, $\mathrm{sf}(S_j-x^2)>(\log q)^B$. In a finite greedy tail, removing any single root from it leaves a sum of large square class. More generally for any bipartition of that tail into nonempty blocks the first bullet applies to the two exact sums, regardless of heights.

This addresses binary compression, not arbitrary length. We obtain the exponent $\log 2$ as an open endpoint by controlling the **total** number of private primes before testing all possible ratio classes. Ignoring that total would only yield a union-bound exponent of $1/2$.

## 1. A point-process transfer on a single row

Use the cells and finite labels of R43 §§1–3, with fixed deletion parameters and fixed k extra digits as there. For each length $J+r$, $0\le r\le k$, test only the $J+r+1=O_K(L)$ prefix labels, but keep privacy against the entire subset family at that length. Do not condition on r giving the actual cut. Put $0<\delta<1$ and use
$$
 \exp((\log q)^\delta)<p\le Z=\exp(\log q/L^3).
$$
Use all primes subject to the R43 deletions of divisors of q, fixed roots and nonzero numerator differences of constants in the cell. For a given row, the event at p means that all extra digits through r are units, that row has valuation exactly one and the other labels are units. In the independent model the probabilities are $\pi_p=1/p+O_k((N+1)/p^2)$ where $N=\exp(O_K(L))$ bounds the number of labels. Write $\mathcal W$ for the set of successes. By the same estimates,
$$
 \lambda=\sum_p\pi_p=(1-\delta)L+o(L).
$$

Here is why one may transfer an arbitrary event of this finite set, without assuming a CRT law at the full modulus. Put $h=2\lceil 50L\rceil$. For any indicator f on the subsets of the allowed primes write
$$
 f(W)=\sum_{D\subseteq W}c_D,\qquad
 c_D=\sum_{E\subseteq D}(-1)^{|D|-|E|}f(E).
$$
Truncate to $|D|<h$. The error is zero if $|W|<h$; otherwise it is bounded by
$ (1+3^h)\binom{|W|}{h}$
since $|c_D|\le2^{|D|}$ and $\binom wj\le\binom wh\binom hj$ for $j\le h\le w$. The expected binomial coefficient in the independent model is at most $\lambda^h/h!$. Even multiplied by $1+3^h$ this is $O(e^{-150L})$ for large q.

Transfer the truncated polynomial and this degree-h majorant separately by [R42's joint estimate](../../round42/r42-X/lift.md) exactly as in R43 §3. Each intersection uses a modulus at most $Z^{2h}$, within $\exp(\log q/L)$ for large q. There are at most $(1+Z)^h$ terms, each coefficient at most $1+3^h$. The extra coefficient cost, all prefix indices, and even $\exp(O(L))$ choices of f are absorbed by the final summed error there, since $h\log(1+Z)=O(\log q/L^2)$ and k is fixed. Thus model upper bounds for the events apply with additional $O(e^{-150L})$ per event times cell population and negligible summed transfer errors. No unbounded exponential moment is transferred to the actual grid.

## 2. Testing every ratio with the same witness count

Let $F=|\mathcal W|$. Fix small $\eta>0$. In the independent model
$\Pr(F<(1-\delta-\eta)L)\le e^{-c_\eta L}$
by applying Markov to $e^{-sF}$ at small fixed $s>0$ and using the product bound $\exp(-(1-e^{-s})\lambda)$. Transfer and union over prefix indices and the k+1 lengths **only**, not over ratio classes.

For a positive squarefree $t\le(\log q)^B$, write $F_-$ for the number of these successes with $(-t/p)=-1$ (Legendre symbol). The character of $-t$ is always nonprincipal. As in [the sign table §1](report.md), the polylogarithmic modulus $4t$ is in the Siegel–Walfisz range on this prime interval. Deletions cost $o(1)$ in reciprocal sum, uniformly. Thus the plus and minus intensities are each $(1-\delta)L/2+o(L)$. At fixed $0<z<1/2$ the independent product gives
$$
 \mathbb E(2^F z^{F_-})
 =\prod_{+}(1+\pi_p)\prod_{-}(1+(2z-1)\pi_p)
 \le\exp((z(1-\delta)+o(1))L).
$$
The probability of both $F\ge(1-\delta-\eta)L$ and $F_-\le\gamma L$ is at most
$$
 \exp\{[-(1-\delta-\eta)\log 2+z(1-\delta)+\gamma\log(1/z)+o(1)]L\}.
$$
Choose small fixed $\delta,\eta$, then z and finally $\gamma>0$ so the coefficient is strictly below $-B$. Transfer this **bounded event** and sum over at most $e^{BL}$ choices of t and all prefixes and lengths. Release the cell deletion parameters as in R43 §4. We have $\gamma L$ private primes for every such negative symbol test, on a single good set of starts. This is not uniform in the gap $\log 2-B$.

## 3. Why the common primes must occur

Given U,V in the statement with small ratio class t, write $U/V=t a^2$ for a nonzero rational a. At each of the negative test primes p, $1+t a^2$ has valuation $\min(0,2v_p(a))$, since a unit cannot solve $1+t a^2=0\bmod p$. Thus
$$
 1=v_p(S_j)=\min(v_p(V),v_p(U)).
$$
The two valuations need not yet be equal: both are odd, and one may exceed one. This forces p to divide the two reduced numerators to **odd order**, the smaller order being one. The same private-prime count also ensures S itself is not square times a small integer. This proves the two assertions with the precise orders above.

[Audit](../r47-redteam/report.md)
