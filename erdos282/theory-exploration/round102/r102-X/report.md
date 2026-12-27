SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R102-X | A terminal-height obstruction by revealing the roots out of order

**Theorem (paper argument with finite integer certificates).** Let $\mathcal I=[0,\pi^2/6-1)\cup[1,\pi^2/6)$. For rational $x\in\mathcal I$ let $q(x)$ be its positive reduced denominator and $N(x)$ the last root of the original distinct-root square greedy expansion, taking $N=0$ for the empty expansion and $N=\infty$ for an infinite one. Then
$$
 \boxed{\displaystyle
 \#\{x:q(x)\le Q,\ N(x)\le Q^{51/25}\}\ll Q^{97/50}.}                    \tag{1}
$$
In particular a polynomially small proportion of the Farey inputs terminate by height $Q^{2.04}$. This bound is over **all** lengths, with the consecutive initial run included. It is not a claim that an input fails to terminate. In contrast to the analytic progression method in [R80-X](../../round80/r80-X/report.md), here the power is explicit and the proof uses only elementary estimates plus two integer certificates. It is an aggregate assertion, not an estimate on each fixed denominator grid.

The new mechanism is a counting rule valid in any order of disclosing the roots, not just forwards or backwards. A canceled prime layer imposes a quadratic congruence at the **last** member of its support; an unknown prime layer costs a guess at its first member. This remains valid when the prime is shared by arbitrarily many roots and the last member does not carry the highest valuation. The prefix spacing estimate reduces the number of relevant groups to at most six.

## 1. Scale, initial exception and subpower losses

Write $X=Q^2$, use base-X logarithms for exponents, and take $N\le X^{51/50}$ throughout. Remove root 1 in the upper window. Consider the first skip at or beyond 5. Before that skip the selected roots are a subset of $1,2,3,4$ followed by $5,\ldots,J$ for some $J\ge4$. If termination occurs before such a skip take J to be the final root or 4, whichever is larger. After the skip every remaining choice n is an ordinary ceiling and its successor satisfies
$$ n^{-2}\le R<(n-1)^{-2},\qquad n_{\rm next}> n^{3/2}/2 $$
for the pre-root remainder R. Indeed the first choice after a skip is ordinary, and $(n-1)^{-2}-n^{-2}<\min((n+1)^{-2},4n^{-3})$ for $n\ge5$. Refer to the remaining roots as the ordinary list. Its length is $O(\log\log X)$ and the sum of exponents of all roots before an ordinary root of exponent h is at most $2h+o(1)$ **within this list**, by summing the backwards geometric bound on $\log(n/4)$. The entire list has product at most $X^{153/50+o(1)}$.

In fact $J=O(\log X)$. Each sufficiently large prime in $(J/2,J]$ occurs just once among the initial terms. If it divides no ordinary root, its square must divide q. Thus the product of these primes is at most $\sqrt q$ times the product of the ordinary roots. For completeness the needed elementary lower bound on its natural log is $\gg J$. With $\vartheta(t)=\sum_{p\le t}\log p$ in natural logs, $\vartheta(t)\le t\log4+O((\log(2t))^2)$ follows by summing the bounds for dyadic intervals from $\binom{2n}{n}\le4^n$, allowing one extra endpoint per interval. Conversely $\binom{2n}{n}\ge4^n/(2n+1)$. Primes up to $\sqrt{2n}$ contribute at most $O(\sqrt n\log n)$ to its log by the factorial valuation formula; larger primes contribute at most once and none in $(2n/3,n]$ for n large. Hence $\vartheta(2n)-\vartheta(n)\ge n\log4-\vartheta(2n/3)-o(n)\gg n$. Take $n=\lfloor J/2\rfloor$.

Fix the initial terms at subpower cost. Primes $\le J$ are called old; all others are active. For any polynomially bounded positive integer D the number of polynomially bounded integers supported on the primes of D is $X^{o(1)}$ uniformly. To see this, primes at most $\sqrt{\log X}$ cost $\exp(O(\sqrt{\log X}\log\log X))$ choices. Above this threshold there are $O(\log X/\log\log X)$ primes in D and the total exponent in any candidate is also $O(\log X/\log\log X)$. Counting exponent vectors by stars and bars proves the claim with log-cost $O(\log X/\log\log X)$. This applies to the old primes by the upper bound for $\vartheta$ and also gives the ordinary divisor bound.

When paying such costs per root, simply guess every root below $\exp(\log X/(\log\log X)^3)$ outright, since their product is $X^{o(1)}$ by geometric growth. Above that threshold only $O(\log\log\log X)$ steps remain. Thus the total overhead is still $X^{o(1)}$. In an argument disclosing roots out of order the small roots may be guessed **at their assigned turns**, not exposed prematurely.

In the rest of the proof we use limiting exponents of nonempty dyadic boxes. There are $X^{o(1)}$ boxes: the root list has $O(\log\log X)$ entries, each polynomially bounded, and the extra products and masses needed below are also polynomially bounded after exponentiating (and squaring half-layers). Only a fixed number of additional masses is used, including the bounded number of reveal orders. We argue by contradiction. If (1) fails there are arbitrarily large X with a box whose count exponent has limit $S\ge .97$ along a subsequence. Take further subsequences for all bounded exponents used below. Accordingly errors $o(1)$ are suppressed in the limiting inequalities. The number of inputs is at most the number of root lists since their sums give the inputs.

## 2. A nearly saturated prefix

Fewer than two ordinary roots are harmless. With just one, its active part squared divides q and its old part has subpower choices, for count exponent at most $1/4$. Let $m$ denote the exponent of the penultimate ordinary root M. If $m\ge .4835$ we take the last **three** ordinary roots as the late group and denote the exponent of the third-last K by k. If K is absent in this case, the whole remainder after the fixed initial terms is $O(X^{-2m+o(1)})$, giving count exponent at most $.033$ by Farey spacing; so K is present. In case $m<.4835$ take only the last **two** ordinary roots as late group. The split may be made at the finite-X threshold, with the limiting boundary allowed on either side. Write $r=3$ or 2 for the group size and $h=k$ or m respectively. All the earlier ordinary roots form the early list. We have
$$ 3m\le 2.04,\quad 3k\le2m\ (r=3),\qquad 2h\le .967<.97.             \tag{2}$$

Let E be the exponent of the active LCM of the early list, and u the exponent of the part of q supported on old primes or primes in this early LCM. We claim
$$ 2h-E+u\le .03,\qquad E\le2h.                                         \tag{3}$$
Indeed we can guess the early LCM at cost exponent E, then obtain the roots at divisor and old-support costs by §1. The part of q described by u is then guessed at subpower cost. For each such choice the inputs are in an interval of length $O(X^{-2h+o(1)})$ above the known sum. Their denominators are multiples of a known integer of exponent u, so distinct inputs have spacing at least $X^{u-1+o(1)}$ by the cross determinant. Thus
$$ .97\le S\le E+\max(0,1-2h-u). $$
Since $E\le2h\le.967$, the second term must be positive. This proves (3).

## 3. Canceled layers and the arbitrary-order counting rule

At an active prime p with largest ordinary root valuation c, let $t=v_p(q)/2\le c$. For each level $d=1,\ldots,c$ its support is the set of roots with valuation at least d. The layer has mass $\log_X p$, subdivided as follows:
$$
 \text{canceled fraction}=\lambda_{p,d}=\operatorname{length}((d-1,d]\cap(t,c]),\qquad
 \text{paid fraction}=1-\lambda_{p,d}.
$$
Thus the total paid mass is at most $.25$ and the total mass is the exponent of the active LCM of the whole list. A layer with any cancellation has at least two members: a unique maximum at p would force $v_p(q)=2c$.

For the moment use individual roots as vertices. In any order of revealing them, a layer costs its mass at the first member of the support. If a vertex receives total first mass O and is the last member of layers of total canceled mass I, the number of choices at this step costs at most
$$ \max(0,O-2I)                                                         \tag{4}$$
in exponent, with the total subpower losses justified in §1.

To prove (4), the prime part of the chosen root n on old or already exposed primes has subpower choices; the remaining factor w has exponent at most O, because every power of any newly appearing prime is a first layer here. For a prime contributing to I let $e=v_p(n)$ and let f be the largest valuation still to come, or 0. Then the total length contributing at p is $(e-\max(f,t))_+$: the layers last revealed here are precisely $f<d\le e$. In particular whenever positive, p has appeared before and the earlier maximum is at least e, or there would be a unique global leader. Let P be the sum of already revealed ordinary terms. The denominator of $P+1/n^2$ at p has valuation at most $2\max(f,t)$ by subtracting all still missing terms and the initial segment from the input. Consequently
$$ 1+P n^2\equiv0\pmod{p^{\,2e-2\max(f,t)}} .                             \tag{5}$$
This uses rational congruences after cancellation at p; in particular $P n^2$ is a p-adic unit. No assumption that e is the largest valuation is made.

The product modulus over p in (5) has exponent $2I$ and divides the squared product of already revealed roots, so it is guessed at divisor cost. On substituting $n=n_{\rm known}w$, the coefficient $P n_{\rm known}^2$ is a unit at every prime of this modulus. Thus w is in at most $X^{o(1)}$ classes by CRT: unit square-root congruences have at most two solutions at each odd prime power and at most four at a power of 2. This proves (4). It also holds with I replaced by any smaller retained canceled mass at that vertex, since forgetting savings can only enlarge the upper bound.

## 4. Compressing to at most six vertices

Discard from the count of savings:

* all layers meeting at least two early roots;
* on the layers meeting exactly one early root, the paid portions.

The total mass set aside is at most
$$ (2h-E)+u/2\le .03                                                     \tag{6}$$
by multiplicity in the early product and (3). This mass still costs at most $.03$ in the upper bound, not zero. The retained mass meeting an early root is at least $E-.03\ge2h-.06$.

Use late vertices $0=N,1=M$ and also $2=K$ if $r=3$. The last early root, the next-to-last early root and all remaining early roots together give three more vertices $r,r+1,r+2$ in that order, padding empty positions. Their root-product exponents are at most $2h/3,4h/9,8h/9$ by geometric growth. The final one is a bulk vertex. The retained layers have the following nonnegative masses, aggregated by their supports H on these vertices:
$$
 g_H\ \ (|H|\ge2,\ \text{at most one early vertex}),\qquad
 b_H\ \ (\varnothing\ne H\subseteq\{0,\ldots,r-1\}).
$$
Here g is canceled and b is paid. Put $L=\sum(g_H+b_H)$, treating missing variables as zero. The required conditions now include
$$
 \sum b_H\le.25,\qquad
 \sum_{H\ {\rm meeting\ early}}g_H\ge2h-.06,\qquad
 \sum_{H\ni i}(g_H+b_H)\le x_i,                                        \tag{7}
$$
where $x_i$ runs through $(1.02,m)$ or $(1.02,m,k)$ and the three early bounds just stated.

For any permutation of all the vertices let $O_i$ be the retained mass first at i, and $I_i$ the retained canceled mass last at i. Each retained support meets at most one early root, so the order on these supports is unambiguous even with the bulk vertex. Reveal the bulk in any internal order and charge **no savings** there. By (4)–(6), for any subset U of the other vertices,
$$ \boxed{\quad .94\le L-\sum_{i\in U}\min(O_i,2I_i).\quad}               \tag{8}$$
Indeed a vertex with first mass including discarded portions D costs at most $O_i+D-\min(O_i,2I_i)$, and the total D is at most $.03$. For small vertices guessed outright under §1, their entire cost is subpower and no positive limiting saving is being charged there. The total exponent must be at least $.97$.

For $r=3$ there is one additional inequality. Let
$$
 V=\sum_{\substack{H\ni 2\\ H\ {\rm only\ late}}}(g_H+b_H),\qquad
 W=\sum_{i\ {\rm early}}g_{\{2,i\}}.
$$
Reveal the early list chronologically at cost at most $2k$, then K. Its first mass is V: no set-aside layer can be first here since all such layers meet the already revealed early list. Its last canceled mass is at least W. After these disclosures the full input lies in an interval of length $O(X^{-2m+o(1)})$ above a known sum, allowing count exponent at most $.033$. Thus $.97\le2k+\max(0,V-2W)+.033$. Since $2k\le(8/9)(1.02)<.937$, this implies
$$ .937\le 2k+V-2W.                                                     \tag{9}$$

## 5. Finite integer contradiction

The inequalities (2), (7), (8), (9), together with the two m ranges from §2, are inconsistent. The two supplied certificates have the following format so the finite calculation can be verified without trusting a solver or any floating-point arithmetic.

Use coordinates $(1,m,k)$ followed by the g variables in increasing integer bitmask order (vertex i has bit $2^i$), then b variables in increasing bitmask order. For $r=2$ take the unused k to be zero. All coordinates are nonnegative and the first is one. All initial rows are written as left sides $\le0$, in order:

1. $4\sum b_H-1,\ 3m-2.04,\ 2m-.967$ (negate the last row when $r=3$), $3k-2m$.
2. $.94-L,\ 2h-.06-\sum_{H\ {\rm meeting\ early}}g_H$.
3. The incident sums minus $x_i$ from (7), by increasing i.
4. For $r=3$ only, $.937-2k-V+2W$.

An internal certificate node is an array starting with the vertex permutation as a string, then the bitmask U, and then one child per binary choice on U in permutation order. In each child append the row
$$ .94-L+\sum_{i\in U}\delta_i,\qquad \delta_i\in\{2I_i,O_i\} $$
using lexicographic binary order (0 chooses $2I_i$). At least one child must be feasible by choosing the minima in (8). A leaf is an integer array of alternating zero-based row indices and positive multipliers. Their linear combination has all coefficients nonnegative with strictly positive constant, contradicting feasibility. Every row is scaled uniformly by 9000 so even the $8h/9$ row uses only integers.

Run **python3 -B verify.py** here. The independent checker reads [cert2.json](cert2.json) and [cert3.json](cert3.json), rebuilding all rows using only integers and checking every branch and leaf. The two cases have 39 nodes with 32 contradictions and 3649 nodes with 3289 contradictions respectively. The separate **python3 -B arithmetic.py** checks actual prime-level congruences in 34296 disclosure orders, including nonmaximal last valuations. **python3 -B generate.py** is optional; it searches for the certificates using a floating-point heuristic, and is not used by the checker.

This proves (1). The argument controls all terminal words at the stated height, not terminations at arbitrarily larger heights. The status of the original universal termination problem is unchanged.
