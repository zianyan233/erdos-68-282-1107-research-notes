SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R22-O | Prescribed cuts, all five words and strings of consecutive prime periods

Internal paper result, **conditional on survival** of an ordinary no-cancellation word. No such survival is established. The [initial candidate](candidate.md) is a working note. Here we change the offset pattern, retain cut-dependent precision, and handle all five words. It uses [R21-O §2](../../round21/r21-O/report.md) and the external prime theorem specified below. It does not use the two-lag decoder.

## 1. Statement

Take any of [the five words](../../round20/r20-O/report.md) or any fixed periodic list of positive heads $a_i$ of length $l$ with an infinite reduced positive integer trajectory
$$ b_{i+1}=f_i(b_i)=b_i(b_i+a_{i+1})/a_i,\qquad \gcd(a_i,b_i)=1,\quad b_i\text{ odd} . $$
Let $S$ contain 2 and the prime factors of all heads, and be finite. Write $s=|S|$. Fix an active probe $\ell$: either 2 or any odd prime of some head. Put $w=2$ for 2 and $w=\ell-1$ otherwise. For an odd probe require $|z|\sin(\pi/w)>4\max a_j+4$, automatic at sufficiently late rows. For probe 2 there is no size condition. At a fixed row $i$, $X=b_i$, $z=-X-a_{i+1}$, and $P$ is the lap starting there. For $j\ge1$ put
$$ D_j=P^j(z)-z=b_{i+lj}-z,\quad U_j=D_j^{(S)},\quad B_j=U_j/U_1, $$
where the superscript strips $S$. The identity uses $f_i(z)=f_i(X)$. These are positive integers: outside $S$, divisibility of $D_1$ by a prime power implies return modulo that power at every positive lag. A hit is $B_j^w\not\equiv1\bmod\ell^m$.

* At **every** fixed cut satisfying the probe condition there is a finite precision $m$ such that the squarefree periods $d>1$ with all prime factors above any fixed threshold, realized by the reflected point modulo some $q\notin S$, $q\nmid X-z$, $q^w\not\equiv1\bmod\ell^m$, have multiples of natural density one. The period is the least lap period. The actual orbit enters at the very next row with exact phase-marked period $ld$: the two distinct preimages have identical successor and a cycle has just one periodic predecessor. As in R21, finite lists can be handled simultaneously with pairwise coprime period divisors.
* Given **any prescribed finite list of distinct cuts satisfying the probe condition**, any $L\ge1$ and any reduced progression modulo $g$, a common finite precision can be chosen such that infinitely many strings of $L$ consecutive primes in the full prime sequence lie in that progression and **each prime lag hits every listed cut**. Each of those primes is itself the exact least lap period at every listed cut for some exterior prime satisfying the restrictions. The exterior primes are different across distinct (cut, lag) pairs. The string span is bounded once the parameters are fixed.

The precision may depend on the cuts and, in the second assertion, the desired string and progression. One can take a maximum of finitely many precisions. This does not give an absolute residue threshold or any lower density inside the primes.

## 2. Bounding the parts at bad primes

Write $E=\prod_{j=0}^{l-1}a_j$, $d_*=2^l$. For $u,v$ integral at $p$ throughout $h$ laps, the secant identity gives
$$ v_p(P^h(u)-P^h(v))\ge v_p(u-v)-h v_p(E). $$
This also works with $v=z$, whose orbit is integral. Hence for two lags $j,j+h$ one of their $D$ orders is at most $v_p(D_h)+h v_p(E)$. Otherwise subtract $P^h(P^j(z))-z$ and $P^h(z)-z$ to get a contradiction.

In any group of $s+1$ distinct lags of span $H\ge1$, at least one has
$$ D_j/U_j\le T_H=\prod_{p\in S}p^{\max_{1\le h\le H}(v_p(D_h)+h v_p(E))}. $$
Indeed at most one exception per prime is possible. For this **fixed** cut $\log(2+T_H)\le C d_*^H$ for some $C$: iterate the elementary height bound $\log(2+|f_j(x)|)\le 2\log(2+|x|)+O(1)$ and sum over $S$. This does not assume uniform bounds on the bad valuations of individual returns.

## 3. A finite shifted test

There is an integer $G$ depending on the cut and probe with the following property. Take any fixed finite increasing pattern of offsets with the gap after any nonfinal entry at least $G$ plus the span of the entries strictly following it. For this pattern, for some finite $m$, **at most $2s+1$ entries can miss in any positive translate** (all lags positive).

Suppose otherwise. For $m\to\infty$ fix the same $2s+2$ missing offsets on a subsequence. In the first and last groups of $s+1$ choose one bounded bad part as in §2. By passing to a subsequence fix their offsets, their positive bad parts $A,A'$ and the lag difference $h$. For the last group of span $H$, $A'\le T_H$ and $h\ge G+H$. No small bound on $A$ compared with $d_*^h$ is needed.

Take limits of these phase inputs and intermediate rows over $\mathbb Z_\ell$ along a further subsequence by successive digit selection. They are units: for an odd head prime, divisibility of $b_j$ by it would persist to the next head divisible by it, contradicting reduction; at 2 use oddness. The two limits satisfy
$$
 y=z+A U_1\zeta,\qquad y'=z+A'U_1\zeta',\qquad
 \zeta^w=(\zeta')^w=1,\quad P^h(y)=y'.
$$
Indeed $B_j$ is a unit and missing means its $w$-th power tends to one. The limits are algebraic integers, so use a common complex embedding. For a nonreal ray, $|y|\ge |z|\sin(\pi/w)$ by distance to the line through $z$. This is the reason for the size condition at an odd probe.

**Escape for a fixed cut.** If $y$ is rational, the endpoints and every intermediate value are rational integers: the endpoints are rational algebraic integers, and a negative order at any prime would persist since at negative order the output order is twice the input order minus a nonnegative number. None can be zero as the endpoint is a unit at the probe. In the normalized real coordinate $x=b/a$ each row is $x\mapsto x+(a/a')x^2$, strictly increasing along every nonzero trajectory. Thus any bounded portion of the integer orbit at the given phase cannot repeat. For probe 2 these are the only cases. At an odd probe nonreal starts escape immediately: for $|b|>4\max a_j+4$ the output has modulus at least $|b|^2/(2\max a_j)>2|b|$. The same inequality applies to large real values. Rational starts inside this disk must leave it within a bounded number of laps if the segment lasts that long, by strict increase at the same phase and the finite number of integers there. Consequently, uniformly in $A$ for sufficiently large $h$,
$$ \log |P^h(y)|\ge c d_*^h $$
for a constant $c>0$ depending only on the heads. But $\log|y'|\le \log(|z|+U_1 T_H)\le C' d_*^H$. Choose $G$ sufficiently large that $c d_*^G>C'$ and the escape time has elapsed. This contradicts $h\ge G+H$.

## 4. Period extraction and density

At a hit at a sufficiently rough lag $j$, some $q\mid B_j$ has $q^w\not\equiv1\bmod\ell^m$. A period-one prime must divide $U_1$. Its higher levels with period greater than one all have periods divisible by the first such finite period, by projection. There are finitely many period-one primes. For these first higher periods and the nontrivial base periods at divisors of $X-z$, exclude one prime factor of each by increasing the roughness cutoff. Thus a hit gives a permitted period $d>1$ dividing $j$; for sufficiently large prime $j$ it equals $j$.

Choose $r=2s+2$ offsets $b_j=M(2^{r-1}-2^{r-1-j})$ for $0\le j<r$, with $M\ge G$ a multiple of $r!$. Each gap exceeds the remaining span by $M$. The offsets leave a free class at every prime. Whenever all $n+b_j$ are sufficiently rough at least one is a multiple of a permitted rough period, by §3.

For clarity the [R21 transfer](../../round21/r21-O/report.md) works for these $r$ shifts. Take $W$ beyond all differences and the necessary exclusions, so at $p>W$ at most one shift has positive order. Against $r$ independent copies of the model with $\Pr(V_p\ge a)=p^{-a}$, the likelihood ratio on the all-zero pattern is $(1-r/p)/(1-1/p)^r$, and on a single positive order it is $(1-1/p)^{1-r}$. The first is $1-O_r(p^{-2})$ and the smaller. In the independent model, the probability of no collision at $p$ is $1-O_r(p^{-2})$ as well. Across primes these lower factors have positive product. Missing the finite period lists and having no collision are decreasing events, so R21's product-measure correlation gives a lower bound $c_W\delta^r$ for the joint finite misses with the small-prime avoidances, where $\delta$ is the individual finite miss probability and $c_W>0$. Under the weights $n^{-u}/\zeta(u)$ as $u\downarrow1$, each fixed shift changes mass by $o(1)$; by R21 the upper bound for the required tail differences is $r$ times the model probability difference between the full list and its finite truncation. Exhaust the list. Thus the full model miss probability vanishes. The nonsquarefree loss is at most $\sum_{p>W}p^{-2}$; increase $W$ and approximate by finite unions as in R21.

## 5. Consecutive primes at all specified cuts

For $t$ distinct cuts let $b=t(2s+1)$ and $m_0=(b+1)L$ (increase to 2 if necessary). Use [Banks, Freiberg and Turnage-Butterbaugh, Theorem 1](https://arxiv.org/pdf/1311.7003#page=2) with $k\ge k_{m_0}$ offsets
$$ a+M(2^{k-1}-2^{k-1-j}),\qquad 0\le j<k, $$
where $a$ is a positive representative of the prescribed reduced class modulo $g$, and $M$ is divisible by $g k!$ and exceeds all needed $G$. The monic tuple is admissible by the small-prime coincidence and the count of forbidden classes at primes $>k$; all offsets are coprime to $g$. By the theorem some $m_0$ offsets yield consecutive primes on infinitely many translates by $gn$. Apply §3 to the **whole** fixed pattern first, taking maximum precision over cuts. At most $b$ of these prime positions fail at any cut in the list collectively. Deleting them leaves a consecutive run of at least $L$ in the original list: otherwise its size was at most $b+(b+1)(L-1)$. Apply §4. Different first-entry rows or distinct periods at the same row require different exterior primes.

**Boundary.** Arbitrary cuts are covered at probe 2. For odd probes take sufficiently late cuts as in §3. No prescribed prime gap is claimed. The new prime strings do not rule out an unbounded supply of exterior primes; no high-head exclusion is proved.
