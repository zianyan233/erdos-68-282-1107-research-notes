SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R45-X | Excess forced by the early digits, regardless of terminal height

On the [two original square greedy windows](../../round38/r38-X/report.md), take a reduced numerator uniformly at each integer denominator q tending to infinity. Use the notation of [R44](../../round44/r44-X/report.md) for a finite word ending at N. The actual **integer quotient** there is
$$
 U=\frac{Q_0 WN}{s(L)^2 b(L)^3 T_2}
   =\frac{Q_0 s(N)^3}{\kappa\,s(L)^2 A^3 T_2}\, .
$$
This paper argument does not bound the number of late roots or assume any special factorization of N.

Write $\ell=\log\log q$. Use the early list of [R40 §§3–4](../../round40/r40-X/report.md) with
$$
 u=\ell^4/\log q,\quad H=\log(1/u),\quad \rho=3/2+1/H,\qquad
 r=\left\lfloor\frac{\log(1/(20u))}{\log\rho}\right\rfloor
 \sim\ell/\log(3/2).
$$
These are the first r chosen roots from the first one at least $P=\exp(\ell^4)$, including that one.

**Conclusions.** Except on $o(\varphi(q))$ inputs the list exists, and from that list alone one can compute an integer B such that
$$
 \log B=(1+o(1))r\log r,\qquad
 \text{if termination occurs at any height,}\quad B\mid U . \tag{1}
$$
In particular for every fixed $C\ge0$ the number of inputs terminating at **any** height with $U\le\exp(Cr)$ is at most
$$
 \varphi(q)\exp(-r\log\log r+O_C(r)). \tag{2}
$$
This is smaller than $\varphi(q)$ divided by any fixed power of $\log q$. It is a restriction on the entire finite identity, not an upper bound for how many starts terminate in total. The new factor multiplies the actual $s(L)^2 A^3 T_2$; it need not replace the distinct prime guaranteed by R44. In particular one may intersect the typical sets from (1) and [R44 (3)](../../round44/r44-X/report.md) to use both gains, without claiming (2)'s rate for that intersection.

## 1. The divisor, even if all later maxima change

For each prime p let $z_p=2$ for split primes ($1\bmod4$), 3 for inert primes ($3\bmod4$), and 5 at 2. In the list of r p-orders discard the $z_p$ largest entries (or all if shorter). Let $v_p(B)$ be the sum remaining. Equivalently, writing $C_{p^a}$ for the number of selected roots divisible by $p^a$,
$$
 \log B=\sum_p\log p\sum_{a\ge1}(C_{p^a}-z_p)_+ . \tag{3}
$$
These exponents can only increase upon adjoining more roots, no matter which roots become the largest. Apply the operation instead to the **full** terminal word. We need that the removed sum is at least the amount subtracted from the total order in forming U.

Write $h=v_p(L)>0$, $f=v_p(q)$. For split and inert primes with $f<2h$, the required number of maxima follows by reducing the square sum as in R44 §1. If $f=2h$, $Q_0$ compensates all but one maximum. At 2 for odd q, the net amount removed in U is $5h-1$: when $h=1$ there are at least four maxima, and for $h\ge2$ either at least eight maxima or four maxima and an order $h-1$ by the mod-eight calculation of R44. For even q the required amount is $3h-f$. For $f=2h$ one maximum suffices, for $f=2h-1$ two suffice, otherwise at least four are available. This proves the divisibility. The selected list need not even be consecutive for this deterministic implication.

## 2. Growing-length residue transfer without an independence hypothesis

The following observation also allows counting rare prefixes. For **any** integer $1\le M\le\exp(\ell^4/2)$, the joint law of the r roots modulo M differs from the product of r uniform residues by at most
$$
 O(\exp(-c\ell^3)) \tag{4}
$$
in total variation for some absolute $c>0$. Missing or unsuitable lists can be given a failure label of this same small total probability. There is no coprimality condition between M and q. This lemma is confined to the early list and is not the sparse-cell estimate of R42.

First use uniform real input on the lower window; translation by 1 handles the other. Condition on the entire history of decisions at integer roots below P. Remove the event of taking every root from 5 through $\lfloor P/2\rfloor$, of probability $O(1/P)$ by R40 §3. Every retained history now has ordinary ceilings at its next selected root and thereafter. Its residual is uniform on some **initial interval** $[0,b)$ with $b\le(\lceil P\rceil-1)^{-2}$, ignoring null endpoints. Indeed the lower bounds from past acceptances are precisely bounded by the current partial sum, and the constraints from skips are upper bounds. If the last integer below P was skipped, it gives the displayed bound on b. If it was taken, this was an ordinary choice after a skip and its post-subtraction residual is even smaller than the inverse square of its successor. After conditioning on the next selected integer the new residual again has an initial interval. Its length cannot increase. Exact zero histories have zero real measure.

For a uniform residual on this interval the next root n has probability equal to the length of
$[n^{-2},(n-1)^{-2})\cap[0,b)$ divided by b. Beginning at the least n with $n^{-2}<b$, these probabilities have at most one clipped first term followed by decreasing full widths, and maximum $O(\sqrt b)$. For example the full widths are $O(n^{-3})$ and $n>b^{-1/2}$. By summation by parts against any residue class minus $1/M$ (partial sums bounded by 1), each residue has error $O(1/P)$. The total variation per step is $O(M/P)$ **uniformly in every such history**, even if the actual interval is extremely short. Iterating by the triangle inequality gives $O(r M/P)$ for the real word. The same weights imply for every positive integer t
$$
 \Pr(n\equiv 0\pmod t\mid\text{history})\ll 1/t . \tag{5}
$$
Here the notation means the probability of divisibility by t. For $t\le b^{-1/2}$ use the single-residue estimate with error $O(\sqrt b)$; otherwise sum $O((jt)^{-3}/b)$ for $j\ge1$.

To pass to the reduced grid, restrict only now to the R40 good prefixes whose i-th list root is at most $U_i=q^{u\rho^i}$. The total omitted probability on both the real and reduced grids is $O(r e^{-2\ell^4/H}+q^{-4/5}+P^{-1})$ by [R40 §3](../../round40/r40-X/report.md), omitting the discrete endpoint terms for real inputs. Each remaining prefix through the last selected root is an interval of original inputs. There are $O(U_r^3)$ such prefixes, $U_r\le q^{1/20}$. Inclusion-exclusion gives an absolute count discrepancy $O(2^{\omega(q)})$ per interval against its length times $\varphi(q)$. After normalization by the window population this contributes $q^{-17/20+o(1)}$ in total. The comparison works for **any event depending on those whole roots**, even beyond the modulus events in (4). We do not condition the real transition law on passing future cutoffs.

## 3. Typical size

Set $S=\sum_{p\le r}C_p\log p$. In (4) use the product of primes up to r as M. Its log is $O(r)$ and the uniform CRT law gives independent Bernoulli hits of means $1/p$ over both primes and list positions. Hence
$$
 \mathbb E_{\rm model}S=r\log r+O(r),\qquad
 \operatorname{Var}_{\rm model}S\ll r(\log r)^2 .
$$
Here $\sum_{p\le r}\log(p)/p=\log r+O(1)$ follows by expanding $\log(\lfloor r\rfloor!)$ in prime powers: replacing floors by their arguments costs $O(r)$ by the elementary prime bound of [R40 §2](../../round40/r40-X/report.md), and higher powers cost $O(r)$ as well. The variance bound uses $\log p\le\log r$. Chebyshev and transfer of the deviation event give $S=(1+o(1))r\log r$ in probability. Trimming at the first-power level costs at most $5\sum_{p\le r}\log p=O(r)$.

For the matching upper estimate use the real history law (5) at one time, or sequentially at two specified times. The expected log contribution from all higher powers before trimming is
$O(r\sum_p\log(p)/(p(p-1)))=O(r)$. For $p>r$ the first-power trimmed count is at most $\binom{C_p}2$. Its total expected log contribution is
$O(r^2\sum_{p>r}\log(p)/p^2)=O(r)$ by dyadic summation of the elementary prime bound. Markov, followed by the whole-prefix comparison in §2, proves (1). This argument transfers probability bounds, not an unbounded expectation across a grid.

## 4. Probability of near equality and the scale of the test

If $B\le e^{Cr}$ then $S\le(C+O(1))r$. In the same uniform model
$$
 \mathbb E_{\rm model}e^{-S}
 =\prod_{p\le r}(1-1/p+1/p^2)^r
 =\exp(-r\log\log r+O(r)),
$$
by the reciprocal prime sum in R40 §2 (or summation by parts in §3). Markov and (4) give (2). The discarded probability is negligible on this scale.

There is a matching lower estimate **for the certificate event**, not for termination:
$$
 \Pr(\text{good list and } B=1)
 =(1+o(1))\prod_p\Pr\{\operatorname{Bin}(r,1/p)\le z_p\}
 =\exp(-r\log\log r+O(r)). \tag{6}
$$
Indeed $B=1$ means exactly $C_p\le z_p$ for all p. For $p\le Y=r^3$ transfer the entire primorial using (4), since its log is $O(r^3)$. Write F for the corresponding finite product. It is at least the probability of no hits, $\prod_{p\le Y}(1-1/p)^r=\exp(-r\log\log r+O(r))$, and at most the bound from S. For each $Y<p\le e^{\ell^2}$ separately include p in that modulus. The probability of passing the small-prime test and failing this p is at most
$F\binom r2/p^2 +O(e^{-c\ell^3})$. The sum is $o(F)$, including all transfer errors. For larger primes apply (5) twice and a union bound on the real list, then transfer the union just once: the cost $O(r^2 e^{-\ell^2}+e^{-c\ell^3})$ is $o(F)$. The omitted model product also differs from 1 by $O(r^2/Y)$. This proves (6).

**Scope.** Even if U must exceed every fixed power of $\log q$ for almost all terminal starts in the stated absolute-count sense, it may be arbitrarily large. Nothing here proves existence of a nonterminating rational input. The bound is measured against **all** starts, not conditioned on eventual termination.

[Local tests](surplus.py) · [finite probability checks](law.py) · [internal audit](../r45-redteam/report.md)
