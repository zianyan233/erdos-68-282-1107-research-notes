SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R64-X | Joint restrictions even if many primes use the same two roots

Use the [R63 sample and selection rule](../../round63/r63-X/report.md), in particular the smaller-root convention for square discriminants. Keep $L=\log\log Q$, $P_0=\exp(L^4)$, $P_1=Q^{1/L}$, and the remainder U just after all choices up to $Q^C$ for fixed $C\ge1$. For fixed $\epsilon>0$ as there this is uniform for $1\le w\le Q^{1/21-\epsilon}$. Write $\mathcal D$ for the product of all selected primes.

With probability tending to one,
$$
 Q^{1/L^2}\le \mathcal D\le Q^{1/\sqrt L},\qquad
 V_D=-D^2 U\bmod D^2\in \mathcal S_D\quad(1<D\mid\mathcal D),
$$
where $\mathcal S_D$ is the set of unit squares modulo $D^2$, of size $\varphi(D^2)/2^{\omega(D)}$. The following simultaneous statement is stronger than testing one coordinate at a time.

* Fix **in advance** one rule giving for each $Q,w,X,Y,g,D,t\bmod D$ a set of at most $|\mathcal S_D|/\log Q$ values. With probability tending to one, **no** $1<D\mid\mathcal D$ has $V_D$ in its assigned set.
* Even with $t\bmod D^2$ supplied, the same holds for sets of size at most $D/\log Q$.

The sets can be arbitrary, not necessarily products or intervals. The rule may not otherwise see the sampled t, q, later digits or $\mathcal D$ apart from the proposed argument D. In particular it can be applied with $D=\mathcal D$; no independence from the event that D is the full product is used. The probability bound is uniform over rules, **not** a simultaneous claim over all possible rules at one point. There is no algorithmic complexity assumption.

## 1. Size of the observable product

From the CRT count in R63 §3 the expected log-product is at most
$$ 2\sum_{p\le P_1}(\log p)/p+o(1)\ll\log P_1, $$
by the elementary estimate of [R40 §2](../../round40/r40-X/report.md). Here the total residue rounding error is still negligible with the extra logarithm. Markov gives the upper bound. For the lower bound count just primes $Q^{1/L^2}<p\le P_1$. Their inert reciprocal mass is $\tfrac12\log L+O(1)$, and removing the bad primes of $wXY\Delta$ costs $o(1)$. On square cells we take one root. On nonsquare cells the character sum in [R63 §4](../../round63/r63-X/report.md) restricted to this range is $O(1)$ outside a vanishing fraction: for $w\le(\log Q)^{10}$ the **whole** band is now above $\exp(\sqrt{\log Q})$, for larger w the small- and large-prime bounds are $o(1)$ in probability with either endpoint clipped, and the intermediate band costs $O(1)$. Conditional CRT variance over this band is $O(\log L)$ by the same argument as R63 §3. Thus $(1/2+o(1))\log L$ such primes are selected in probability. This proves the lower bound without treating a fixed tolerance in R63's count as a shrinking tolerance.

## 2. The joint lifting law

Restrict first to the high-probability event of R63 §5 that the first pair is through the cut and the selected primes do not occur again through that cut. The order of U at every such p is exactly $-2$. With $n=Dh$ one gets the identity
$$ V_D\equiv h^{-2}-Dt/(whm)\equiv(h^{-1}-Dt/(2wm))^2\bmod D^2. \tag{1} $$
All inverses are of units. This formula may also be evaluated immediately after the first pair, without any restriction on later choices; this is the version used in the probability count. It is not the unscaled list of individual $R_p$: at p one must multiply that coordinate by $(D/p)^2$.

In a fixed R63 counting cell and for a proposed product D of eligible primes, take t uniform modulo $D^3$. Selection of this subset requires an allowed n-root at each p and exact valuation one. Conditional on an allowed $t\bmod D$, the lifts with the exact valuations make $h\bmod D^2$ uniform among units by the simple-root derivative calculation at each p and CRT. The constant translation of the inverse is a multiple of D. Thus (1) is uniform on $\mathcal S_D$. If we condition further on an allowed $t\bmod D^2$, the residue $h\bmod D$ is fixed; the $D$ lifts give each lift of this h once. Formula (1) then fills exactly D values with equal multiplicity one: squaring has unit derivative and the correction term is fixed. Both catalogue probabilities are therefore at most $1/\log Q$ **conditional on selecting the proposed subset and the supplied digits**. There is no conditioning on its complement.

## 3. Paying for every subset

By §1 it suffices to try squarefree products $1<D\le Q^{1/\sqrt L}$. For the counting in §2 the number of classes per product and the number of products are both $Q^{o(1)}$. In each R63 cell, $D$ is coprime to $wXY$ and thus to g. Listing all residues and using inclusion-exclusion for the exact g condition as there costs in aggregate $w^5 Q^{o(1)}$, negligible by the power margin in the sample size. The main term **for each cell** divided by its size is at most
$$ \frac1{\log Q}\sum_D\prod_{p\mid D}\frac2p
 \le\frac1{\log Q}\exp\left(2\sum_{\substack{P_0<p\le P_1\\p\equiv3(4)}}1/p\right)
 \ll\frac{\log P_1}{(\log Q)\log P_0}=L^{-5}. $$
Here $2/p$ upper bounds the unconditional probability of selecting p. Thus joint avoidance is simultaneous over all subsets, even if the tested subset is chosen after seeing the returns. This step uses neither a uniform model on the whole long orbit nor any stochastic independence in the tail.

## 4. Application to termination

Suppose the same two later roots x and y are the **only** later multiples of each prime in a selected subset D. Each of their p-orders must be one. Otherwise the highest order exceeds one, and scaling the remaining finite sum by that highest squared power gives either one nonzero square or two nonzero squares summing to zero modulo $p\equiv3\bmod4$, impossible. Write $x=Dr,\ y=Ds$. Then
$$ -r^{-2}-s^{-2}\equiv V_D\bmod D^2 . $$
Other later terms vanish after scaling. Hence in the above probability sense no rule of the indicated sizes can supply even the possible **sum residues** for such a pair, at any nonempty subset. In particular lists of pairs of cofactor residues with these cardinality bounds fail too. The same restriction applies if there are more returns and a rule predicts their combined scaled contribution instead. This does **not** rule out arbitrary late roots carrying those residues; the argument has no bound on how many different predictions a general terminating tail would need.
