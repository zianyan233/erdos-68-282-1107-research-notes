SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R43-O | A charge incurred before the first loss of a denominator power

We work on a fresh reduced suffix of a hypothetical survivor of **original odd greedy**. Use the [step laws](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT.md) and [R42 §§1–3](../../round42/r42-O/report.md), including its paper progression sieve. For a segment let
$$ E=\sum_i(a_{i+1}-a_i-3)_+,\qquad G=a_{\rm end}-a_{\rm start}. $$
Fix $0<\rho<1/2$. All estimates are paper deductions, not formalized.

**First loss.** Suppose at some state of numerator $Y<X^{h+1}/4$ the denominator contains $p^h$ for each of k distinct primes in $[X,2X]$, with $k\ge2$ and **fixed integer** $h\ge2$. If any of these powers is subsequently lost, then **strictly before** the first losing step,
$$
 E\gg_{\rho,h} X^{h-1} k(k-1)(\log X)^\rho . \tag{1}
$$
It suffices merely to reach numerator $X^{h+1}$, and X is sufficiently large. Thus at h=2 the threshold for the log gain is a climb of order $X^3$, not $X^4$. The result concerns the loss of even one copy, not necessarily the disappearance of a prime. It does not require that some powers still be present after a high excursion.

## 1. Use three primes, not four

Take any growing positive gain G. Suppose a set of primes $m<p\le A G^{1/3}$ is present in all reduced denominators on the segment, for fixed $A>0$, $9\le m\le\lfloor(\log G)^\rho\rfloor$. Write $W=\sum_p1/p$ and $V=\sum_{p<s}1/(ps)$. Then
$$
 1+E\gg_{\rho,A} G\,m V/(1+mW)^2 .\tag{2}
$$
This extends the simultaneous bound of R42 to the cube-root range. The statement is trivial with fewer than two primes.

At each integer level y above the starting numerator up to the final numerator, require $3\mid y$. Count by a and b the numbers of primes whose residues $y\bmod p$ belong respectively to
$$
 U=\{1\le j\le m-3:j\equiv1\bmod3\},\quad
 V_0=\{1\le j\le m-3:j\equiv2\bmod3\}.
$$
Put both counts zero if $3\nmid y$. A prime can fill only one slot. Set $Z=ab$, $D=a+b$. The ordered pair mass is
$$ M_*=\sum Z\asymp Gm^2 V $$
since each pair of assignments has $G/(3ps)+O(1)$ hits and $G/(3ps)\gg_A G^{1/3}$. By R42 each such class apart from $o(G/(ps))$ hits lies in the **same** exceptional set of size $O(m(1+E))$. Indeed a constant run ending at the first crossing by ones hits a forbidden input, and a run by threes must either land on a multiple of three from a multiple of three or hit a forbidden input. The sieve on that class admits m by taking $\rho<\rho'<1/2$. Thus only $o(M_*)$ mass is outside the common set.

The improvement uses
$$
 \sum Z(D-2)\ll_A M_*\,mW .\tag{3}
$$
For each ordered pair of slots count a third distinct prime t in either role. Each triple of assigned residues costs at most $G/(3pst)+1\le (1+3A^3)G/(3pst)$. Summing over at most m third residues and then t gives (3). This is a moment **weighted by pairs**, not the second moment of Z. In particular if $mW=o(1)$ almost all pair mass occurs on levels having exactly two occupied slots.

In general choose a fixed $B_A$ large enough that levels with $D>2+B_A mW$ carry at most $M_*/4$ pair mass by (3). On the rest, $Z\le D^2/4\ll_A(1+mW)^2$. Therefore the common exceptional set contains $\gg_A M_* /(1+mW)^2$ different levels, proving (2). No assumption of independent CRT events in an interval shorter than a four-prime modulus is used.

## 2. Simultaneous accounting at the starting denominator

From a fixed start Y consider a finite path whose maximum numerator is B. For every sufficiently large real scale T with $4Y<T\le B$, let
$$
 \mathcal P_T=\{p:\ m_T<p\le 3T^{1/3},\ e_p=v_p(b_{\rm start})>0,\ p^{e_p+1}\ge T\},
 \qquad m_T=\lfloor(\log(T/2))^\rho\rfloor .
$$
Use $W_T,V_T$ as above on this set. For any collection of such scales separated by factors of at least 4 one has
$$
 E\gg_\rho \sum_T T\,m_T V_T/(1+m_TW_T)^2 .\tag{4}
$$
Indeed, up to and including the first crossing of T all these starting powers persist. Losing $p^{e_p}$ requires $g\ge p^{e_p+1}$ but $g<a_i<T$ on every step up to this crossing. Restrict to the segment from the first crossing of $T/4$ to the first crossing of T, using first crossings **from the original start**. Outputs are strictly less than twice their inputs, so the segment has gain in $(T/2,2T)$ and (2) applies with $A=4$. These segments have disjoint steps. The argument still works on any chosen subset of each $\mathcal P_T$. To absorb the additive 1 separately, if two primes are present, the largest reciprocal r satisfies $r\ge 1/(3T^{1/3})$. When $m_T W_T\le 2$ the right summand is $\gg T^{1/3}$ by just one pair. Otherwise $r<1/m_T<W_T/2$, so $2V_T\ge W_T(W_T-r)>W_T^2/2$ and the summand is $\gg T/m_T$. Empty contributions need no bound.

Take $T=X^{h+1}$ and the specified k primes, present in this scale's set for large X. Their reciprocal sum is $O(1/\log X)$ by the elementary prime upper bound in [R40 §2](../../round40/r40-X/report.md); $m_T W_T=o(1)$ for this subset. If any power is lost, its payment input exceeds T, and the first crossing of T is earlier than the losing step. Substitution in (4) gives (1).

**Limit.** There is no assertion that such prime powers occur often, nor any upper bound on E. For exponent one the threshold $X^2$ does not supply growing pair-class lengths and (1) has not been obtained by this argument; [R41](../../round41/r41-O/report.md) uses a different mechanism.

[Finite triple check](triples.py) · [review](../r43-redteam/report.md)

## 3. Clearing a band of powers costs an additional factor of k

Stop once at most one of the k tracked powers has **never yet** been lost, assuming this happens. A returning power does not join the list again. On this segment
$$
 E\gg_{\rho,h} X^{h-1}k^3(\log X)^\rho .\tag{5}
$$
Indeed run stages up to the next loss, beginning with $l\ge2$ remaining powers. If the peak through its payment input is at least $X^{h+2}$, apply (4) with that scale and this group to obtain $\gg X^h l(l-1)(\log X)^\rho$. If the peak is smaller, apply (1) to the stage. Only **one** power can be lost at the payment because two require $g\ge X^{2h+2}$. The output is below $2X$ by $ga_{\rm out}<2a_{\rm in}$, in particular below $X^{h+1}/4$ for large X. The next stage therefore has the required starting height. Among the first $\lfloor k/2\rfloor$ stages a tall stage alone suffices as $k\ll X$ and $l(l-1)\gg k^2$ there, or all those disjoint stages contribute (1). This amplification uses the restart principle of [R41 §2](../../round41/r41-O/report.md) but does not require any low-output contradiction.
