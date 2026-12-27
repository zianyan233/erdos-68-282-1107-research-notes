SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

**Draft only; superseded by the report and red-team corrections.**

# Refinement to investigate: count even when the Pell norm varies

In the nonsquare-au box, the identity for m gives
$$\|\sqrt{a/u}(n^2-u/(2a))\|\ll (D+U^2/A)/(Q\sqrt U)$$
by difference of squares with $2an^2-u>Q$; check the term U squared carefully. For $N\asymp\sqrt{Q/A}$, seek a count per a,u of
$$
 Q^\epsilon\left(\sqrt N+N(D+U^2/A)/(Q\sqrt U)\right).
$$
The apparent U squared term is **not** a problem at $U\sim Q^{3/4}$: actually $u\ll\sqrt{AQ}$ by the very first greedy ceiling! This also makes the Pell/trivial interpolation target far from optimal. In particular the naive balance $U=Q^{3/4}$ for $A=1$ is impossible. Use $2a n^2-u$ in the phase and, for the high-Z range, $U^2/A\ll Q$. At $U\sim Q^{1/2}$ the width from this term is comparable with $Q^{-1/4}$.

Averaged Weyl proof to check: with $H\le1/(\text{constant times width})$ use a Fejer kernel through H to majorize the interval. For $\alpha=2\sqrt{a/u}$, differencing the quadratic sums $S_h$ gives
$$
 \sum_{h\le H}|S_h|^2\ll HN+Q^\epsilon\sum_{j\le HN}\min(N,\|\alpha j\|^{-1}).
$$
Since $\|j\alpha\|\gg (j\sqrt{au})^{-1}$, choose a Dirichlet approximation denominator r between $cN\sqrt{H/\sqrt{AU}}$ and $C N\sqrt{H\sqrt{AU}}$. Grouping into blocks of r gives $O_\epsilon(Q^\epsilon HN(1+( \sqrt{AU}/H)^{1/2}))$. Thus the count per pair should be
$$
 O_\epsilon(Q^\epsilon(N/H+\sqrt N(1+(\sqrt{AU}/H)^{1/4}))).
$$
Even with H only a small power this beats the trivial count. Alternatively use a geometric argument on **near-typical first step**: for almost every q and small a, $u\gg Q^{1/2-\eta}/\sqrt a$ by elementary counting, so $a^4u^2\gg a^3 Q^{1-2\eta}$. At the desired loss $L^8=Q^{2-\epsilon}$ one needs only $D\ll Q^{1-\epsilon+2\eta}/a^3$. Combine Fejer with range split and count uniformly in a. Check where H collapses when $A$ grows. The expected typical exponent for a=1 is $1-(1+5/4)/8=23/32$ or smaller, since the full $t=2$ case uses a stronger budget. Do not assert any of this before proving the dyadic optimization. Use no external assumptions.

For loss $L^8=Q^s$ try $s=2$ (exponent $3/4$) first. With $x=\log_Q A,y=\log_Q U$, the log exponents for the trivial and Pell counts are respectively $1/2+x/2+y$ and $s-3x-y$. In boxes where both are at least 1, $y\le(1+x)/2$ and $3x+y\le s-1$. Take $h=\log_Q H$ about $\min(1+5y/2+4x-s,1+x-3y/2)$, if positive. The $N/H$ and averaged Weyl counts have exponents $1/2+x/2+y-h$ and $1/4+3x/4+y+\max(0,(x+y)/2-h)/4$. Optimize this actual minimum of bounds; $s=9/4$ may well be too optimistic due to growing a. Square au and D need separate treatment. Note rationality of the phase only depends on au; in the square case there are $O_\epsilon(Q^\epsilon\sqrt{AU})$ pairs by common squarefree part.
