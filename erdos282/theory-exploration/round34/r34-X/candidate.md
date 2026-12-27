SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R34-X | Target the opposite initial class, without a long run

Write $R=a/b,\ b=an^2-B$, with small $a,B$ and **nonsquare** $aB$, so $S=R-1/n^2$ changes square class. For the next root m put $W=S-1/m^2$, $L=\operatorname{num}(S)m^2-\operatorname{den}(S)$. With $g_1=(m,n),g_2=(m,b)$, exact reduction gives $L\le\operatorname{num}(W)g_1^8g_2^4$. Test in [change.py](change.py). Seek a power saving over X for the number of possible n in $[X,2X)$ with $a,B,\operatorname{num}(W)\le X^\epsilon$ for a fixed positive epsilon. No assumption on longer trajectories.

* If both gcds are small, then L is small, forcing $\sqrt{a/B}n^2-\sqrt{B/a}/2$ very close to an integer, by the second-order expansion of the reciprocal root. Use quadratic spacing.
* For a medium gcd d, sum over its possible values. The progression mod d is either zero or a root of $an^2=B\bmod d$. On each progression require $\sqrt{a/B}n^2/d$ within $O((1+\sqrt{B/a})/d)$ of an integer. Leading coefficient $d\sqrt{a/B}$ has a rational-approximation lower bound losing just d times a small factor. Derive elementary differencing bounds on length $X/d$, aiming through $d=X^{3/5}$.
* For large d, put $j=n^2/d$ or $b/d$, respectively. Then $\sqrt{a/B}j$ or $j/\sqrt{aB}$ is within $O((1+\sqrt{B/a})/d)$ of an integer. Use linear separation for $j\ll aX^2/d$. Recover n: in the first case **n divides j**, not just the reverse square divisibility; in the second case $an^2=B\bmod j$ has few roots and $n\equiv t\bmod j$ costs $1+X/j$ on the correct dyadic range. Audit the powers, not just asymptotic constants.

Combine with R33 only with its own hypotheses; distinguish class-changing results from arbitrary initial gaps.
