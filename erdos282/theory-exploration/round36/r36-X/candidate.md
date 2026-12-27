SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R36-X | Aim at the entire first-root box, no slope restriction

Let $X\le n<2X$, $b=an^2-B$, $0<B<a(2n-1)$, $(a,B)=1$. First fix a. Seek a power saving vs $X^2$ for **all** starts with second reduced numerator $\le X^{5/2-\tau}$ for any fixed $\tau>0$, including zeros. The predicted exponent is now 5/2 rather than 3/2 because $a_1=B/(B,n^4)$ is usually of order $X^{1+o(1)}$. [Arithmetic checks](box.py).

Remove $B<X^{1-\delta}$ and $(B,n)>X^\delta$ cheaply for small $\delta$. Put $x=n\sqrt{b/B}, m=\lceil x\rceil,\ u=(n,m), v=(b,m)$. For small u,v use the [R35](../../round35/r35-X/report.md) arc with $L\le\operatorname{num}(W)(uv)^4$ (here b need not factor). For $u$ large, at fixed n count B via the arc $x/u$ for each divisor u of n. For large $v\le X^{4/5}$ fix n and vary B on $B\equiv an^2\bmod v$; on $B\asymp Y$, the phase $x/v$ has scale $F\asymp X^2/(v\sqrt Y)$, progression length $T=Y/v$. The fourth derivative proof requires $F^{1/4}\ll T X^{-\gamma}$; at $v=X^{4/5}, Y=X$ there is still .025 of exponent to spare. Sum $Y/v$ harmonically. Check all frequency and margin costs.

For $v\asymp D>X^{4/5}$, **reverse** the variables, fixing B. Put $t=m/v$, $j=b/v$. Then
$$ t\ll X^{3/2+\delta/2}/D,\qquad
 0\le\sqrt{aB}\,t-j <(B+\sqrt{aB})/D $$
by $b\le x\sqrt{aB}=\sqrt{b(b+B)}<b+B$. Recover n via $an^2\equiv B\bmod j$, with $(j,B)\le (n,B)^2$ and $j\asymp X^2/D$. Count every copy even for $j<X$. Thus per B expect cost $X^{3/2+O(\delta)+o(1)}D^{-1}(1+X/D)(1+D/X)$, worst exponent .9 at the split. No irrationality assumption. Check uniformity when a grows; then relate to the sharp cap on the next root for a third-step test, not a claim of independence along a trajectory.
