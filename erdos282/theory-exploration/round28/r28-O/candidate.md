SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R28-O | The last descent, three or more centers

[R27](../../round27/r27-O/report.md) loses the exponent $1/3$ on exceptional descent sizes. Seek a stronger exponent first for $J=3$, not just a fixed-length constant. For $-d,v,w,t$ at the bottom $y$, if either $vw$ or $wt$ is nonsquare the bottom and that later pair already give total density 1. For $J=3$ all others have $v=w=t$. For $d>3v$ the second test fails exactly if $v(4d-3v)$ is square. At $y+2v$ the three signs are on
$$ -7,\quad 4v(3v-d),\quad 4v(2d-3v). $$
The test fails only on a square of the last expression or the triple product. [Experiment](turn.py) finds simultaneous losses do occur at larger caps. Check whether intersection of two losses is at most logarithmic by completing the square and using a fixed Pell equation. For $J=3$ the last positive switch already has density $1/2$. Try a fourth center or additional backward rows to remove the remaining bottleneck.

Generalization: for $vw,wt$ squares the denominator $Z$ at $y$ satisfies $Z(Z-w)=\pm(v+w)\sqrt{wt}$ modulo primes dividing $y+v+w$. Retain the nonsquare discriminants as sign demands and for each rational root demand a negative sign on $(v+w)^2+4(d-v-w)Z$. At simultaneous failures use that distinct primitive linear polynomials in $d$ have pairwise bounded gcd. Check for coincidences of zeros with $v-v^2/(4\sqrt{vw})$ before inferring a Pell bound.
