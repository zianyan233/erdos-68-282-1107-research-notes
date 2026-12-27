SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R54-O supplement | Even a return cannot save the missing step

In the [R53 gap-five case](../../round53/r53-O/report.md) on a capped climb with the indicated height margins, put $A=T+2$, $B=A+1$. The forced word through the last crossing is actually
$$ A-6 \to A-3\to A\to B\to B+3 .$$
Indeed the previous input to $A-3$ lies below $T+4$, has opposite parity, and cannot be $A-4$ (multiple of 3) or $A-2$ (T). Thus the only alternative to $A-6$ is A. In that case the turn $-3,+3$ at $A-3$ has unit cancellations by size. It forces $-1$ square modulo $A-3$ by the two-step congruence. But $A\equiv1$ or $22\bmod24$ by R53. Thus $A-3\equiv22$ or $19\bmod24$; in either case its odd part is 3 modulo 4, impossible. This also verifies why the first visit and the successful visit need not be identified.

Let z be the denominator at $A-6$, and r,s the choices from $A-3,A$. The exact uncancelled identities imply
$$
 z(z+A-3)=(A-6)((A-3)r-A),\qquad ((A-3)r-A)r=A s-B .
$$
Hence, in addition to the old adjacent square tests,
$$
 3r^2=1,\quad z^2-3z=18r\pmod A;\qquad
 (4r^2-r)^2=3,\quad z^2-4z=28r-7\pmod B.
$$
The last two use $s^2\equiv3\bmod B$. None of the displayed equations is divided by a nonunit. The [finite example search](switch.py) tests only the quartic at small divisors of B, not the entire system, and the [main result](report.md) does not need this supplement.
