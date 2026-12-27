SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R29-O | Inside an actual constant-jump block

Use [R28](../../round28/r28-O/report.md) but stop optimizing its logarithmic exponent. For a no-cancellation block of common jump $v>0$,
$$
 b' = b(b+a+v)/a,\qquad
 b'+v=(b+v)(b+a)/a,\qquad
 X=(a-v)(b+v),\quad X'=X+(b+v)^2.
$$
Thus $X$ has a telescoping linearization at the fixed denominator $-v$. At a prime $p\nmid v$, normalize by $v$ between consecutive heads divisible by $p$. The successor of the first such head starts at normalized head 1; its denominator must survive $p-1$ rows and reach $-1$ modulo $p$. [First test](blocks.py) finds unique viable starts at 3 and 19 among odd primes below 400, so all those interior normalized denominators are $-1$. A unique start does not imply a unique lift. Track the valuation of $X$ and loss or gain of digits through heads of large prime-power order. Seek either an actual obstruction on joining long plateaus to variable neighboring steps or a rigorous bound on detectable information loss. The constant fixed point is negative; formal local trajectories alone cannot exclude the positive integral one.
