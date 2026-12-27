SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# First-loss calculation to audit

The [G8 proof](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/R2_GROWTH.md) still gives first loss before z and 3 present at loss up to $Q<9P/4$ (use $g_j<4Q/P<9$). Hence $g=P^2$, output below $9/2$ and necessarily 4. Since $P\nmid a$, $ad-b=4P^2$ and P disappears, both b and d have P-order exactly one. Thus $B=(af-4P)f\equiv a-4\bmod8$.

Explore necessity of $4,7,10,13$. All these first steps start with 3 in the denominator. At heights below 9 it cannot disappear. A step to 2 is fatal there; at 4 only 5 or 7 are possible with unit cancellation. The [raw probe](landing.py) allows 5 to go only to 2 or back to 4; incoming -1 at 4 cannot continue. At 7 with incoming 3 the only alternative to 10 not immediately fatal would be 4 with g=3. But its new denominator would be $(7d-12)d/3\equiv1\bmod8$, so no exit at 4. At 10 with incoming 3 the probe gives only 13. Thus $B\equiv5\bmod8$, $a\equiv1\bmod8$. Moreover mod 5 the denominators at 7 and 10 must be $B(B+7)/4$ and then its square divided by 7 respectively. The latter must equal $-13$ modulo 5, forcing $B=1,2\bmod5$. Consequently $a=-P^2\bmod5$ is forbidden by the discriminant $4P^2+aB$. Audit all cancellations by direct enumeration of b rather than only by necessary tests, and see if a substantially longer forced segment follows.
