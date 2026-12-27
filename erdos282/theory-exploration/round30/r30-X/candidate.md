SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R30-X | Norm squares and the gap to a square

[R29](../../round29/r29-X/report.md) exposed the primitive norm $P=(n/g)^2+(m/g)^2$. Test the other extreme of a large prime: $P$ a square. Then $Y^2=m^2+n^2$, $k=Y-m$ and $n^2=k(2Y-k)$. Let $d=4k^2-h^2$. Exactly
$$ h^2 H^2=Y(4k^3-dY)-k^4,\qquad h^2=n^2-1/R,\quad H^2=m^2-1/S. $$
These identities require **no class assumption**. For $k\ge2$ strictness gives $d>0$ and $d<4k^3/Y$. As $k\asymp h$ in this range and $Y\asymp n^2/h$, a subpower numerator should force $h=n^{1/2+o(1)}$. Check the sharp upper bound on d and the unit case: experiments include d=1, so a blanket exclusion is false locally. For $k=1,d=0$ check [R28](../../round28/r28-X/report.md) on exact halving and the following gap. Explore the independent restrictions from small next numerators on $4k^2-d$ dividing $n^4$ up to small factors and, when present, the square on the left. Seek a theorem not restricted to one small numerator or isolated norm by including short intervals around squares. [First check](right.py).
