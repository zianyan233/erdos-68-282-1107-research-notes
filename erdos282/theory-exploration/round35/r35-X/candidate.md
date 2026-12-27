SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R35-X | The opposite defect scale

[R34](../../round34/r34-X/report.md) treats a small absolute defect $B=an^2-b$. Try the opposite end, $B/n=U/V$ reduced with small U,V,a. Write $n=Vk,\ A=aV^2,\ z=Ak-U,\ b=kz$. Then $S=U/(n^2 z)$ and $m=\lceil Vk\sqrt{z/U}\rceil$. The [finite identities](linear.py) test the exact bound
$$ L\le\operatorname{num}(W)(V\gcd(k,m)\gcd(z,m))^4 . $$
Count starts with unusually small second numerator, including second-step zeros. Do not assume a class change: even exact squares should be sparse here.

For small gcds the test is a short arc for $Vk\sqrt{z/U}$. For any large gcd d, write $k=dj$ or $z=dj$, respectively. The new rotation argument $S^{-1/2}/d$ is $Vj\sqrt{(Adj-U)/U}$ or $(dj+U)\sqrt{j/d}/(aV\sqrt U)$. In the second case $dj\equiv-U\bmod A$. Freeze whichever of d,j is smaller, and vary the other (in the required residue class). These phases have leading degrees 1/2 or 3/2 and scale about $X^{3/2}/d$ apart from small coefficient powers. Derive an elementary fourth derivative bound by twice differencing to a second derivative estimate on intervals of length at least $X^{1/2-O(\epsilon)}$. Aim to cover all large gcd ranges in a single argument with power savings uniform enough to sum over small-height U,V,a. Check the exact complementary variable when d is large and the interval is short.
