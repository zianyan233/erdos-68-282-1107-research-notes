SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R26-X | Can the incoming class hypothesis be removed?

Take D,O,D in [R25-X](../../round25/r25-X/report.md) with no preceding rational gap. Keep $h,r,n,m,H,C,t,l,Z$ from that report. Write $r/(2h)=u/s$ reduced. Since $h$ is odd and $r$ even, $s$ is odd and $n/h=(2u^2-s^2)/s^2$ in lowest terms. So $h\mid n^2$ forces $h=J s^4$ with integral $J$.

Now $H=Ct/l$ and $H^2-(h-1)^2/4=J(2u^2-s^2)^2$. Reducing after clearing $16l^2$ gives $J\mid t^2-4l^2$. Put $v=(t^2-4l^2)/J>0$ for large $h$. Since $t^3\mid Z(h^2-1)$, elimination gives
$$ t^2\mid Z(16l^4s^8-v^2). $$
If the right side is nonzero this should force $s^4\gg h/(t\sqrt Z)$ by $t/l\gg\sqrt h$. Equality would give $t^2=4l^2(h+1)$, requiring $t\mid8Z$ by the extra power of $t$ and coprimality. On the subpower branch, $t^3\mid 2CZ$ gives $s^4\gg h^{1/3-o(1)}$ while $s^4\le h$. Check that $Z=h^{o(1)}$ follows by bounding $H$ first. Aim to exclude the large fourth-power branch using both square equations, not merely a density-zero bound on $h$.

Further test: $t^3$ divides a subpower multiple of $(h-1)(h+1)$, while $s^4\mid h$ and $J\mid t^2-4l^2$. This ties together the large powers at three consecutive integers. Use the full square condition, not only these necessary divisibilities.
