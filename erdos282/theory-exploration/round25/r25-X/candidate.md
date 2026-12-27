SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R25-X | Isolated exact halvings on the actual subpower branch

Study an infinite trajectory with $a_i=n_i^{o(1)}$; no bound on historical lcm. [R24](../../round24/r24-X/report.md) excludes DD eventually. For D, non-D, D use $h,n$ immediately after the first D, $H,m$ immediately after the non-D. Then $h$ is integral, $n\gg h^3$, $m\asymp n^2/h$. The unit gap $h=1$ gives a burst by R20. Otherwise $q=\operatorname{den}(n^2/h)$ and $v=2q(m-Y)$ are subpower since $a'=q^2$. The next D forces $H$ even integral and
$$ 4q^2 H^2=4qvm+(hq-v)(hq+v),\qquad H=m^{1/2+o(1)}.$$
Put $t=\operatorname{den}(m/H)$; $H/t\mid (hq-v)(hq+v)$. By [R23 §5](../../round23/r23-X/report.md) one D starting at this $H$ gives $t^4\mid 2H\sqrt{a_{i+3}}$ with $i$ at $n$ (check indices). Hence $H^{3/4-o(1)}\le H/t\le h^{2+o(1)}$, so $h^{5/2-o(1)}\le H\le h^{8/3+o(1)}$. In particular $t\ge h^{1/2-o(1)}$, and a cube of size at least $h^{3/2-o(1)}$ must divide the product up to a subpower factor. The two factors differ by only $2v$. Test the exact divisibility budget including small primes, and use the preceding and succeeding square identities to try to forbid this near-cube pattern or force a power cost. The implications are not the existence of such a chain.
