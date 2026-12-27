SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R60-X | Eliminate the assumed terminal length

For an ordinary pair $5\le n<m$ from an arbitrary reduced input $S=a/q$ define the **scaled remainder** $Z=(nm)^2(S-1/n^2-1/m^2)\ge0$ and $w=q/\gcd(q,nm)$. The triple identities through the small parameters should use only $z^2=Z$, not that the subsequent choice terminates. In particular if $w=1$ then $A=nmS$ is an integer and
$$
 F=(n^2+Z)/m=An-m,\quad J=n(S(n^2+Z)-1)=AF-n,\quad G=AJ-F .
$$
These are positive integers; $Z=FG-J^2$, $n=(F^2+FG-J^2)/J$, $m=(n^2+Z)/F$. Check the algebra and prove that all sufficiently large pairs come from $J,G\le 2$. The post-pair state is a linear polynomial divided by the square of a quintic in F. Seek a theorem on its actual later greedy iterates, not just a parametrization. More generally find effective bounds and a count in terms of q and w when $w>1$.
