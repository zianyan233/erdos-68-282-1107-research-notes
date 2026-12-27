SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

**Draft only; superseded by the report and red-team corrections.**

# Round 54 | Count high normalized growth directly

On ordinary starts $q\in[Q,2Q)$ with a later root $t\ge2$, take $Z=n_t^{1/2^{t-1}}\ge Q/L$. Then by [R51](../../round51/r51-X/report.md) the first three raw numerators obey $a^4u^2\delta\ll L^8$. For fixed dyadic boxes A,U,D the trivial choice of $a,n_0,u$ gives $O(\sqrt{QA}\ U)$ starts. The other count uses
$$ (2a n_0^2-u)^2-4au n_1^2=u^2-4a\delta. $$
Outside the zero norm, after extracting the square factor of au, primitive solutions for a fixed norm in a real quadratic ring are grouped by a square root modulo that norm and grow geometrically within each group. Prove an elementary uniform $O_\epsilon(Q^\epsilon)$ per $(a,u,\delta)$ including square au. Interpolating the two bounds suggests a total $O_\epsilon(Q^{1/4+\epsilon} L^4)$, so a **simultaneous bound for every rational start for almost all denominators** at exponent $13/16+\epsilon$ without any square relation. Handle D degeneracy separately: for arbitrary t, an initial D run can still be in progress. For terminal words (or even arbitrary words) count $a=1,u=h^2$ and use $h^2\le 2n_0$ and the budget. Seek further savings via the distribution in n or u near the balancing box. This bounds growth, not ultimate termination.
