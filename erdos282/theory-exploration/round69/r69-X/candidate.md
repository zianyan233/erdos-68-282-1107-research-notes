SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R69-X | Can an adjacent match have an earlier occurrence at overlap saturation?

Extend [R68 §2](../../round68/r68-X/report.md) to arbitrary fixed separation d: the exponents $3^d,2^d$ keep an odd sign. At equal classes $c_i=c_j$ this should give $(t_i,s_j)$ of subpower size even without a change at j. For an adjacent match $c_j=c_{j+1}$ we expect $\log(s_j,s_{j+1})\le X_j/4+o(X_j)$ by taking the norm with a **minus** sign at an exponent pair of nonzero discrepancy. The two s factors live essentially in $M_j$ since $t_j$ has negligible overlap with $s_{j+1}$. Their union would cover $M_j$ up to subpower error. An earlier $t_i$ of that class would have nowhere to go, forbidding any earlier occurrence, not just two earlier ones. Test quantitative constants and discrete allocation for nonadjacent patterns, without assuming an infinite light tail.
