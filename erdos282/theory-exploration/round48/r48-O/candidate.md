SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R48-O | An actual sparse-prime alignment defeating short cross-band pairs

The [scan](escape.py) found 1917 missing pairs out of 69895 tested at X=10007 in the lower half-window with gaps through 100. This is a statement about the oriented-demand method, not about an orbit.

Take p a large prime, $X=p$, and *all* primes $s\in[Y,2Y]$ equal to 1 modulo $3p$. The R27 Siegel–Walfisz input permits $Y=\exp(p^{1/B})$ for any fixed B, with $k\asymp Y/(p\log Y)$. The rotation numerator $z=s-1+u ps$ with $u\in\{1,2\}$ chosen to be 1 modulo 3 after multiplying by ps solves $z=0\bmod p$, $z=-1\bmod s$, $z=1\bmod3$. For $d\equiv2\bmod3$ with $8\le d\le p/10$, $dz\bmod3ps$ is either $ps+d(s-1)$ or $2ps+d(s-1)$. The reflected start is $3ps-d-(dz\bmod3ps)$. Both exceed $pY/2$. Thus there is no such demand in the first half-window, even allowing both orientations. One may take B large enough that the single-small-prime argument of R42 is not available. No assertion of an actual low-cost climb follows.

Next question: can one treat these aligned large primes as a set furnishing *other* pairs, or derive a crossing bound from progression restrictions not involving an oriented pair? Determine the size of a maximal exceptional large band as a function of p and allowed gap, and whether the same alignment survives several small primes with prescribed density.
