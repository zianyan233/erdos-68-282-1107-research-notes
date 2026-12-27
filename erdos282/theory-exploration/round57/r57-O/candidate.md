SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R57-O | Packing payments at fixed P

Use S=T=1 in [R56](../../round56/r56-O/report.md) only as a model; for actual companions take $2P<Q<4P$ (T=2). Restrict Q to one interval of length $P^{1/2+\sigma}\le U\le P^{1-\sigma}$ for fixed $0<\sigma<1/4$. Distinct protected centers X are multiples of P and their protection intervals are disjoint. Suppose two primes $Q'=Q+\Delta>Q$ share two centers $X_i=k_iQ+d_i=l_iQ'+e_i$ and write $c_i=k_i-l_i=O(U)$. Then
$$ k_i\Delta=c_i Q'+d_i-e_i,\qquad c_iQQ'+d_iQ'-e_iQ\equiv0\bmod P.$$
Thus $(c_1d_2-c_2d_1)Q'\equiv e_1d_2-e_2d_1\bmod P$. A nonzero right side would give an inverse arc of denominator at most $4D^2$ and width in the norm $O(UD/P)$, negligible by R56 §3. When zero, both determinants vanish over the integers, so $k_i/d_i$ is constant and the two hits have the same slope for Q. A fixed slope repeated more than K times forces $\gcd(j,d)>K/2$ on every such hit. For all but $O(U/(K\log P))$ prime companions, at most a small fraction of hits have gcd this large: sum inverse-arc lengths $O(1/D)$ over the $O(D^2/K)$ pairs $(j,d)$ with gcd large. When K is a small power of D this should give $\gg\min(kD,D^2/K)$ distinct payments for k nonexceptional companions by Cauchy. Check the repeated-slope implication when K counts multiples on [D,2D], constants and whether a linear gain can extend to larger sets.
