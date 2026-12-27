SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# A dense obstruction to the weakened two-point argument

This is an **abstract countermodel**, not an odd greedy orbit and not a prime construction. It concerns the following relaxation of [R45](../../round45/r45-O/report.md):

* k colors, no repeated color at distance at most $2X$;
* at each positive gap $d\le D$ at most three occurrences per ordered color pair;
* for $d\equiv2\bmod3$, $8\le d\le D$, one can designate a demand per unordered pair with endpoints in lanes 2 and 1 modulo 3 and the same four-level guard.

These rules alone do not imply that $\omega(k^2)$ disjoint demands can be packed. They do not even force demands in the upper half of the available height range.

Take arbitrarily large primes $k\equiv5\bmod12$. Indeed a square plus one with the base even, prime to 3, and divisible by any previously listed such primes has only odd prime factors 1 modulo 4 by the order of the base. Its residue 2 modulo 3 requires a factor 2 modulo 3 outside the list. Write $m=k-1$ and choose a generator g of the multiplicative group modulo k. For existence, the least common multiple of the element orders is itself realized by multiplying commuting elements of the required prime power orders, and must be at least m by the polynomial root bound. Let $X=k\log k$, $D=\lfloor(\log X)^{1/100}\rfloor$, so $D<m/4$ eventually.

For each translation $r\bmod k$ make four blocks. For $a=3mj/4$, $j=0,1,2,3$, keep the indices
$$
 a\le i<a+3m/4+D,\qquad i\not\equiv0\bmod3
$$
and give i color $r+g^i\bmod k$. Embed each block by a translation preserving residues modulo three. Place them more than $2X$ apart, above X, in the lower part $[X, X^2/2]$ for sufficiently large k, since $O(kX)=o(X^2)$. A block has length less than m, so no repeated color.

For an ordered pair of different colors at gap d the difference determines $g^i(g^d-1)$, hence i modulo m. Then r is determined as well. In $[0,3m)$ there are three copies of that index modulo m, in distinct lanes since $3\nmid m$. At most two survive. The four padding strips project to disjoint intervals modulo m since their length D is less than $m/4$ and their origins are spaced by $m/4$ on the circle. Thus at most one additional copy survives. When $d\equiv2\bmod3$ the unique unpadded start in lane 2 has its endpoint in lane 1 in the same extended block. This supplies every required ordered pair; retain one per unordered pair. All the starts together number $O(k^2)$ and meet all retained intervals.

The actual primes in [the window theorem](report.md) give many locations in every window, so this countermodel cannot satisfy their additional arithmetic. We have **not** produced a counterexample to stronger packing for true prime multiples.

[Small test](model.py) · [full placements](../r46-redteam/placement.py)
