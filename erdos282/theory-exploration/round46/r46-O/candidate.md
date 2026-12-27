SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R46-O | active model test

[First computation](model.py) gives a possible obstruction to using only R45's two-point bounds. This is **not** a set of actual prime multiples. Try to prove it as a negative result for the weakened packing assumptions and then identify the exact extra prime structure needed.

For primes $k=5\bmod12$ let $m=k-1$, take a primitive root g, $D<m/4$. For each translation r modulo k make four disjoint blocks with indices $[a,a+3m/4+D)$ at $a=3mj/4$, $0\le j<4$. Assign sites $i\not\equiv0\bmod3$ the color $r+g^i\bmod k$. Place blocks with their residue alignment, separated by more than $2X$ at $X\asymp k\log k$ within $[X,2X^2]$ (choose the constant so k fits the R44 threshold). No repeated color in a block. For a fixed short gap d the color difference is $g^i(g^d-1)$, which fixes i modulo m. In the unpadded length $3m$ at most two of the three copies of i survive mod 3 and at most one extra copy comes from padding. When $d=2\bmod3$ all ordered pairs occur on the oriented lane in the unpadded starts, so retain one per unordered pair. Yet all these intervals can be stabbed in $O(k^2)$ sites. Verify the generalized count, range of gaps, and elementarity of having infinitely many k (consider $1+x^2$ for even x prime to 3). This can rule out an argument from pair counts alone, not the desired stronger theorem on actual primes.

Possible positive step: for genuine prime labels p,s and two starts at gaps d,e with the same color orientation, $e y_d-d y_e$ is a multiple of $3ps$ when both gaps are 2 modulo 3. Test how this rigid simultaneous identity fails in the blocks, and whether it forces dispersion across many gap sizes or heights.
