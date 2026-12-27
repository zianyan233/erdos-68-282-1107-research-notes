SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R40-X | The exceptional set cannot simply be deleted

There exist arbitrarily long **actual** square greedy finite words whose cumulative nonterminal cancellation is exactly one.

Choose distinct primes $z_1,\ldots,z_j$ equal to 1 modulo 4, with $z_1\ge5$ and $z_{i+1}>2z_i^2$. Such primes exist arbitrarily far out: a prime divisor of $(2m!)^2+1$ exceeds m and has an element of order four. Each has a square root of minus one modulo its square: pair inverse residues to get $(p-1)!\equiv-1\bmod p$, split the product at the midpoint, and lift a root a by solving $2a t\equiv-(a^2+1)/p\bmod p$ for the correction pt.

Write $W=\prod z_i$. Choose a positive integer h by CRT such that
$$ h^2(W/z_i)^2\equiv -1\bmod z_i^2\qquad\text{for every i}. $$
Take h sufficiently large within the resulting progression that $N=hW>2z_j^2$. For
$$ S=\sum_i z_i^{-2}+N^{-2},\qquad
 h^2W^2 S=1+h^2\sum_i(W/z_i)^2, $$
the last integer is divisible by $W^2$ and coprime to h. Thus the reduced denominator is exactly $q=h^2$ and $qW^2/N^2=1$. The tail after each z is below $2/(2z^2)^2<\Delta_z$, by geometric comparison, so these are exactly the greedy decisions. The start is positive and below $1/2<\pi^2/6-1$ (the lower bound follows already by summing through 7). This is not an all-height counterexample; q was chosen **after** the prefix and can be very large.

[Checks](split.py) include $9/196=1/5^2+1/13^2+1/910^2$.
