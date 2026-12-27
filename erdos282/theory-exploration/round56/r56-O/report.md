SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R56-O | One exceptional list for every short height window

Continue [R55](../../round55/r55-O/report.md) for the original odd greedy rule. For each sufficiently large prime P put $L=\log P$, $D=\lfloor L^\rho\rfloor$. Fix
$$ 0<\beta<\rho<13/24,\qquad 0<\sigma<1/2,\qquad A>0.$$
Let $T,S\ge1$, $F=TS\le L^\beta$. In **any** interval of length $U\ge P^{1/2+\sigma}$ contained in $[PT,2PT]$, consider primes Q strictly greater than P. Apart from
$$ O(U F/(D L)) \tag{1} $$
of these primes the following holds. On **every** segment of a fresh reduced suffix from below $P^2/2$ to at least $2P^2$ with P and Q persistent, **each** subinterval of $[P^2/2,2P^2]$ of length $P^2/S$ contains $\gg D/F$ distinct integer levels crossed upwards by rises greater than three. All constants can depend on the fixed exponents. The length U is that of the companion search, not of a numerator climb.

More precisely, outside the inverse arcs
$$ \|jv/P\|\le C_A/D\quad\text{for some integer }1\le j\le C_A F,\qquad
 Qv\equiv1\bmod P,\quad Qv\equiv2\bmod3,\quad 0\le v<3P,                  \tag{2} $$
the exception count is $O_A(U L^{-A})$. Here the norm means distance to the nearest integer. At $S=1$, (1) also bounds the number of possible companions in this interval in the unbounded-numerator, subsequent-rise-at-most-three branch with $a_n<P$ and $PQ\mid b_n$, by [R53 §1](../../round53/r53-O/report.md). Over the full band this gives $O(P T^2/L^{1+\rho})$. It does not assert a prime number asymptotic in short intervals or a density on an orbit.

## 1. Simultaneous windows

In units $P^2$, take all complete mesh cells of size $1/(4S)$ starting from $1/2$ up to 2. Each requested window contains an entire cell. For a cell of midpoint y take its central target $[y-1/(16S),y+1/(16S)]$. Split $Q/(PT)$ in $[1,2]$ into pieces of width at most $1/(100S)$ with midpoint c. The test
$$
 d\in[D,2D],\quad d\equiv2\bmod3,\qquad
 3j-dv/P\in I=[(y-1/(32S))/(cT),(y+1/(32S))/(cT)]
$$
puts $H=Q(3jP-dv)$ in the central target in the stated units: varying c changes the scaled product by at most $1/(100S)$. The protection intervals $[H+d-3(4D+3),H+d+3]$ stay inside the cell. They are disjoint for distinct d since the coefficients of Q differ modulo P and $Q\gg D$. At an unpaid interval the exact R55 §1 lane argument applies: the forbidden heights H and $H+d$ have respective residues 2 and 1 modulo 3, and the $4D$ final jumps at first crossing of $H+d$ cannot all be equal. The margins to the segment endpoints are much larger than D. Thus every unpaid interval yields one of the R55 local patterns.

## 2. Multiplicities at shrinking arc length

For a fixed integer B to be chosen below, outside (2) the number of hits lies between $\xi D/F$ and $C D/F$ for absolute positive constants, and each slope $j/d$ occurs at most $\xi D/(4B)$ times. In fact as d steps by three we rotate by $-v/P$ modulo one on an arc of length $|I|/3\in[1/(96F),1/(48F)]$. Take a reduced approximant $a/b$ to $v/P$ with $b\le R=\lfloor D/10\rfloor$ and error at most $1/(bR)$. By (2)'s exclusion $b>C_A F$. In each block of b the translated grid differs from the rotation by at most $1/R$, so its hit count differs from $b|I|/3$ by at most $2+2b/R$. Use whole blocks for the lower bound, and extend the last partial block for the upper. Here $D/F\to\infty$ and $C_A$ can be chosen arbitrarily large. For the slope assertion, multiplicity greater than $\xi D/(4B)$ forces its reduced denominator $r\le 8BF/\xi$ by counting multiples. Then $\|rv/P\|\le 2r/(TD)$, which alone is not enough for (2) if S grows. Instead use **the spread of the arc**: for h occurrences, the first and last d differ by at least $(h-1)r$, and the difference of their arc coordinates is at most $|I|$. Hence
$$ \|rv/P\|\le |I|/(h-1) \le  B/(\xi D) $$
for sufficiently large P. Choose the same sufficiently large constant in both parts of (2).

## 3. Uniform sieve on the shorter search interval

For (2) the allowed inverse coordinates modulo one are covered by $O_A(F^2)$ intervals of total length $O_A(F/D)$ (for each j there are j arcs of width $2C_A/(jD)$ on the circle). For each arc of length t and divisor $l\le P^{\sigma/8}$ the number of multiples of l in the Q interval with that inverse coordinate is
$$ tU/l+O((1+T)\sqrt P\log^2 P). $$
Split the interval of $Q/l$ into at most $O(1+T)$ pieces of length P or less, and apply the square-root completion used in R55 §3 with inverse multiplier $1/l\bmod P$. The Selberg weights of [R46 §1](../../round46/r46-O/report.md) at level $P^{\sigma/16}$ then give the upper bound $O_\sigma(tU/L+(1+T)P^{1/2+\sigma/4}\log^2 P)$ for primes on this arc. Sum to obtain (1), since the power margin absorbs all polylogarithms.

Off these arcs, fix the Q piece, mesh cell and the inverse-coordinate cell cut out by the $O(D^2)$ arc endpoints for the tests of §1. Ignore cells not meeting the nonresonant set. All available d,j pairs are fixed in each such cell. If half the hits are unpaid there are $\gg_B(D/F)^B$ ordered B-tuples of unpaid hits with distinct slopes, out of $O_B((D/F)^B)$ possible ones. Apply [R55 §§1,3](../../round55/r55-O/report.md) to each tuple: at each large sieve prime the equations in $Q,Qv$ for two different slopes have nonzero determinant, while centers of the same slope within a pattern are distinct. A center H itself is impossible by persistence of Q. The row costs $(a,w)$ there give a fixed saving $\gamma=\min((1-\tau)w-\rho a)>0$ for sufficiently small fixed $\tau>0$.

For clarity the only scale changes in the Bonferroni estimate are these. With $K$ the next even integer above $10^5 B\log L$, take primes in $(\exp(L^\tau),P^{\sigma/(10K)}]$. Their upper endpoint still has double logarithm $\log L-o(\log L)$. For a product $r\le P^{\sigma/10}$ of at most K such primes the R55 rectangle estimate for a prescribed residue pair has error $O((1+T)\sqrt P\log^2 P)$ by the same splitting. Summing over r and at most $C_B^K r$ residue pairs per r costs $P^{1/2+\sigma/5+o(1)}$, even after all pattern, cell and tuple choices. With piece length $U'$ and integer inverse cell size V the main upper bound after dividing by tuple multiplicity is
$$ O_B((U'+1)V P^{-1} L^{-B\gamma+o(1)}). $$
Use disjoint endpoint conventions so $\sum V\le3P$ per piece and mesh cell, and $\sum(U'+1)=O(U)$ over pieces. The union over height cells costs $O(S)$; choose $B\gamma>A+3$. This proves the off-arc bound and therefore the simultaneous assertion. No independence between windows or between the primes selected by an actual trajectory is required.
