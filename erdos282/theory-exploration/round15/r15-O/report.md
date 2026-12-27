SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R15-O — generator primes, and a finite interpolation obstruction

**Scope.** This concerns the specific eight-head word $O=(8,11,16,13,16,11,8,13)$ of Odd Greedy. See [R14-O, corrected](../../round14/r14-closeout/revised_O.md) §§2–3 for the two types of *reconstructed* integer tails. Neither existence nor exclusion of an ordinary infinite tail is proved. Other words, high heads and unbounded heads remain open.

## 1. What changes

Let $a_i=O_{i\bmod8}$, $F_i(x)=x(x+a_{i+1})/a_i$, $b_{i+1}=F_i(b_i)$, $i=8k+4$ when taking samples, $X_k=b_i$. Use a positive integer tail with legal 2 and 11 projections. U denotes continuation with 13-units forever (ordinary); P denotes eventual 13-capture (not ordinary). For a fixed admissible finite exclusion set $W$ as in R14-O §3.2 for periods $1,2,3$, use its products $A_{i,s}$ of exterior prime powers from reflected points of exact lap period $s$. Put
$$
 \chi(x)=(x^{12}-1)/13\pmod {13},\qquad
 T_k=(\chi(A_{i,1}),\chi(A_{i,2}),\chi(A_{i,3})).
$$
Here $x$ is a 13-unit, evaluated modulo 169 before division. The map is additive on products.

**Paper result with exhaustive finite certificate.** P is equivalent to eventual periodicity of $T$. On U, infinitely many distinct exterior primes $p$ have $p^{12}\ne1\pmod {169}$ with multiplicity prime to 13. Such primes give **generators**, not just nonzero elements, for the order-169 additive group of R14's projected labels modulo 2197. The price for the lower precision is allowing any of three exact entry periods, not just one. This is not a stronger statement for period one alone.

**Complementary negative result.** Any finite vector of desired *marked partial sums* in that order-169 group, for any finite selection of these slots, can be realized simultaneously on arbitrarily long finite ordinary prefixes, avoiding an arbitrary fixed finite set of primes. Even insisting that the selected powers all have exponent one is possible. Unmarked cofactors cannot be omitted. Thus the bare supply of private primes in these classes is not an obstruction; the issue is the complete factorization at a single fixed seed.

## 2. Comparison at three lags

For $s=1,2,3$ define
$$
 C_{k,s}=11(X_k+X_{k+s}+11)/(X_k+11)^2 .
$$
The lap map $P_i$ satisfies $P_i(-x-11)=P_i(x)$ at phase four. Consequently $C_{k,s}=11 Q_{i,s}(-X_k-11)$, where $Q_{i,s}(x)=(P_i^s(x)-x)/x^2$. Its factors outside $W$ are exactly the products for $d\mid s$ by R14-O (9)–(10). We need constants *independent of k*. At 2 the order is $-8$ and at 11 it is 1 by the same residues as for $s=1$. At any fixed other excluded prime except 13, the sequence is eventually cyclic modulo that prime. If $X_k$ or $X_k+11$ vanishes, future values of $X$ vanish modulo the prime and $C$ is eventually a unit. Otherwise a zero numerator on the cycle means $P_i^s(x)=-x-11$, so $x$ and its reflection are both on that cycle with the same successor. Hence $x=-11/2$ on a cycle of period dividing $s$. On this disk the $s$-lap iterate strictly contracts by the first secant. Along the corresponding subsequence the numerator approaches a nonzero limit: a zero limit would make $-11/2$ periodic over the rationals, impossible by real nonreturn.

**Important phase correction.** A critical cycle here might have period 2 or 3, not 1. The preceding argument gives stabilized orders separately on residue classes of $k\bmod 6$, not necessarily a single constant. At the other cycle positions the numerator is a unit. Thus for all sufficiently late $k$,
$$
 \chi(13^{-v_{13}(C_{k,s})} C_{k,s})
   =e_{s,k\bmod6}+\sum_{d\mid s}\chi(A_{i,d}) .                 \tag{1}
$$
The offsets need not agree between seeds. On P the left side is eventually zero because $X$ is eventually zero modulo 169 by R14-O (3). The three sums are invertible by subtraction. Thus on P the vector is eventually periodic with period dividing six. On U a periodic vector would give a periodic left side by taking a multiple of six.

## 3. Why a periodic left side is impossible on U

Encode a phase-four address by bits for successive four-row blocks, alternating $(6,9)$ and $(4,11)$ modulo 13. Equality for $q$ symbols is equivalent to agreement modulo $13^q$ by the simple-disk argument of [R14's decoder](../../round14/r14-closeout/decoder.md). In particular a tail of periodic addresses would force repeated integers $X_k$, impossible by strict growth.

Take seven symbols for precision and three lags. A vertex is an 11-bit word; each 13-bit word gives an edge dropping the first two bits. The seven-symbol windows at offsets 0,2,4,6 encode $x,y_1,y_2,y_3$ modulo $13^7$. In each coordinate compute $11(x+y_s+11)$, strip its power of 13, divide by $(x+11)^2$ and apply $\chi$. If the order is at least six, leave the coordinate **unconstrained**, even if it is an arbitrarily deep flip. This is a necessary test on each actual edge, not a sufficiency assertion.

Keep pairs of edges whose three partial labels agree wherever both are known. Simultaneously prune edges with no predecessor or no successor. [Direct certificate](verify.py), independently recomputed in [the audit](../r15-redteam/audit_o.py):

|round|0|1|2|3|4|5|6 (stable)|
|---|---:|---:|---:|---:|---:|---:|---:|
|paired edges|670956|61120|20636|12396|9416|8496|8226|

All 8192 diagonal edges survive. **No surviving edge connects a diagonal vertex to an off-diagonal vertex in either direction.** The 26 ordered off-diagonal vertices form a symmetric, triangle-free relation on the words. The 34 off-diagonal edges do not disappear; claiming unique decoding would be incorrect.

For any three segments of $r\ge13$ identical triple labels on the left of (1), all three pair paths survive six prunings on their central $r-12$ edges. At the first central vertex the three states cannot all differ by triangle-freeness. A pair that agrees there stays equal throughout the central segment by no crossing. Hence **some two** addresses agree for $11+2(r-12)=2r-13$ symbols from offset six. Applied to three infinite segments with starts $k,k+d,k+2d$ in an eventually periodic output, this yields two identical address tails (or take a fixed pair on an unbounded subsequence). This contradicts growth. In particular an indefinitely periodic full vector is impossible. The projected character of a prime power is its multiplicity times the prime character, and distinct slots use disjoint primes by first entry and period. This proves the generator assertion.

## 4. Interpolation away from the active prime

Use $\lambda(x)=z-13z^2/2\bmod169$, $z=(x^{12}-1)/13\bmod169$. Multiplication sends $z,w$ to $z+w+13zw$, so $\lambda$ is additive and reduces to $\chi$ modulo 13. Fix one slot $(i,s)$ with $s\in\{1,2,3\}$ and regard $X_k$ as a polynomial in the seed $b_0$. Take
$$
 G_{i,1}=C_{k,1},\quad G_{i,s}=C_{k,s}/C_{k,1}\quad(s=2,3).
$$
These are rational polynomials, by factorization, with exterior prime powers precisely those for the specified exact period. They are squarefree: the nonzero periodic points are nonreal and simple by R14-O §3.2 (the modulus of the complex derivative strictly dominates the ratio of imaginary magnitudes at each step). A critical point of a prefix composition maps to a real value, so pulling the reflected roots back through the prefix adds no multiplicity. Enlarge a finite forbidden set to include $W$, coefficient and leading exceptions and primes of the nonzero cleared discriminant for this fixed slot.

**Infinite supply.** At 13 choose two finite unit addresses, identical through the start symbol of $X_{k+s}$, all phase-four symbols 6 and all intervening phase-zero symbols 4. Vary only the next symbol, 4 versus 11. Both are realizable from phase zero by simple lifting. Then $X_k$ is fixed modulo 169 and $X_{k+s}$ changes by exactly one digit of order one. The numerator is a unit ($6+6+11=23$). Thus $\chi(C_{k,s})$ changes, since the twelfth power has unit derivative. For $s>1$, $C_{k,1}$ is a unit and fixed modulo 169. In every case $\chi(G_{i,s})$ changes.

At all forbidden primes other than 13, keep the orders of $G$ identical for the two seeds by pinning both to sufficiently many digits of the same positive integer with nonzero evaluation. This can be done along with any sufficiently long legal pair guards at 2 and 11, by choosing the reference integer in those guards. CRT gives positive integers as large as required. Both values are positive 13-units. If all outside prime powers were trivial under $\chi$, the two characters would agree, a contradiction. This works after arbitrary finite deletions, proving infinitely many generator primes with simple seed roots for this slot.

**Simultaneous prescription.** For each selected slot choose such a fresh prime and a positive exponent $f\le169$ giving the desired $f\lambda(p)$ (169 for zero). A simple root lifts uniquely at each level by the linear Taylor term, so choose one of the other next digits to make the order exactly $f$. Alternatively, infinitely many generators share a single $\lambda$ by pigeonholing; select at most 169 distinct such primes with exponent one to give the desired sum. Use CRT over all marks, any prescribed finite unit address, and any compatible 2 and 11 guards, extending the guards and the address far enough to cover all tests. Positive large seeds give the genuine greedy rows: integer unit divisions give odd labels, $0<a_{j+1}<2a_j$ gives the ceiling, and unit fees give no cancellation. Each marked prime has first entry at the prescribed successor with the prescribed least period. Nothing forces the other factors to be trivial. This method changes the seed with the specification and supplies no infinite ordinary orbit.

[Finite replay](mark.py) uses four exact orders in a single 32-row legal prefix; small witness primes are tested directly for entry and order, not certified outside every possible choice of $W$. The general argument does not depend on this example.
