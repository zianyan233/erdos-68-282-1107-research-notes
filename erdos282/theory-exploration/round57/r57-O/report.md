SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R57-O | Packing simultaneous payments using the actual prime multiples

On a fresh reduced segment of the original odd process, fix a large prime P and a companion interval of length $P^{1/2+\sigma}\le U\le P^{1-\sigma}$ inside $[2P,4P]$, with $0<\sigma<1/4$. Put $L=\log P$, $D=\lfloor L^\rho\rfloor$, $0<\rho<13/24$. There is one list of
$$ O_{\rho,\sigma}(U/(D L)) $$
exceptional primes in the interval. If P and **k distinct nonexceptional companions** persist on the same climb from below $P^2/2$ to at least $2P^2$, the number of distinct levels in $[P^2/2,2P^2]$ crossed upwards by rises above three is
$$ \boxed{\quad \gg_{\rho,\sigma}\min(kD,D^2).\quad}                       \tag{1} $$
In particular for $k\le D$ the one-companion costs add up to a constant factor. This is a statement about simultaneous persistence, not a lower bound for how many primes a survivor carries. One rise can cross many levels, so (1) prices excess, not the number of rises.

## 1. Many paid gaps with bounded gcd

Apply [R56](../../round56/r56-O/report.md) with $T=2,S=1$ and a single mesh cell, say $[1,5/4]$ in scaled height. Outside its exception list there are at least $\xi D$ paid hits for a fixed $\xi>0$ on every such segment. For each Q let $v$ be its R56 lift. A hit gives
$$ D\le d\le2D,\quad |3j-dv/P|<2,\quad X=Q(3jP-dv)+d\equiv0\bmod P.$$
Its paid interval is $[X-3(4D+3),X+3]$. Distinct X give disjoint intervals even **across** companions. For fixed Q, X determines d and j since $0<d<Q$.

We show that at least $\xi D/2$ paid hits can be kept with $\gcd(j,d)\le K$ for an absolute constant K depending on $\xi$, at no extra order of loss. Consider the lattice
$$ \Lambda=\{(d/D,3j-dv/P):d,j\in\mathbb Z\},\quad\det\Lambda=3/D.$$
Write $\lambda$ for the Euclidean length of a shortest nonzero vector u. Require $\lambda>C/D$ for a sufficiently large fixed C. Failure gives $1\le |d|\le C$ and $\|dv/P\|\le C/D$, since a vector with $d=0$ has length at least three. These arcs cost $O_C(U/(DL))$ by R56 §3.

All hits lie in the disk of radius 3. On the line of u there are at most $6/\lambda$ nonzero vectors there. For each integer $h>K$, a hit off that line with both indices divisible by h gives a lattice point off the line of u in the disk of radius $R=3/h$. Scalar determinants with u are multiples of $3/D$, so there are at most $2R\lambda D/3$ **nonzero** determinant values, each on a single parallel line. On each line there are at most $1+2R/\lambda$ points by separation, and if the disk contains any nonzero vector then $R\ge\lambda$. Thus there are at most $2R^2 D$ such points. Summing over h and counting the central line only once removes at most $6D/C+18D/K$ hits. Choose C and K sufficiently large. This avoids a logarithmic loss from summing the central line repeatedly. A fixed slope $j/d$ now appears at most K times.

## 2. Two shared centers force a common slope

Take $Q'=Q+\Delta>Q$ in the interval. Write two shared centers as
$$ X_i=k_i Q+d_i=l_i Q'+e_i,\qquad c_i=k_i-l_i,\quad i=1,2.$$
Then $k_i\Delta=c_i Q'+d_i-e_i$ and $|c_i|\le2U$, since $k_i\le P$. As P divides both centers,
$$ c_iQQ'+d_iQ'-e_iQ\equiv0\bmod P,\qquad
 (c_1d_2-c_2d_1)Q'\equiv e_1d_2-e_2d_1\bmod P .$$
If the right side A is nonzero as an integer, $1\le |A|\le4D^2$, and for the lift $v'$ of $Q'$,
$$ \|A v'/P\|\le 8UD/P . $$
Remove all primes in these arcs, independently of Q. Their union has length $O(UD^3/P)$ in normalized inverse coordinates and at most $O(D^4)$ components. R56 §3 bounds their prime count by
$$ O_\sigma\left(\frac U L \frac{UD^3}P+D^4 P^{1/2+\sigma/4}\log^2 P\right)=o(U/(DL)). $$
Here both restrictions on U matter.

Hence A vanishes. The other determinant has absolute value at most $8UD<P$ for large P and also vanishes. Dividing the identity for $k_i\Delta$ by $d_i$ shows that $k_1/d_1=k_2/d_2$. Since $k_i=3j_i P-d_i v$, the two slopes coincide for Q. With the pruning of §1, **each pair of companions shares at most K retained centers**.

## 3. Union bound from below

Write $m_X$ for the number of retained companion sets containing X. Then $\sum m_X\gg kD$, $\sum m_X^2\ll kD+Kk^2$ by the pair bound. Cauchy gives $\gg k^2D^2/(kD+k^2)$ distinct centers for $k>0$. Take one charged level in each of their disjoint intervals. This proves (1). The proof does not sum over different companion intervals: the same X might be charged again. Nor does it guarantee companions outside the exceptional list.
