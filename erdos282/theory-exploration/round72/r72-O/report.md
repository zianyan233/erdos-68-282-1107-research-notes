SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R72-O | A near-horizontal entry into a composite run

Use [R71-O](../../round71/r71-O/report.md) with the **eventual exact cap** $g_i^{3/2}\le(9/2)a_i$, not a limsup. As there assume unbounded survival and rises at most three. Consider any sufficiently late prime choice followed by a composite one. Write the four consecutive reduced numerators as $A,B,C,D_0$, choices $P,vQ,uR$ with the dominant primes of R69, and cancellations $1,g,G$. Write b for the first denominator.

Then $v B\le 3 A$, so always $B<A$. If $B=A-1$, the common restrictions are
$$
 v=3,\quad g=1,\quad 3\nmid b,\quad C\equiv2\pmod3,\quad P\equiv1\pmod3.
$$
Moreover **only two branches remain**:

1. $A=C$, $P\equiv-3\bmod A$, $Q\equiv1\bmod3$, $G D_0=A+9$, and $u=p$, $G\in\{p,p^2\}$ for some $p\in\{7,11,13,17,19,23\}$ dividing b.
2. $C=A+2$, $3\mid A$, $B=2b_*$ with every prime of $b_*$ equal to 1 modulo 3. For some $f=\pm1$,
$$
 P\equiv-9f\pmod C,\qquad Q\equiv f\pmod3,\qquad
 G D_0\equiv 243(6f+1)^2\pmod C .
$$
In particular the unit-drop possibility $A\to A-1$ with an **already present** 3 paying for the first composite is eliminated. The restrictions do not eliminate a large drop.

## 1. Keeping the smaller error

In R71 (1) one may replace $C/P$ by $O(\log H/H)$, $H=P^3$. In its third case the additive $O(P/H)$ is absorbed by the **fixed gap** between $2/27$ and $1/5$ since $h/a_t>1$. The other two cases already have this sharper relative error. On iterating from any k, the errors sum to $O(\log P/P^3)$ by growth of the primes. Thus the uniform floor at the end of that report improves to
$$
 h(P,Q)/P^3\ge1/3-O(\log P/P^3). \tag{1}
$$
Since $Q/P^2<A/(v B)$, we get $vB\le3A$ by integrality: a strict violation would give a gap at least $1/(3(3A+1))$, much larger than the error by $A=O(i+1)$ and $\log P=\Theta(2^i)$. Opposite parity excludes $B=A$. For $B=A-1$ we have $v=3$ except possibly at small A. In fact $A=3$ could allow only $v\le4$, and $A=2$ is impossible. The argument below does not presume A tends to infinity.

## 2. Decoding the almost maximal orientation

Set $B=A-1$. As in [R36 §1](../../round36/r36-O/report.md) take $Y=Qj\in[0,3PQ)$ with $Y\equiv-1\bmod P,\ Y\equiv1\bmod3$. Put $\delta=1$ if $Y<3PQ-1-Y$, and 2 otherwise, $e=j-\delta P$. Then $|e|Q\le PQ-h+1$. By (1), $Q/P^2<A/(3B)$ and $Q\gg P^2$,
$$ \frac{|e|}{P}\le \frac1A+O(\log P/P^3). $$
Since $3B Q=bP+gC$, the number $f=(egC+3B)/P$ is integral. It is nonzero: otherwise $gC\mid 3B$ and $(gC,B)=1$, so $gC=3$ as $C\ge2$. This gives $e=-B$, a case requiring attention. In that case $g=1,C=3$ and $3\mid d_{i+1}$, so the denominator at C is divisible by 3, impossible. Here $(gC,B)=1$ is the fresh law at the second step.

If $g>1$ then $3\mid g$ because all primes in g divide $3Q$ and $g<B<Q$. Thus $3\mid f$ but
$$ |f|\le gC/A+o(1)\le (2B-1)/A+o(1)<3,$$
impossible. Hence $g=1$, $3\nmid b$ and $3\nmid C$. Now $C\le B+3=A+2$ so $|f|=1$ since $A\ge3$. Moreover $C\ge A$ because $1/A$ dominates the error $O((A+1)/P)$. The only options are $A,A+2$.

If $f=1$ then $e>0$; if $f=-1$ then $e<0$. The sign combinations $(\delta,f)=(1,1),(2,-1)$ force
$$ 1-h/(PQ)\ge 2|e|/P-O(1/(PQ)) $$
by the reflected formula: the smaller orientation is above $PQ$. This would require $2/(A+2)\le1/A+O((A+1)/P)$, impossible even at $A=3$. Thus $(\delta,f)=(2,1)$ or $(1,-1)$. Modulo 3 the relation $j\equiv P(\delta+f/C)$ and $Qj\equiv1$ then force $C\equiv2$. In either branch $P\equiv1\bmod3$: for $C=A$ use $b=AP-B\not\equiv0$ and for $C=A+2$ use $A\equiv0$ and $bP+C\equiv0$. Thus $Q\equiv f\bmod3$.

## 3. The next cancellation

We have $P\equiv3f B\bmod C$. From $3BQ=bP+C$ and $b=AP-B$,
$$ G D_0\equiv -bP\cdot3Q\equiv-9 B^3(3f A-1)^2\pmod C .$$
For $C=A+2$ this gives the second branch. Indeed $P^2\equiv-3\bmod B$ by the second step and $A=B+1$. Each odd prime of B is different from 3 and has a nontrivial cube root of 1 by the discriminant of $X^2+X+1$. Thus it equals 1 modulo 3. Since $B\equiv2\bmod3$, its 2-order must be odd; and $8\nmid B$ since $-3$ is not a square modulo 8. This leaves exactly one factor 2. The congruence does **not** force B itself to be 1 modulo 3.

For $C=A$, $f=-1$ is impossible since then $|e|/P=1/A+3B/(AP)$ violates the sharpened error. Here $A\equiv2\bmod3$ and $P^2\equiv-1\bmod B$. The cases $A=5,8$ fail: at 5 we would have $4\mid P^2+1$, and at 8 use reduction modulo 7. Thus $A\ge11$. Now $G D_0\equiv9\bmod A$ and $0<G D_0<2A$, leaving 9 or $A+9$. The denominator at C has 3-order exactly one. In the first case $G=9$ by the fresh gcd law $G=(G D_0,b_{i+2}^2)$, forcing $D_0=1$, impossible on an infinite fresh survivor. In the second case $3\nmid G$ and $G>1$ by the rise cap. Apply (1) to the next pair of dominant primes, using the recurrence $R/Q^2<9B/(C u)$ since $g=1$. It follows that $u\le 27B/C<27$ by the same integer gap argument. Every prime dividing G divides u and the denominator at C, so divides b since P,Q are huge. Such a prime cannot be 5 because $G D_0=A+9$ would imply $5\mid B$ while $B$ is coprime to $bP$. Thus it is at least 7. The odd multiples below 27 include 21; it must be excluded separately.

In fact $3\nmid u$ since 3 is present at C but $3\nmid G$. Hence $u$ is the single prime p stated above, and $G\mid p^2$ by the choice valuation law (a shared order of one on the choice side permits cancellation order at most two). This proves the list.

**Limit.** Neither of the two surviving configurations is asserted to occur. The argument uses an upper bound valid eventually at the precise endpoint, not just a limiting upper bound.
