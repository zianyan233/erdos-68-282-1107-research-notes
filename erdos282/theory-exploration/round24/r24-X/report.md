SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R24-X | Two exact halvings and a local obstruction at seven

Take the ordinary strict suffix of a hypothetical infinite square-greedy rational trajectory. Use the notation of [R20-X](../../round20/r20-X/report.md): $R=a/b$ reduced, $x=1/\sqrt R$, $n=\lceil x\rceil$, $h=\sqrt{n^2-x^2}>0$, $w=(n+x)/h$, and primes for shifts. Then $x'=nx/h$, $m=n'$, $Y=n^2/h-h/2$, and $Y-x'=h/(2w^2)$, with $w>h$ by $x>n-1$. Call the edge D if $h$ is rational and $m=Y$. The monic equation $h^2+2mh-2n^2=0$ gives an even integer $h$; $h'=h/2$.

## 1. A power cost without any square-class or numerator hypothesis

If DD occurs arbitrarily late then
$$
 \limsup_i\frac{\log a_i}{\log n_i}\ge \frac{2}{91}.
$$
Unlike [R23-X](../../round23/r23-X/report.md), this tests the actual reduced numerator even when the class varies after the run. It shortens the sufficient run of [R20-X §4](../../round20/r20-X/report.md) from five to two, at a weaker exponent. No claim that the burst occurs within DD.

Extend through all consecutive D edges. The run must end by halving positive integers. At its first failure write $h,n$ for the current gap and root, so $h$ is integral. At the last two D sources we have gaps $4h,2h$, roots $r,s$. Strictness and D give
$$
 r>8h^2,\qquad s=r^2/(4h)-2h>14h^3,\qquad n=s^2/(2h)-h>97h^5.
$$
Thus $m\asymp n^2/h\gg h^9$.

For $h\ge2$, $0<Y-x'<1/(2h)$ and $Y$ is not integral by failure. Its denominator divides $2h$, so $m=\lceil Y\rceil$. Write $q=\operatorname{den}(n^2/h)\mid h$, $v=2q(m-Y)\in\{1,\ldots,2q-1\}$. Then in lowest terms
$$
 x'^2=(n^2/h)^2-n^2=B/q^2,\quad a'=q^2,\quad
 N=q^2m^2-B,\quad 4N=4mvq+(hq)^2-v^2.
$$
In particular $N\ge mq$, $(N,q)=1$ and $(N,m)\le(hq)^2$ since the difference of squares is positive. Subtraction at $m$ gives
$$
 a''=N/(N,Bm^2)=N/(N,m^4)\ge m/(h^8q^7),\qquad
 n''=\lceil m x'/h'\rceil\ll m^{3/2}q^{1/2}\ll m^{14/9}.
$$
Here $(h')^2=N/q^2$. If $q\ge m^{1/91}$, use $a'$. Otherwise $a''\gg m^{1/9-7/91}$, and $(1/9-7/91)9/14=2/91$. The split keeps the numerator at the first step instead of losing seven extra powers of $h$ at the second.

For $h=1$, $n=s^2/2-1$ is odd. Then $m=n^2$, $h'=n$, $x''^2=n^6-n^4$, $y=n''=n^3-(n-1)/2$. The defect $D_*=y^2-x''^2=n^3+(n-1)^2/4$ lies between zero and $2y-1$. Also $4D_*=(n+1)(4n^2-3n+1)$ and $4(D_*-y)=n^2-1$. The second factor has gcd at most 16 with $n^2-1$ by evaluation at $\pm1$, hence also with $y$. Thus $a'''=D_* /(D_*,y^4)\gg n^2$ while $n'''\asymp n^{9/2}$. This is the stronger exit of R20. Unbounded start positions imply unbounded exit positions, as required.

**Consequence using R20 §§2–5.** Below the strict limsup threshold $2/91$, every late seven consecutive dependent edges would have five interior rows with at most two initial non-D and at most one trailing non-D, forcing DD. Hence every late seven edges contain a multiplicative break. With the same cover hypotheses and notation as R20 (B), replace $\lfloor W/11\rfloor$ by $\lfloor W/8\rfloor$ by partitioning into eight-state blocks. In particular with bounded class rank every sufficiently late eight states contain a trace denominator with outside part $P_i^{(S)}> n_i^{10^{-20}}$ for any fixed finite $S$. This consequence imports the earlier paper argument; the DD bound itself does not use that cover.

## 2. A residue obstruction even for nonsquare odd centers

Suppose six consecutive states have $a=1$, identical rational square class and the first denominator is a nonzero square modulo 7. **Four edges starting at the first state must contain DD.** Thus no such blocks arbitrarily late below the threshold in §1; in particular no infinite constant-class unit tail starting with this residue. We do not assume that a general orbit visits it.

As in [R23-X §2](../../round23/r23-X/report.md), on each of the first five states $h$ is integral by $h^2=n^2R'/R$ and $h^2=n^2-b$, and $h\mid n^2$ since $x'^2$ is integral. Thus $h$ is a unit modulo 7, else $n$ vanishes too. Also $n$ is a unit because $-1$ is nonsquare. The property propagates by $b'=bn^2/h^2$.

Write $(t,y)=(n,h)\bmod 7$. Of the 12 unit pairs with $t^2-y^2\in\{1,2,4\}$, the next pair $(u,v)$ satisfies
$$
 \text{D (even)}:\ (u,v)=(t^2/y-y/2,y/2);
 \qquad
 \text{O (odd)}:\ u=t^2/y-(y-1)/2,\quad v^2=u+(y^2-1)/4.
$$
These formulas follow from $0<Y-x'<1/2$. Testing the three square residues in each coordinate, the only O sources are $(3,1),(4,1)$ and targets $(2,3),(2,4)$. Neither target nor its D image, respectively $(1,5),(6,2)$, is an O source. Thus OO and ODO are impossible. Every four-letter word avoiding DD contains OO or ODO. The sixth state is retained to justify integrality of the fifth gap.

**Limit.** This does not settle nonsquare centers at arbitrary residues proposed in the [candidate](candidate.md), nonunit numerators, or an infinite sequence with large numerator bursts. A local block restriction is not a proof of either termination or nontermination.
