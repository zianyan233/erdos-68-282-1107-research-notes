SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R61-X | A forced large denominator in every three overlapping pairs

Use the two-root parameters of [R60](../../round60/r60-X/report.md). In **every** block of four consecutive ordinary choices with first root at least 5, let $n_i$ be the roots, $S_i$ the actual state just before choice i, and
$$ w_i=\operatorname{den}(n_i n_{i+1}S_i). $$
For some absolute $c>0$,
$$ \boxed{\qquad \max_{i=0,1,2}\ w_i/n_i^{1/9}\ \ge c .\qquad} \tag{1} $$
In particular no infinite ordinary trajectory can keep these denominators subpower even on arbitrarily late runs of three pairs. This is a pointwise condition, including interiors of terminating trajectories. No claim is made that large denominators imply termination.

## 1. The adjacent identity and its mesh

Write $n,m,N$ for three successive choices, $w=w_0,v=w_1$, and primes for the second pair's parameters. Then $A=t/w$, $Z>0$, $F=An-m$, $J=AF-n$, $G=AJ-F$ and
$$
 A'=FN/n^2,\quad F'=ZN/n^2,\quad
 D=A^2-2-Z(N/n^2)^2,\quad J'-G=-FD.
$$
Indeed $S'=F/(n^2m)$ and $mF=n^2+Z$. Write $f=wF$, $X=w^2 J$, $Y=w^3G$, all integral, and $H=(f,n^2)$. Then
$$ H\mid X^2,\quad H\mid w^2Z,\quad n^2/H\mid vN . $$
Use $X=tf-w^2n$, $w^2Z=wfm-w^2n^2$ and $vA'\in\mathbb Z$. In particular
$$ w^2 v^2 H D\in\mathbb Z. \tag{2} $$
One factor H rather than its square suffices because of the second divisibility.

If $F<1$ then $nJ=F^2+Z<F^2+3F<4$ since $Z<3n^2/m\le3F$. Thus $w>\sqrt n/2$. In what follows suppose $F\ge1$; then $F^2\le nJ<4F^2$ and
$$ m\ll n^{3/2}J^{-1/2}. \tag{3} $$
The two terms $A^2-2-(m/n)^2=(F^2+2Z)/n^2$ and $Z(N/n^2)^2-(m/n)^2$ are nonnegative. The first is at most $2J/n$. For the second, $N-1<nm/\sqrt Z\le N$ gives the bound
$$ 3m^2/(n^2 N)\le3m\sqrt Z/n^3\ll1/(n\sqrt F) $$
using $N\ge7$, $Z<3F$, $mF\le(1+3/m)n^2$. Since $J<7$, if $D\ne0$ (2) gives
$$ n\ll w^2 v^2 H\le w^6 v^2 J^2. \tag{4} $$
For $B=\max(w/n^{1/9},v/m^{1/9})$, substitution of (3) in (4) gives $n\ll B^8 n J^{17/9}$. Thus $B\gg1$ without using a fourth root.

## 2. The equality cannot persist cheaply

The mesh argument does not exclude $D=0$. In that case
$$ J'=G,\qquad G'=NJ^2/n^2\ge n^{1/4}J^{5/4}/\sqrt G . \tag{5} $$
For the identity use $FG-Z=J^2$; for the inequality use $N\ge nm/\sqrt Z,\ m\ge n^2/F,\ Z\le FG,\ F\le\sqrt{nJ}$. This calculation is valid also for $F<1$. Since $G,G'<100$,
$$ J\ll n^{-1/5},\qquad J'=G\gg n^{1/2}J^{5/2}. \tag{6} $$
If the second triple is not an equality, §1 at m proves (1). If both are equalities, $J'\ll m^{-1/5}\ll n^{-3/10}$, so (6) forces $J\ll n^{-8/25}$ and hence $w\gg n^{4/25}$, more than needed. This proves (1).

Even for one equality, $w^3\mid v^2Y$ since $v^2J'$ is integral. By [R60 (3)](../../round60/r60-X/report.md), $(Y,w^3)=(X,w^3)$, so $w^3\le v^2 X$. Thus $J\ge\max(w^{-2},w/v^2)\ge v^{-4/3}$, and (6) gives $n\ll v^{20/3}$. These are restrictions on a possible equality, not its exclusion. In particular searching unsuccessfully for examples is not used in the proof.
