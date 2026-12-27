SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R75-X | At most four exact terminal directions at any scale-separated node

**Theorem (paper).** Let $\Omega>0$ be rational. Take any integers $1\le q\le Q$ and ordinary strict roots $n=\lceil q/\sqrt\Omega\rceil$ with
$$ \Omega/q^2=1/n^2+1/N^2,\quad N\in\mathbb N. $$
There are at most **four** distinct directions $n/q$ with $n>Q^{2000}$, and at most **three** if $\Omega$ is a rational square. No common history, lift restriction, depth or earlier word is needed. The final direction $N/q$ is determined. The large exponent is only for explicitness.

## 1. Minimal clearing and the fifth branch

Take the least positive W with $V=W^2\Omega$ integral. Thus $(W,\prod p^{\lfloor v_p(V)/2\rfloor})=1$. For each direction choose one representative. With
$$ g=(qW,n),\quad T=n/g,\quad S=qW/g,\quad k=nS/N $$
we have $k^2=VT^2-S^2$ and k is integral. From [R74](../../round74/r74-X/report.md) with D=1 we get $k\mid qg$; in detail $(k,S)\mid q$, $k/(k,S)\mid g$. Write $a=qg/k$ and $x=n/q$, so
$$ Vx^2-W^2=g^4/a^2 . \tag{1} $$
For any m distinct directions, $G=\prod g_i$ satisfies $G\mid Wc$ with an integer $c\le Q^{m(m+1)/2}$. Indeed take c to be the product of the q's times the product of all pairwise gcd's of the g's; each gcd divides a nonzero determinant of magnitude below Q. We can assume $Q\ge2$.

At most one representative has $n-q/\sqrt\Omega<1/Q$, again by the determinant. Call the others large-gap. Put H equal to the least n in the chosen collection; $W\le H\sqrt V$. Each large-gap direction has
$$ g^4\ge a^2 HV/Q^3 . $$
Five large-gap directions imply $(HV)^{5/4}\le W Q^{15+15/4}$, so $H V^3\le Q^{75}$. For four, writing G for just their product,
$$
 HV\sqrt{\prod a_i}/Q^3\le G\le W Q^{10},\qquad V\prod a_i\le Q^{26}. \tag{2}
$$
If V is square, $k^2\ge T\sqrt V$ by the positive integer difference of $T\sqrt V$ and S. Then $g^3\ge H\sqrt V/Q^2$ even for tiny gaps. Four directions give $H\sqrt V\le Q^{38}$.

## 2. Saturation determines a low-height polynomial

Suppose five directions remain, so exactly four have large gap. Label the exceptional one 0. Using all five in the product bound and (2) gives $g_0\le Q^{18}$. Write
$$
 b=(g_0 k_0/q_0)^2,\qquad u=x_0,\qquad r_i=x_i-u,\qquad K=G/W .
$$
The positive rational b has numerator at most $Q^{74}$ and denominator at most $Q^2$. Each $r_i$ is nonzero with numerator and denominator at most $Q^2$ by the determinant. To bound K, note that $G\mid Wc$ means $K=c/(Wc/G)$ with $c\le Q^{10}$ and $K\ge Q^{-3}$; more precisely its **numerator** is at most $Q^{10}$ and its **denominator** at most $Q^{13}$, which are the bounds used below.

Since $W^2=Vu^2-b$, multiply (1) over the four large-gap directions:
$$
 \left(\prod a_i^2\right)\prod_{i=1}^4 (b+2Vr_i u+Vr_i^2)
   =K^4(Vu^2-b)^2 . \tag{3}
$$
This is not a polynomial identity: the right side vanishes at the positive real $\sqrt{b/V}$; at that point each left factor is $V(\sqrt{b/V}+r_i)^2$. At the negative root the opposite sign is required. Alternatively, **the coefficient of degree zero** need not be compared: every linear factor on the left has a real root of absolute value at least $\sqrt{b/V}$ by AM-GM, with equality only for $r_i=\pm\sqrt{b/V}$. Four distinct nonzero shifts cannot all be those two numbers. Hence the polynomial difference is nonzero.

For clarity, a common integer multiplier is the fourth power of the denominator of b times the product of squared denominators of the $r_i$ times the fourth power of the denominator of K, at most $Q^{76}$. Each left linear polynomial has coefficients of magnitude at most $Q^{76}$, $\prod a_i^2\le Q^{52}$, $K^4\le Q^{40}$. Thus all cleared coefficients have magnitude below $Q^{500}$ by direct multiplication. A nonzero integer polynomial with these coefficients has no root of magnitude above $1+Q^{500}$ by the geometric series bound. But $u\ge H/Q>Q^{1999}$. This contradiction proves the theorem.

**Boundary.** The result controls the last two ordinary roots after a shared normalized prefix. It does not bound the number of distinct prefixes, the number of multipliers per direction, or arbitrary earlier choices. The four-direction case without a fifth small parameter b is not eliminated here.
