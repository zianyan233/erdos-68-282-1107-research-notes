SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R76-X | Four separated terminal branches have polynomially many common inputs, across all heights

Fix real $Q,R\ge2$. Use the strict ordinary ceiling rule of [R75](../../round75/r75-X/report.md). Count rational $\Omega>0$ admitting four solutions
$$
 1\le q_i\le Q,\quad n_i=\lceil q_i/\sqrt\Omega\rceil,\quad
 \Omega/q_i^2=1/n_i^2+1/N_i^2,\quad n_i-q_i/\sqrt\Omega\ge1/R ,
$$
in positive integers with **distinct** $x_i=n_i/q_i$. The number of such $\Omega$ is at most $(QR)^{O(1)}$, over all root sizes. The implied exponent and constants are absolute. In fact the number of marked quadruples is bounded the same way.

Thus at fixed Q, outside finitely many common inputs, there are at most **three** terminal directions or there is a uniquely close one (among four, take $R>Q$; uniqueness refers to its direction). In any sequence of distinct four-direction inputs with fixed Q and one representative per direction the smallest ceiling gap must tend to zero. This is **not** an effective bound on the largest root and does not cover all four-direction inputs by a finite set.

## 1. Data of controlled height

Order $x_i$ increasingly. Set $P=QR$, $u=x_1$, $r_i=x_i-u$, $V=W^2\Omega$ with minimal W. Write "controlled" for a positive quantity between $P^{-C}$ and $P^C$ for some absolute C, and "bounded height" for rational numerator and denominator at most $P^C$ in absolute value. The $r_i$ have bounded height, $r_1=0$, $Q^{-2}\le r_i<1$ otherwise. Use $g_i,a_i$ of R75, $G=\prod g_i$, $K=G/W$. Then
$$
 g_i^4=a_i^2(Vx_i^2-W^2)\ge a_i^2 V u/P,\quad
 Vu\sqrt{\prod a_i}/P\le G\le Q^{10}W\le Q^{10}u\sqrt V.
$$
Hence $V\prod a_i\le P^2 Q^{20}$. K has numerator at most $Q^{10}$ by the divisibility $G\mid W c$ of R75, and $K\ge1/P$. This gives only polynomially many choices of the entire list $V,(a_i),(r_i),K,(q_i)$. If $u\le P^C$ for any fixed C, W is polynomially bounded too; $\Omega$ and the $q_i$ determine the marked solutions. We can therefore take u larger than any needed fixed power of P.

## 2. A one-sided approximation

Set $t=(Vu^2-W^2)/u$. Then $1/P\le t<2V$. Multiplication gives the exact equation
$$
 F_u(t):=\left(\prod a_i^2\right)\prod_i(t+2Vr_i+Vr_i^2/u)
       =K^4(V-t/u)^2 .
$$
Let $\tau$ be the unique positive solution of $F_\infty(\tau)=K^4 V^2$ obtained by dropping the $1/u$ terms. Strictly $t<\tau$, since $0<V-t/u<V$ and $F_\infty(t)\le F_u(t)$. The difference $F_\infty(\tau)-F_\infty(t)$ is $O(P^C/u)$ by expansion, and $F_\infty'(z)\ge 4/P^3$ for $z\ge t$. Thus $\tau-t=O(P^C/u)$, changing C as needed. With positive real roots put
$$
 \alpha=\left[\frac{a_2^2}{a_1^2}\left(1+\frac{2Vr_2}{\tau}\right)\right]^{1/4}.
$$
Since $(g_2/g_1)^4=(a_2/a_1)^2(1+(2Vr_2+Vr_2^2/u)/t)$, we have
$$ 0<g_2/g_1-\alpha\ll P^C/u . $$
The strict sign prevents an exact rational resonance. All positive factors and the limiting fourth root are controlled by the preceding bounds. The degree of $\alpha$ is at most 16 and its absolute multiplicative height is at most $P^C$: substitute $\tau=2Vr_2/((a_1/a_2)^2\alpha^4-1)$ into the quartic and clear denominators. This nonzero polynomial has bounded degree and polynomially bounded coefficients, hence so does the Mahler measure of any irreducible factor by the root bound and Gauss's lemma.

## 3. Counting, not estimating the largest root

For the reduced fraction $\beta=g_2/g_1$ write H for the maximum of numerator and denominator. We have $P^{-C}u^{1/4}\le H\le P^C u^{1/4}$ by the fourth powers above and $(g_1,g_2)\le Q$ from the cross determinant. Thus for u above a sufficiently large fixed power of P,
$$ 0<|\alpha-\beta|\le H^{-3},\qquad H>\max(2,H(\alpha)). $$
For rational $\alpha$ ordinary spacing excludes this. For irrational $\alpha$, [Evertse, On the Quantitative Subspace Theorem, Theorem 1.1, pp. 1–2](https://arxiv.org/pdf/1008.2268#page=2) with $\delta=1$ gives an absolute bound on the number of such large rational solutions for degree at most 16. This is the only non-elementary step.

Each reduced ratio has at most Q lifts to $(g_1,g_2)$ by their gcd bound. Recover u **linearly** by
$$ 2Vr_2 u=g_2^4/a_2^2-g_1^4/a_1^2-Vr_2^2 . $$
Now $W^2=Vu^2-g_1^4/a_1^2$ determines $\Omega$. This proves the count.

**Boundary.** The gap cutoff is on just the closest normalized branch if phrased instead as $x_1-1/\sqrt\Omega\ge1/R$, which implies all the displayed gap inequalities. Without a cutoff the coefficient data can grow, so the Roth count is not uniform in that sense. No independence of entries to a common node or correspondence with all original fractions has been assumed.
