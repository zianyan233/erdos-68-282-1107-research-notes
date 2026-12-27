SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R27-X | A cost for matching the predicted square class

Use an infinite strict suffix of the original square-greedy iteration:
$R_i=a_i/b_i$ reduced, $n_i=\lceil R_i^{-1/2}\rceil$, $h_i^2=n_i^2-1/R_i$, $R_{i+1}=R_i-1/n_i^2$. Let
$$ d_i=(b_i,n_i^2),\qquad k_i=\operatorname{lcm}(b_i,n_i^2)/b_{i+1},\qquad e_i=d_i/k_i. $$
Here $k_i$ divides $d_i$: at a prime of unequal denominator orders no cancellation occurs at the lcm, and at equal orders cancellation cannot exceed the order. Write $[t]$ for the rational square class of $t>0$ and $\mathrm{sf}(t)$ for its squarefree positive integer representative.

**Theorem.** Suppose $a_i=n_i^{o(1)}$ along the suffix. At sufficiently late indices with
$[R_{i-1}]=[R_i]=[R_{i+1}]$, write
$$
 N=n_{i-1},\ n=n_i,\ m=n_{i+1},\quad g=h_{i-1},\ h=h_i,\ H=h_{i+1},
 \qquad \alpha=2n-2N^2/g+g,\quad c=2m-2n^2/h+h.
$$
Then $0\le c<2$ and:
1. If $c=0$, then $e_i\ge n^{1/2-o(1)}$.
2. If $c>0$ and $[H^2]=[c/h]$, then
$$ \mathrm{sf}(c/h)\ge n^{1/6-o(1)},\qquad e_i\ge n^{1/3-o(1)}. $$

Thus below a strict limsup exponent of $1/3$ for $e_i$, every such late triple has **positive** $c$ and a **mismatch** of the next ratio class $[R_{i+2}/R_{i+1}]$ with $[c/h]$. The latter is the class of the leading term of $H^2$, not necessarily the current class. Four equal classes then require nonsquare $c/h$, not an outright contradiction. Neither a prescribed halving nor rationality of $H$ is assumed.

## 1. Scale and exact identities

The identities $h^2=n^2 R_{i+1}/R_i$ and $(n^2/h)^2=1/R_{i+1}+n^2$ give rational $g,h$ and subpower denominators for $g,h,N^2/g,n^2/h$. Indeed $1/a_i\le h^2<2n$, and the next reciprocal root is $x'=n\sqrt{n^2-h^2}/h$, hence $n^{3/2}\ll m\ll n^{2+o(1)}$ and all adjacent log scales are comparable. Also
$$
 0<n^2/h-h/2-x'=\frac{h^3}{2(n+\sqrt{n^2-h^2})^2}\ll n^{-1/2}.
$$
Consequently $c<2$ and $c$ cannot be negative eventually, by the subpower rational denominator. The same applies to $\alpha$. Nonzero values have numerator and denominator $n^{o(1)}$ in lowest terms. Direct expansion gives
$$ h^2=\alpha n+(g^2-\alpha^2)/4,\quad
 H^2=cm+(h^2-c^2)/4=(c/h)n^2+(h-c)^2/4,\quad
 h^2=d_i^2a_{i+1}/(a_i e_i). $$

## 2. Exact halving

If $c=0$ the monic equation $h^2+2mh-2n^2=0$ forces an even integer $h$, and $H=h/2$. By [R24-X §1](../../round24/r24-X/report.md) we cannot have $\alpha=0$ too at arbitrarily late positions: two successive exact halvings force a positive limsup exponent for the numerator. Hence $h\ge n^{1/2-o(1)}$. We have $a_i=a_{i+1}=1$ since $h$ and $n^2/h$ are integral. Put $T=n/h$ and $t=\operatorname{den}(T)$. Then $t^2\mid h$, $d_i=(h/t)^2$, $k_i=t^2$, and $e_i=h^2/t^4$. Since $m/(h/2)=2T^2-1$,
$$
 \sqrt{a_{i+2}}=\operatorname{den}(m^2/(h/2))
 =\operatorname{den}\big((h/2)(2T^2-1)^2\big).
$$
The first equality uses $1/R_{i+2}=(m^2/H)^2-m^2$. Clearing denominators with $T=s/t$ gives $t^4\mid 2h\sqrt{a_{i+2}}$, because $(2s^2-t^2,t^2)\mid2$. Thus $e_i\ge h/(2\sqrt{a_{i+2}})$.

## 3. A second-order comparison with a rational grid

Let $c>0$, $\theta=\sqrt{c/h}$ and $\kappa=\mathrm{sf}(c/h)$. Then
$$
 H^2-(\theta n+\alpha/(8\theta))^2
 =(g^2-\alpha^2)/16-hc/2+c^2/4-\alpha^2 h/(64c).
$$
The right side is $O(n^{2/3+o(1)})$ since $g^2<2N\ll n^{2/3}$. The sum of the roots is at least $\theta n\ge n^{3/4-o(1)}$. Thus their difference is $O(n^{-1/12+o(1)})$. If the classes match, multiplication by $\sqrt\kappa$ makes the three terms in the difference rational, with subpower **denominators**. For the middle term use $(\sqrt\kappa\,\theta n)^2=\kappa c n^2/h$, not $\kappa c/h$ alone: the former has subpower denominator, while the latter has not yet been shown to. The other two squares are $\kappa H^2$ and $\kappa h/c$. Thus the scaled difference, if nonzero, is at least $n^{-o(1)}$ in absolute value, proving the bound on $\kappa$.

**No exact coincidence.** If $\alpha=0$, $g$ is an even integer and $h=g/2$ integral. Exact coincidence forces $h=c$, hence $h=1$ and $n=N^2/2-1$ odd. The explicit $h=1$ computation of [R24-X §1](../../round24/r24-X/report.md) uses only this oddness and $h=1$ from this point on. It gives $a_{i+3}\gg n^2$, $n_{i+3}\asymp n^{9/2}$, impossible arbitrarily late.

If $\alpha>0$, equality gives
$$ 16c\alpha n=16c(h-c)^2-\alpha^2 h. $$
Write $h=P/Q$ in lowest terms, $P\ge n^{1/2-o(1)}$, $Q=n^{o(1)}$. Clear the small denominators including $Q^2$ and reduce modulo $P$: $P\mid Un-V$ with integers $U,V$ of subpower size and $V\ne0$ from $16c^3$. Also $P\mid W n^2$ where $W=\operatorname{den}(n^2/h)=n^{o(1)}$. Then $P\mid W V^2$, a contradiction.

## 4. Cost in lost cancellation

Outside primes of $a_i a_{i+1}$ and the numerator and denominator of $c$, $v_p(e_i)$ is even by the last identity in §1. If $v_p(d_i)$ were odd, the incoming denominator order would be below that of $n^2$, so $v_p(k_i)=0$ and $v_p(e_i)$ odd, impossible. Thus $v_p(d_i)$ is even. Now if $p\mid\kappa$ then $v_p(h)$ is odd, so $v_p(e_i)\ge2$. The product of excluded primes is subpower. Hence $\kappa\le n^{o(1)}\sqrt{e_i}$, as needed.

[Coordinate checks](coordinates.py) and [direct rational checks](../r27-redteam/audit_x.py) test the algebra, not the limits. This argument does not show that equal-class triples recur, that matching must occur, or that a hypothetical infinite orbit has small numerators.
