SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R28-X | One equal-class edge now suffices for a gap bound

Use a strict suffix of a hypothetical infinite original square-greedy trajectory. As in [R27](../../round27/r27-X/report.md), let
$$
 R_i=a_i/b_i,\quad n=n_i=\lceil R_i^{-1/2}\rceil,\quad h=h_i=\sqrt{n^2-1/R_i},\qquad R_{i+1}=R_i-1/n^2.
$$
Write $m=n_{i+1}$, $H=h_{i+1}$, and
$d_i=(b_i,n_i^2)$, $k_i=\operatorname{lcm}(b_i,n_i^2)/b_{i+1}$, $e_i=d_i/k_i\ge1$.

**Theorem.** Assume $a_i=n_i^{o(1)}$ along the suffix. At every sufficiently late edge with $[R_i]=[R_{i+1}]$ (equivalently $h$ rational), put $c=2m-2n^2/h+h$. Then $0\le c<2$, $h\ne c$, and:

* For $c>0$,
$$ h^9\ \ge\ n^{2-o(1)}e_{i+1},\qquad
 m\ \le\ n^{16/9+o(1)}e_{i+1}^{-1/9}. $$
* For an exact halving D ($c=0$),
$$ h^{11}\ \ge\ n^{4-o(1)}e_{i+2},\qquad
 e_i\ \ge\ h n^{-o(1)},\qquad
 m\ \le\ n^{18/11+o(1)}e_{i+2}^{-1/11}. $$

In particular an adjacent root growth exponent exceeding $16/9$ by any fixed amount forces a **square-class change** at late positions. A strict limsup below $4/11$ for $\log e_i/\log n_i$ rules out all late D, not merely D preceded by a rational gap. We do not require $[R_{i-1}]=[R_i]$, bounded class rank, or small $e_i$ in the theorem itself. The estimates supplement, not replace, R27's stronger D exponent $1/2$ when that incoming agreement is available.

## 1. A local divisor with a zero exception

For rational $h$, the estimates of R27 §1 apply locally since
$$ h^2=n^2R_{i+1}/R_i,\qquad (n^2/h)^2=1/R_{i+1}+n^2 . $$
Denominators of $h,n^2/h$ are subpower and $n^{3/2}\ll m\asymp n^2/h\ll n^{2+o(1)}$, since $1/a_i\le h^2<2n$. Thus any fixed number of adjacent log scales are comparable. The unrounded next root differs from $n^2/h-h/2$ by a strictly negative $O(n^{-1/2})$ error. It follows by the rational grid that $0\le c<2$ eventually and $c$ has subpower height (maximum of absolute numerator and denominator). We have
$$ H^2=cm+(h^2-c^2)/4=(c/h)n^2+(h-c)^2/4. $$

Set $D=a_{i+1}$ (an integer, not the name of a step), $L=DH^2=Dm^2-b_{i+1}$, $A=\operatorname{den}(4Dc)$, $B=AD(h^2-c^2)$. Then
$$
 B=4AL-(4ADc)m\in\mathbb Z,\qquad
 a_{i+2}=L/(L,m^4),\qquad
 L\mid a_{i+2}B^4,\qquad d_{i+1}\mid B^2. \tag{1}
$$
Indeed $(L,b_{i+1}m^2)=(L,Dm^4)=(L,m^4)$; also $d_{i+1}$ divides $L$ and $m^2$. By the exact reduced identity $d_{i+1}^2=e_{i+1}L/a_{i+2}$, if $c>0$ and $h\ne c$,
$$
 e_{i+1}n^{2-o(1)}/h\le d_{i+1}^2\le B^4\le n^{o(1)}(1+h)^8 .
$$
Here $1+h\le h n^{o(1)}$ by the bound on $a_i$. This proves the positive assertion except for the zero of $B$, which cannot be ignored.

## 2. Excluding the entire branch $h=c$

Suppose such indices occur arbitrarily late. Then $h$ itself has subpower height, $m=n^2/h$ is integral and $H=n$. The next offset $j=2n_{i+2}-2m^2/n+n$ is nonnegative with subpower height.

We use the following elementary fact. Let $X$ be a positive integer comparable to $n$, let $s>0$ have subpower rational height, and let $P(T)$ be a bounded-degree rational polynomial with coefficients of subpower height. If $P$ has a nonconstant factor left after removing every $T\pm s$ factor, its value cannot satisfy
$$ P(X)\mid (X^2-s^2)^4 \quad\text{up to nonzero subpower factors}. \tag{2} $$
More precisely (2) means $uP(X)$ is an integer dividing $v(X^2-s^2)^4$ for nonzero rationals $u,v$ of subpower height with integral right side. Clear denominators of all polynomials and $u,v,s$. Synthetic division by the linear factors preserves subpower height since the degree is bounded. For a primitive integral remaining factor $Q$ obtained by taking the whole remainder and clearing content, this gives $Q(X)\mid M(qX-p)^4(qX+p)^4$ with $s=p/q$ reduced, $M\ne0$ an integer of subpower size. But $(Q(X),qX\mp p)$ divides $q^{\deg Q} Q(\pm s)$ by evaluation, a nonzero subpower integer. This contradicts $|Q(X)|\ge n^{1-o(1)}$ from its leading term. The claim is uniform for moving coefficients.

**If $j>0$**, put $X=n,s=j,K=h_{i+2}^2$. At the next edge,
$$ 4h^2 K=P(X),\qquad P(T)=4sT^3+h^2(T-s)^2 . $$
Apply (1) there with gap $X$ and offset $s$. It implies (2) since the numerator factors, $A$, $h$ and all denominators used to scale $K$ have subpower height. But $P(s)\ne0$, and $P$ cannot be a multiple of $(T+s)^3$ (the linear coefficient is negative and the leading coefficient positive). Thus some factor remains.

**If $j=0$**, this is D at $i+1$. Thus $n$ is even, $X=n/2=h_{i+2}$, and $r=n_{i+2}=8X^3/h^2-X$. The next offset $s=2n_{i+3}-2r^2/X+X$ is strictly positive eventually: otherwise DD arbitrarily late contradicts [R24-X §1](../../round24/r24-X/report.md) under the numerator hypothesis. Now $K=h_{i+3}^2$ satisfies
$$ 4h^4 K=P(X),\qquad P(T)=4sT(8T^2-h^2)^2+h^4(T-s)^2 . $$
Again (1) gives (2), this time two edges after the start. The quintic has zero fourth-degree coefficient. If every root were $\pm s$, their sum would be a nonzero odd multiple of $s$, impossible. This excludes the last case. The use of a fifth-degree polynomial removes the need to assume the losses $e_i$ are small.

## 3. Exact halving without an incoming rational gap

If $c=0$, the monic equation $h^2+2mh-2n^2=0$ gives an even integer $h$ and $H=h/2$. By R24 the next edge is not D eventually. Apply the already proved positive case at that next rational gap to get
$$ (h/2)^9\ge m^{2-o(1)}e_{i+2}\gg (n^2/h)^2 n^{-o(1)} e_{i+2} . $$
This proves the stated eleventh power and the root bound. For the loss, the calculation in [R27-X §2](../../round27/r27-X/report.md) needs no incoming gap for $e_i\ge h/(2\sqrt{a_{i+2}})$: if $t=\operatorname{den}(n/h)$, then $e_i=h^2/t^4$ and $t^4\mid 2h\sqrt{a_{i+2}}$. This proves the other inequality.

[Subtraction test](split.py) · [polynomial stripping](polynomial.py) · [independent divisor and orbit checks](../r28-redteam/audit_x.py). The result does not imply a given orbit has subpower numerators, that equal classes recur, or that class changes lead to nontermination. In particular $16/9$ is above the ordinary lower growth exponent $3/2$.
