SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R74-X | Terminal branching without lift restrictions

A local paper theorem for the ordinary square rule, with no restriction on the intervening or final lifts. Fix $\xi>0$, $W_0$ a positive integer with $W_0^2\xi$ integral. Start with remainder $\xi/q^2$, history $q W_0$, where $1\le q\le Q$ is integral. Fix the first i directions $n_j/q$ in common, with all those steps strict and $n_0\ge5$. A child is a distinct **direction** $n/q$ at the next cut, not a distinct q. Write L for the minimum $\log n$ at the node.

1. For any fixed $\delta>0$, when $\log(Q W_0)+i+1=o(L)$ there are eventually at most $\lfloor 2/\delta\rfloor$ children with $g=(n,M)\ge n^\delta$, M the history at the cut.
2. Under the same scale separation, at most **seven** directions can terminate with exactly two roots remaining (including the current one). Explicitly, it suffices that
$$ L>4\log(4W_0)+4i\log4+250\log Q. $$
This bound applies also with large lifts, square classes unchanged, or gcd's arbitrarily small. The second root divided by q is fixed once the first direction is given.

## Common history and divisibility

At the node the remainder is $\Omega/q^2$ and $M=qW$, where $\Omega=\xi-\sum_{j<i}(n_j/q)^{-2}$ and W is the rational LCM of $W_0$ and all the fixed directions (primewise maximum of orders). W is an integer because $W_0$ is. The lift $V=W^2\Omega$ is a common positive integer. Write $x=q/\sqrt\Omega$; then $n=\lceil x\rceil$. The usual growth follows from $R_{j+1}<(n_j-1)^{-2}-n_j^{-2}<4/n_j^3$ for $n_j\ge5$. Thus $\log(n_j/4)\le(2/3)^{i-j}\log(n/4)$ and
$$\log W\le 2L+\log W_0+i\log4,\qquad \sqrt V=W/\sqrt{1/\Omega}\ge W e^{-L}.$$
For two directions $0<|q'n-q n'|<\max(q,q')\le Q$. Thus for any m distinct children and any divisors $a_j\mid n_j$ (here j labels children) with $a_j\mid q_j F$ for the same positive integer F,
$$\prod a_j\le F Q^{c_m},\qquad c_m=m+\tbinom m2.$$
Indeed their LCM divides $F\prod q_j$ and their pairwise gcd's divide the determinants; use the largest order and charge all smaller orders at each prime to pairwise minima. Taking F=W and $a_j=g_j$ gives
$(m\delta-2)L\le\log W_0+i\log4+c_m\log Q$, proving 1.

## Two separate divisibility budgets

Suppose the next two roots are n and N, ending exactly. Put $S=M/g,T=n/g$. Then
$$ k^2=T^2 V-S^2,\qquad k=n S/N $$
for a positive integer k, since the rational square is integral. Let $d=(k,S)$, $y=k/d$, and $D=(W,\prod_p p^{\lfloor v_p(V)/2\rfloor})$. Then
$$d^2\mid V,\qquad y\mid g,\qquad yD\mid qW .$$
Indeed $(T,kS)=1$, so the first claim follows from the equation, and $k\mid n S$ yields the second. At $p\mid y$, $v_p(k)>v_p(S)$ forces $v_p(V)=2v_p(S)$; thus $v_p(D)\le v_p(S)$ and $yD\mid gS$ there. At all other primes use $D\mid W$. Also $d\mid qD$ since $d\mid qW$ and $d^2\mid V$.

At most one direction has $n-x<1/Q$ by the determinant. Each remaining direction has
$$ (n/Q)^{1/2}\le (n^2-x^2)^{1/2}=g y d/\sqrt V\le g y Q D/\sqrt V . $$
Apply the two budgets to g with $F=W$ and to y with $F=W/D$. Multiplying for m such directions gives
$$
 e^{mL/2}\le Q^{2c_m+3m/2}\frac{W^2}{D}\left(\frac{D}{\sqrt V}\right)^m
 \le Q^{2c_m+3m/2} W e^L .
$$
For $m=7$ this would force $L\le2\log W_0+2i\log4+133\log Q$, proving 2 with the stated **sufficient** threshold. The one-budget bound $k\le g\sqrt V$ alone would only give eight plus one.

## Application and boundary

At any strict anchor with fixed reduced pair $s,t$ and lift U, take $W_0=s,\ \xi=U/s^2,\ q=(M_0,n_0)$ with $n_0=qt$. Since $n_0^2-x_0^2=q^2(t^2 U-s^2)/U<2n_0$, take $Q=2t U$. In particular if $U\le n_0$ for all anchor scales, $\log Q\le 2\log n_0+\log 2$, $\log W_0\le1.5\log n_0$ for each. For $\log n_0\ge10$ and $i\ge20$ the concrete threshold follows from $L\ge (3/2)^i(\log n_0-\log4)+\log4$ at a minimizing scale. There is **no light condition after the anchor** in this application.

These are sibling counts, not bounds on the number of distinct earlier prefixes. Unrestricted interior children with small g and non-small gap need not be controlled here. Neither the number of starting anchors nor the number of terminating original fractions is bounded by seven.
