SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R70-X | A root-uniform count for the exact adjacent resonance

Consider all strict ordinary square steps with history scale M, lift $V=M^2R$, root n, $g=(M,n)$, $s=M/g,t=n/g$ and next lift $U=t^2 V-s^2$. Use $u=(n+x)/(n-x)$, $x=M/\sqrt V$, and primes for shifts. Count states $(M,V)$ with
$$ N\le n\le2N,\quad V,U\le Y,\qquad [V]=[U],\qquad u^3=(u')^2 $$
where the next step is strict too. For $N,Y\ge2$ their number, across **all** starting fractions and histories, is
$$
 \boxed{O\big(Y^{3/2}\log^2(2Y)\big)} .
$$
Histories leading to the same state are not counted separately. This applies in particular to matches in [R69](../../round69/r69-X/report.md) using the local upper bound Y on V,U. No bound on the third lift is needed once the resonance is given. The [earlier Pell examples](../../round14/r14-X/report.md) caution against claiming emptiness.

## A quantized rounding parameter

Write $V=D A^2,U=D B^2$ with D squarefree, $H=\sqrt{n^2-x^2}=g B/A$, $v=(n+x)/H=\sqrt u$ and $z=v+1/v=2At/B$. The next reciprocal root is $x'=nx/H$; from $u'=v^3$ its ceiling m satisfies
$$
 \frac mn=\frac{v-v^{-1}}2\,\frac{v^3+1}{v^3-1}
 =\frac{(z-1)(z+2)}{2(z+1)}
 =\frac{(2At-B)(At+B)}{B(2At+B)} .
$$
Put $C=H/(z+1)$. Since $1>n-x=H/v>C$, $0<C<1$. In the earlier parameterization C is a small rational. Here
$$
 k=2AC=\frac{2g B^2}{2At+B}\in\mathbb Z,\qquad
 1\le k<2A,\qquad B\mid2Ak. \tag{1}
$$
Indeed $(t,U)=1$ by $(s,t)=1$, so t is prime to $2At+B$. Integrality of m forces $2At+B$ to divide $g(2At-B)(At+B)$. Twice that product is congruent to $-2g B^2$ modulo $2At+B$, proving integrality even at 2. Reducing $2g B^2=k(2At+B)$ modulo B gives the final claim. In particular $B/\gcd(B,2A)<2A$.

## Enumerating without a dependence on the root scale

For fixed $D,A,B,k$, $n=k t(2At+B)/(2B^2)$. Hence all allowed t lie in $[T,2T]$ with T the least one, if any. The distinct reduced fractions $s/t$ are within $U/(\sqrt V T^2)$ below $\sqrt V$, and are spaced by at least $1/(4T^2)$. Thus there are at most $1+4\sqrt D B^2/A$ possibilities. Each determines g by (1) and then M.

For $L=\sqrt{Y/D}$ sum over $A,B\le L$. The number of k is at most $2A\gcd(B,2A)/B$. Since $\gcd(B,2A)\le 2\gcd(B,A)$, the count per D is
$$
 \ll\sum_{A,B\le L}\gcd(A,B)(A/B+\sqrt D B)
 \ll L^2\log^2(2L)+\sqrt D L^3\log(2L).
$$
For the first sum use $\gcd(A,B)\le\sum_{d\mid A,B}d$ and harmonic summation after dividing both variables by d. For the second use $\sum_{A,B\le L}\gcd(A,B)\le L^2\sum_{d\le L}1/d$. Summing in $D\le Y$ gives the claimed bound since $\log(2Y)\ll\sqrt Y$.

Thus even allowing the field to vary, $Y=N^{o(1)}$ permits only $N^{o(1)}$ such local states per dyadic interval. This does not sum to a finite count across unbounded root scales, does not control prefix multiplicities, and does not constrain arbitrary distinct-class transitions.
