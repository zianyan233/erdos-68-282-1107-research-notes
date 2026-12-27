SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R109-X | Failed non-halving reset

I tried to force a three-root cycle by taking a polynomial square gap that permits the first exact halving but then has a **negative division remainder**, so the next polynomial ceiling goes in the required direction rather than terminating. Here is the short reason for dropping this route. No general greedy orbit is excluded.

Write $H=1/\sqrt R$, $s=x^2+1$, $w=s^2$, $\deg P=6$. Try
$$H_1^2=s^2(P^2-w),\quad n_1=sP,\quad n_2=V=P^2-w/2.$$
On the large positive branch take $P$ with positive leading coefficient sufficiently large to satisfy the first cell. Then $H_2^2=V^2-w^2/4$. Let $2V^2\equiv\rho<0\bmod w$ with constant rational remainder. Set
$$K=2V^2-w^2/4-\rho,\quad n_3=K/w,\quad D=(w^2/4+\rho)^2-4\rho V^2.$$
Then $H_3^2=(K^2-D)/w^2$. These prospective roots have degrees $8,12,20$. The negative remainder gives a strict positive third gap of order $x^{-4}$ in $n_3-H_3$, producing exactly the desired next order $H_4\asymp x^{32}$. But a quartic polynomial restart requires
$$H_4^2=K^2(K^2-D)/(w^2D)$$
to be polynomial, hence $D\mid K^4$, which fails.

Indeed $P(i)=a(1\pm i)$ for rational nonzero a because $2P(i)^4=\rho<0$, giving $\rho=-8a^4$. The identity
$$D+2\rho K=(s^4-4\rho)(s^4+4\rho)/16$$
shows that all roots of D would be on $A=s^4+32a^4$ or $B=s^4-32a^4$.

* A is irreducible over the rationals: the intermediate quartic in s is irreducible by scaling to $X^4+2$, and the norm of $s-1$ in that quartic field is $1+2(2a)^4$, not a rational square. For the last fact, a primitive solution $z^2=x^4+2y^4$ with $xy\ne0$ has x,z odd and y even by reduction modulo 8. The coprime halves of $z\pm x^2$ have product $8(y/2)^4$, so $x^2=u^4-8v^4$ (reverse order impossible modulo 8). The coprime halves of $u^2\pm x$ then have product $2v^4$, so $u^2=r^4+2t^4$ with $0<u<z$, a descent. On A, $K=0$ forces $P=0$ or $P=\pm s$, impossible since each tested polynomial has degree at most six.
* B is simple and either irreducible or two quartics by the same tower with $X^4-2$; $32a^4=1$ is impossible. At any root of D its multiplicity is at most four: if greater than one, K has simple order by the displayed identity, and $D\mid K^4$. As $\deg D=24$, every factor of B occurs at least twice. On B we get $V=0$, so $V=BQ$ where Q has degree four. Now $D/B^2=1/16-4\rho Q^2$ is either proportional to B or to a square of one quartic. The latter is impossible by factoring over the complex numbers. The former forces $Q^2$ affine in $s^4$, hence Q proportional to $s^2$ by the same constant-difference argument, contradicting $P(i)\ne0$.

As a consistency check transfer.cpp tests $P=a(1+(3x+x^3)/2)+wQ_0$ with quadratic $Q_0$ over small fields. Negating x accounts for the other sign. Compiling with c++ -std=c++17 -O3 transfer.cpp -o orbit and running ./orbit for primes 7, 11, 13 gave zero viable transfers among 1764, 12100, 24336 respectively. This computation is not the reason the route fails; the divisibility obstruction is.
