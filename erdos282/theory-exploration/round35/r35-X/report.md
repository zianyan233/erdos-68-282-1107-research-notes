SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R35-X | Small rational slopes at the linear end of the square defect

Work with the original greedy square subtraction, with first root $n\in[X,2X)$, reduced start $R=a/b$ and $B=an^2-b>0$. Put
$$ B/n=U/V,\quad (U,V)=1,\qquad
 S=R-1/n^2,\quad m=\lceil S^{-1/2}\rceil,\qquad W=S-1/m^2.$$
Write $\operatorname{num}(0)=0$. There is **no square-class restriction**.

**Claim.** Let $\epsilon=1/1000$. Among all such starts with $a,U,V\le X^\epsilon$, only
$$ O(X^{.992+o(1)}) $$
have $\operatorname{num}(W)\le X$, including all second-step terminations. This is a count of distinct starts, so also bounds the number of first roots supporting even one exception. More generally replace X in the numerator cap by $X^{3/2-\tau}$ for any fixed $\tau\ge .10$.

For fixed positive coprime U,V and fixed a with $(a,U)=1$ and $U<2aV$, the exponent of $\operatorname{num}(W)$ relative to X tends to $3/2$ in density among admissible k below. Indeed $m\asymp X^{3/2}$ and $L=O(m)$ for fixed coefficients, and the same proof with any fixed $0<\tau<.10$ gives a power saving by decreasing the arc exponent. For example this includes $a=U=V=1$, i.e. $1/[n(n-1)]$. The family is different from the small absolute defects of [R34](../../round34/r34-X/report.md). Neither count proves nontermination or a distribution law along one orbit.

## 1. Exact reduction

Write $n=Vk$, $A=aV^2$, $z=Ak-U$, so $b=kz$ and $S=U/(n^2z)$. Reduction gives $(a,kU)=1$, whence $(A,U)=1$. The first root requires $Uk<a(2n-1)$, automatic eventually for fixed $U<2aV$. Put $x=S^{-1/2}$, $S=a_1/b_1$ reduced, $L=a_1m^2-b_1$, $u=(k,m)$ and $v=(z,m)$. Then
$$ L=\operatorname{num}(W)(L,m^4)\le\operatorname{num}(W)(Vuv)^4 .$$
Indeed $(L,a_1)=1$, and multiplying $b_1m^2$ by $a_1$ gives $Lm^2+b_1^2$; also $b_1^2\equiv a_1^2m^4\bmod L$. Thus $(L,b_1m^2)=(L,b_1^2)=(L,m^4)$. For positive L this divides $(n^4z^2,m^4)$, which divides $(Vuv)^4$ prime by prime. The bound for zero L is immediate.

Set $\sigma=.01$. Since $z\asymp aVX$, we have
$X^{1.5-\epsilon/2}\ll x=n\sqrt{z/U}\ll X^{1.5+\epsilon}$.
If $u,v<X^\sigma$, the numerator cap implies
$$0\le m-x=L/[a_1(m+x)]\ll X^{-\tau+8\sigma+4.5\epsilon}\ll X^{-\sigma}.$$
Count such k by the distance of x to an integer.

Otherwise choose $d=u$ or $d=v$ at least $X^\sigma$. Then $\|x/d\|<1/d$ since $d\mid m$. Forget the exact gcd, only counting necessary arc tests. For $k=dj$ and $z=dj$ respectively the phases are
$$
 Vj\sqrt{(Adj-U)/U},\qquad
 (dj+U)\sqrt{j/d}/(aV\sqrt U).
$$
In the second case retain $dj\equiv-U\bmod A$.

## 2. Uniform short-arc bound

On an interval of length $O(T)$ let the phase f satisfy
$$ |f^{(4)}|\asymp F/T^4,\qquad T\gg X^{.496},\quad
 X^{.495}\ll F\ll X^{1.502}.$$
The count of integer arguments with $\|f\|\ll X^{-\sigma}$ is $O(TX^{-\sigma})$, even on a short subinterval. Here the derivative is continuous and nonzero. We give details so the uniformity in changing coefficients and progression lengths is explicit.

As in [R34 §2](../../round34/r34-X/report.md), expand the normalized squared geometric sum of length $\lfloor cX^\sigma\rfloor$ with c small. Its value on the target is bounded below by a positive constant. It suffices to bound each frequency sum for $1\le h\le X^\sigma$ by $O(TX^{-\sigma})$. Write $G=hF,\ H=\lfloor TG^{-1/4}\rfloor$; $H\gg X^{.118}$ and $H\le T$ for large X.

For any phase w on a subinterval, denote its absolute exponential sum divided by T by $M(w)$. Averaging H translates of the zero-extended summands and applying Cauchy on the enlarged support gives
$$ M(w)^2\ll H^{-1}+H^{-1}\sum_{1\le r<H}M(\Delta_r w), $$
where each difference is taken on the intersection interval. Squaring and applying the same estimate again gives
$$ M(hf)^4\ll H^{-1}+H^{-2}\sum_{1\le r,s<H} M(\Delta_s\Delta_r hf).$$
The second derivative of this last phase has magnitude comparable to $\lambda=rsG/T^4$ by double integration with constant sign. The elementary second derivative bound is
$M\ll\sqrt\lambda+1/(T\sqrt\lambda)$. To see this for small $\lambda$, the monotone first derivative traverses $O(1+T\lambda)$ unit strips. In each remove the region within $\sqrt\lambda$ of either edge, costing $O(1+1/\sqrt\lambda)$ points by the lower derivative-change bound. On the remaining interval consecutive phase increments modulo one are monotone within $[\sqrt\lambda,1-\sqrt\lambda]$ by integration, apart from endpoints. Telescoping the exponentials with multiplier $1/(1-e^{2\pi i t})$ costs $O(1/\sqrt\lambda)$ by its supremum and total variation there. For larger $\lambda$ use the trivial estimate.

Averaging $\sqrt{rs}$ and $1/\sqrt{rs}$ thus gives
$$ M(hf)^4\ll H^{-1}+H\sqrt G/T^2+T/(H\sqrt G)
 \ll G^{1/4}/T+G^{-1/4}\ll X^{-.118}. $$
This proves the needed estimate with room to spare.

## 3. Counting all blocks

For the small-gcd arc use $T=X/V$ and free variable k. For either large-gcd test split $d\asymp D,\ j\asymp J$ dyadically. Freeze the variable with smaller scale. In the second test either the fixed variable is a unit modulo A or the congruence is impossible. Use the progression in the free variable, with step $l=A$ there and $l=1$ in the first test. The interval in progression coordinates has length $O(T)$ with
$$ T=\max(D,J)/l,\qquad
 DJ\asymp X/V\ \text{or}\ aVX,\quad \text{respectively}.$$
Thus $T\gg X^{.496}$; imposing $n\in[X,2X)$ only shortens the interval. We discard auxiliary restrictions such as coprimality before applying the estimate. On nonempty blocks the phase scale F is comparable to $X\sqrt{aVX/U}/D$ (omit D for the small-gcd arc), within the asserted bounds since $D\ll X^{1+2\epsilon}$.

In the free positive variable y the phase is a positive multiple of $y^\gamma$ times $(1-C/y)^{1/2}$ or $1+C/y$ with $\gamma=1/2$ or $3/2$, $C/y\ll X^{-1+\epsilon}$. The small-gcd case uses $k^{3/2}(1-U/(Ak))^{1/2}$. After four derivatives the leading coefficient is the nonzero falling factorial of $\gamma$ with relative error $O(C/y)$ by the product rule. Passing to progression coordinates multiplies by $l^4$. This verifies the fourth derivative hypothesis without needing long actual intersections.

Summed over frozen variables a block costs $O(DJ X^{-\sigma}/l)=O((X/V)X^{-\sigma})$. There are $O(\log^2 X)$ blocks. Sum over a,U and use the harmonic sum in V to get $X^{1+2\epsilon-\sigma+o(1)}$, as claimed. For the fixed-coefficient density statement take $\epsilon=0$ in the estimates with fixed implicit constants and $\sigma=\min(.01,\tau/10)$; there are $\asymp X$ choices of k coprime to a.

[Direct arithmetic](linear.py) · [independent audit](../r35-redteam/audit_x.py)
