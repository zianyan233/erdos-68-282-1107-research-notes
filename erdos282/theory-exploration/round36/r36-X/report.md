SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R36-X | Two-step growth on the full box, uniformly in the initial numerator

For the original square greedy iteration take **any** positive integer a, including one varying arbitrarily with X. Count distinct reduced rationals $R=a/b$ whose first root $n=\lceil R^{-1/2}\rceil$ lies in $[X,2X)$. There are $\asymp\varphi(a)X^2$ of them, since each n has a denominator interval of exactly $a(2n-1)$ consecutive integers. No defect, congruence or square-class condition is imposed.

**Result.** For fixed $0<\sigma\le1/250$, outside
$$
 O_\sigma\big(\varphi(a)X^{2-\sigma+o(1)}\big) \tag{1}
$$
starts, both of the first two subtractions leave positive remainders. Write $m,n_2$ for the second and third roots and $W=a_2/b_2$ for the reduced remainder after the second subtraction. Then
$$
 X^{3/2}\ll m\ll X^{3/2+\sigma/2},\qquad
 X^{9/4}\ll n_2\ll X^{9/4+5\sigma/4},\qquad
 aX^{5/2-14\sigma}\ll a_2\ll aX^{5/2}.
$$
In particular, for **every fixed** $\tau>0$ the count with $a_2\le a X^{5/2-\tau}$, including termination within two steps, has a power saving (take $\sigma=\min(1/250,\tau/16)$). At $\sigma=1/250$ even $a_2/(a n_2)\gg X^{.189}$. Equivalently the exponents of $n_2,a_2/a,b_2/a$ relative to X tend in density to $9/4,5/2,7$ respectively, uniformly in a. For the last exponent use $(n_2-1)^2< b_2/a_2\le n_2^2$. This covers all defects in aggregate, not uniformly within a prescribed sparse subfamily such as [R35](../../round35/r35-X/report.md).

## 1. A common set of sufficient tests

Set $B=an^2-b$ so $0\le B<a(2n-1)$, $(a,B)=1$. The count (1) includes $B<a X^{1-\sigma}$ and $(B,n)>X^\sigma$. Indeed in an interval of length J, integers divisible by a given d (with $(d,a)=1$) and relatively prime to a are counted by
$$ J\varphi(a)/(da)+O(2^{\omega(a)}) $$
by inclusion-exclusion. If $(d,a)>1$ there are no admissible multiples. For the second exclusion sum over divisors $d\mid n$ larger than $X^\sigma$. Use the elementary divisor bound and $2^{\omega(a)}/\varphi(a)=O(1)$ uniformly. Thereafter write
$$ S=R-1/n^2=a_1/b_1,\qquad x=S^{-1/2}=n\sqrt{b/B},\quad m=\lceil x\rceil,\quad u=(n,m),\quad v=(b,m). $$
Here $a_1=B/(B,n^4)\gg a X^{1-5\sigma}$, since $(a,B)=1$ and $(B,n^4)\le(B,n)^4$. The claimed size of m follows. We prove that the remaining failures of
$$ m-x\ge X^{-\sigma},\qquad u,v<X^\sigma \tag{2}$$
cost at most (1).

Indeed, assuming (2), $L=a_1m^2-b_1=a_1(m+x)(m-x)>0$ and
$$ L=a_2(L,m^4)\le a_2(uv)^4 . $$
As in R35, $(L,m^4)=(L,b_1^2)$ divides $(m^4,n^4b^2)$, itself dividing $u^4v^4$ by valuations. Thus $a_2\gg a X^{5/2-14\sigma}$. For the upper bound use $a_1\le B$ and $L\le 2Bm\ll n\sqrt{bB}\ll a X^{5/2}$, **not** the product of the separate worst cases for m and B. Finally
$$ W^{-1/2}=xm/\sqrt{(m+x)(m-x)}\asymp m^{3/2}/\sqrt{m-x} $$
gives the bounds for $n_2$.

## 2. Small and moderate a: rotating B, not n

First let $a\le X^{.55}$. It suffices to count $O(a X^{2-\sigma+o(1)})$ by the divisor bound for $a/\varphi(a)$. Fix n; split $B\asymp Y$ dyadically with $aX^{1-\sigma}\ll Y\ll aX$. For the first failure in (2) test $\|x\|\le X^{-\sigma}$. For $u\ge X^\sigma$ and every possible divisor $u\mid n$ use $\|x/u\|<1/u$. For $X^\sigma\le v\le a X^{.78}$ use $\|x/v\|<1/v$ on $B\equiv an^2\bmod v$. These are necessary tests, valid also when $W=0$.

In the three cases write the phase as $x/d$, with d equal to $1,u,v$ respectively, and the progression step l equal to $1,1,v$. Drop all other restrictions on B except the interval and progression. In progression coordinates the length is $O(T)$ and the fourth derivative has size $\asymp F/T^4$ for
$$ T=Y/l,\qquad F=X^2\sqrt{a/Y}/d .$$
Indeed $x/d=(n^2\sqrt a/d)B^{-1/2}(1-B/(an^2))^{1/2}$ differs from its leading power by a relative $O(1/X)$ also after four derivatives, by the product rule.

Here we use the **proof**, not the absolute ranges, of [R35 §2](../../round35/r35-X/report.md). At frequency $1\le h\le X^\sigma$ set $G=hF$. The fourth power of the absolute exponential sum normalized by T is $O(G^{1/4}/T+G^{-1/4})$, by two differences of length $\lfloor T G^{-1/4}\rfloor$ and the second derivative estimate. The only scale requirements are that $G\gg1$ and $T G^{-1/4}\gg1$. In this application
$$ G\gg X^{.17},\qquad G^{1/4}/T\ll X^{-.04+11\sigma/8}.$$
For the latter use $G\ll X^{1.5+1.5\sigma}/d$ and $l/d^{1/4}\le(aX^{.78})^{3/4}$. Both fourth-power savings exceed $4\sigma$ in exponent. Expanding the normalized squared geometric sum of length $\asymp X^\sigma$ with sufficiently small constant as in R35 now bounds each arc count by $O(T X^{-\sigma})$. Summing over divisors u and harmonically over v, then over Y and n, proves (1) in these ranges.

### Large v in the same range of a

For $v\asymp D$ with $D\gg aX^{.78}$ reverse the order and fix B. Write $t=m/v,\ j=b/v$. Then
$$ t\ll X^{1.5+\sigma/2}/D,\quad j\asymp aX^2/D,\quad
 0\le\sqrt{aB}\,t-j\ll aX/D $$
by $b\le\sqrt{aB}\,x=\sqrt{b(b+B)}<b+B$ and rounding. For each t this gives $O(1+aX/D)$ values of j. Recover n by $an^2\equiv B\bmod j$. Here $(a,j)=1$ and $(j,B)\le(n,B)^2\le X^{2\sigma}$. A quadratic congruence has at most $4^{\omega(j)}\sqrt{(j,B)}$ roots: at a prime power remove the common even valuation before solving for a unit square root (at most two for odd primes and four at 2), or count roots of zero. Each class costs $O(1+D/(aX))$ copies, including when $j<X$.

Thus per B and block the count is
$$ \ll X^{1.5+1.5\sigma+o(1)}D^{-1}(1+aX/D)(1+D/(aX))
 \ll X^{.94+1.5\sigma+o(1)}.$$
This suffices on summing over $B\ll aX$. At fixed B,t,j,n the original start is unique; we do not multiply by the number of candidate v.

## 3. Large a: count in the denominator intervals directly

Let $a>X^{.55}$. At fixed n and $m\asymp M$ ($X^{1.5}\ll M\ll X^{1.5+\sigma/2}$), invert the continuous root:
$$ b=\frac{an^2 x^2}{x^2+n^2} . $$
The interval of b for $m-1<x\le m$ has length $O(a X^4/M^3)$ by differentiation; imposing $m-x<X^{-\sigma}$ saves a further factor $X^{-\sigma}$ in length. Use the inclusion-exclusion count of §1. For u large sum over $d\mid n,\ d\ge X^\sigma$, retaining only $d\mid m$ (there are $O(M/d)$ such m). For v large sum over $d\mid m,\ d\ge X^\sigma$ and impose $d\mid b$, saving $1/d$ in the interval main term. In each case the main terms for this block total at most
$$ \varphi(a) X^{4-\sigma+o(1)}/M^2\ll\varphi(a)X^{1-\sigma+o(1)} . $$
The endpoint errors total $O(M X^{o(1)}2^{\omega(a)})$. Uniformly for $a>X^{.55}$,
$2^{\omega(a)}/\varphi(a)\ll a^{-.98}\ll X^{-.539}$ by the divisor bound. Hence even these errors fit inside $\varphi(a) X^{1-\sigma+o(1)}$ per n per block. This finishes (1), without any growth limit on a.

**Boundary.** No independence of successive remainders follows. In particular the density conclusion for a box cannot be applied recursively to its sparse image. A first root with a very large third numerator can still belong to a terminating expansion. The missing step is control after many more subtractions or a structural exclusion of eventual exact cancellation.

[Box sweep](box.py) · [internal review](../r36-redteam/audit_x.py)
