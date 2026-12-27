SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R77-X | Exact cost of the terminal 3/2 row and exclusion after a squarefree cut

Let $n,m,N$ be three ordinary square roots, $n\ge5$, with strict first two choices and equality at N. Write R for their sum of inverse squares, $B=\operatorname{den}(R)$ and $b=\max\{t:t^2\mid B\}$. At a strict step define $x=1/\sqrt R$, $H=\sqrt{n^2-x^2}$, $w=(n+x)/H$, using primes for the next step.

Consider the exact row $w'=w^{3/2}$ with H rational. This is the only possible terminal row when the two strict states have the same square class and the lifts are light as specified in [R72 §§2–3](../../round72/r72-X/report.md): the final $H'$ is then irrational, while the other three rows give rational $H'$. Our results on the exact row itself do **not** assume light lifts.

* $b^3\ge4n^2$ and $b\gg n^{3/4}$. In particular **no ordinary four-term word with squarefree entry denominator can end with this row**. For any preceding ordinary root, the preceding denominator's square-part root is $\gg n^{1/12}$ and strictly greater than one.
* $N\ll B^{9/8}$, sharp in exponent.
* The number of distinct R on this row with $B\le Q$ is $\Theta(Q^{1/4})$ across all heights. The lower bounds are for the row, not a claim that every example has light lifts.

## 1. Parameterization

Put $z=w+1/w=2n/H$, $C=H/(z+1)$. Since $x'=nx/H$, direct substitution of $w'=w^{3/2}$ gives
$$ n=Cz(z+1)/2,\quad m=Cz(z+2)(z-1)/4,\quad N/m=x'/H'=(z+1)\sqrt{z-2}/2.$$
In particular $\sqrt{z-2}=p/r$ is positive rational in lowest terms. The first gap is
$$ n-x=C\,\frac{z+1}{z}\frac{2}{1+\sqrt{1-4/z^2}}, $$
so $C<1$, $n<z^2/2$ and $z>\sqrt{10}$, whence $p>r$. Write $Z=p^2+2r^2$ and $J=Z+r^2$. The ratios give
$$ m/n=\frac{(Z+2r^2)(Z-r^2)}{2r^2 J},\qquad N/n=\frac{p(Z+2r^2)(Z-r^2)}{4r^5}. $$
Since $(Z,r)=1$, $r^5\mid n$. Also $(J,(Z+2r^2)(Z-r^2))\mid2$, so $J\mid n$ by the first formula. Thus for a positive integer l (not necessarily primitive),
$$ n=l r^5 J/4,\quad m=l r^3(Z+2r^2)(Z-r^2)/8,\quad N=l p J(Z+2r^2)(Z-r^2)/16,\qquad C=l r^9/(2Z)<1 . \tag{1} $$
Conversely require integrality, $n\ge5$, $z>\sqrt{10}$ and the displayed first gap below one. Summing gives
$$ R=\frac{16 Z^2}{Y^2(p^2+4r^2)},\quad Y=l r^5 J p,\quad n^2R=z^2/(z^2-4). $$
Also $m^2(R-1/n^2)=1+4/((z+1)^2(z-2))$. Hence the second gap is less than $2m/((z+1)^2(z-2))<C$, since $z(z+2)(z-1)<2(z+1)^2(z-2)$ for $z\ge3$. These are genuine ordinary steps; the expression for $N/m$ gives $w'=w^{3/2}$ by $w'-1/w'=2N/m$. H is rational.

## 2. Cost and a predecessor

Write $d=(l,Z)$, $\lambda=l/d$. Then $Y/(Y,4Z)\mid b$. In fact $(Y,4Z)\le4d$: away from 2, Z is coprime to $r J p$. If Z is odd there is no other issue. If even, p is even and r odd, $v_2(Z)=1$ and J is odd. Integrality of n forces $4\mid l$, so the factor 2 in Z is already in d. Therefore
$$ b\ge\lambda r^5 J p/4,\qquad B\gg \lambda^2 r^{10} p^8 . \tag{2} $$
For the latter, the odd part of $p^2+4r^2$ is also coprime to Z; when Z is even the full 2-part of $4Z$ is already charged in $4d$. From (1), $n\ll p^4/r^4$ and $N\ll p^9/r^9$, giving $b\gg n^{3/4}$ and $N\ll B^{9/8}$.

If $b^3<4n^2$, substitution gives
$$ \lambda r^5 p^3 J<16d^2. $$
Since $Z<3p^2$, $Z^2/J<3p^2$, this requires $p r^5<48$. Thus $r=1$. If p is even, $4\mid l$, so $\lambda\ge2$ and $d<Z$ since $l<2Z$. Since d contains the full 2-part of Z, $d\le Z/3$. If p is odd, $Z+2=p^2+4$ is odd and $Z-1=p^2+1$ has order one at 2, so integrality of m forces $4\mid l$, $\lambda\ge4$ and again $d\le Z/3$. Both cases would imply $p^3 J<(8/9)Z^2$, whereas $p^3(p^2+3)>(p^2+2)^2$ for $p\ge2$. Contradiction.

For any preceding ordinary root h, $h^3<4n^2$ by the ceiling gap (for $h\ge3$ use $(h-1)^{-2}-h^{-2}<4/h^3$, and smaller h are immediate). If the preceding denominator has square-part root $b_-$ then $b\mid\operatorname{lcm}(b_-,h)$ by subtracting $1/h^2$ and comparing orders. Thus $b_->1$ and $b_-\ge b/h\gg n^{1/12}$. This also applies to a four-step block between two squarefree-denominator cuts **if the four roots are ordinary for their own sum**: the sum's denominator then divides the LCM of the endpoints. It does not assert that all ordinary triples lie on this row.

## 3. Sharp count

Fix r and a dyadic interval $P\le p<2P$ with $p>r$. For $d\mid Z$, the number of l with $(l,Z)=d$ is at most a constant times
$$ \min\{P^2/(r^9d),\ \sqrt Q/(r^5 P^4)\} $$
by (1) and (2). For $d\le P$, the number of p is $O(P 2^{\omega(d)}/d)$: $p^2=-2r^2\bmod d$ with $(r,d)=1$, so each odd prime power allows at most two roots by simple lifting and $4\nmid Z$. For fixed d the sum over dyadic P is bounded by
$$ O\left(\frac{2^{\omega(d)}}{d}\sum_P\min\{P^3/(r^9d),\sqrt Q/(r^5P^3)\}\right)
 \ll\frac{2^{\omega(d)}Q^{1/4}}{d^{3/2} r^7} $$
by geometric summation around the balance. This is summable in d and r. For $d>P$ use $O(P^{1/4})$ divisors per p by the elementary divisor bound, and replace d by P in the minimum. Taking the geometric mean gives $O(Q^{1/4}P^{-1/4}/r^7)$, also summable.

For the lower count take $r=1$, $T\le p<2T$, $T^2/16\le l\le T^2/8$ with l a multiple of 16. For large T the first gap is below one by (1) and all roots are integral, giving $\gg T^3$ entries with $B\ll T^{12}$. They are distinct because R determines n, $n^2 R$ determines z and n then fixes l. Choose T a small constant times $Q^{1/12}$.

For sharp growth take $r=1,\ p=2\bmod6,\ l=2Z/3$. All three roots are integral: $3\mid Z$, $4\mid l$ and $4\mid p^2+4$. Here $C=1/3$, the first gap is below one, and $d=Z/3$. The exact denominator formula gives $B\asymp p^8$ and $N\asymp p^9$.

**Limit.** The squarefree exclusion does not control the unbounded prefix leading to a nonsquarefree denominator. The remaining strict triples include class changes and non-light lifts.
