SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R93-X | A cusp congruence for moving square classes of the actual remainders

**Original problem, arithmetic only.** The square condition in [R92-X](../../round92/r92-X/report.md) is replaced here by equality in the group of positive rational square classes. Thus the common class can be nonsquare and can be unrelated from window to window. The growth threshold is higher; neither theorem subsumes the other. There is no low-height parametrization or numerator hypothesis.

For $\theta>1$ put
$$
 h(\theta)=1/(\theta-1)-1,\qquad D(\theta)=2+2\theta-2\theta^2 .
$$
Define $\theta_2,\theta_3$ by the respective zeros
$$
 2h+D=0,\qquad 5h+4+2\theta(D-1)=0,
$$
with $\theta_2\in(1.7548,1.7549)$ and $\theta_3\in(1.7492,1.7493)$. The functions are strictly decreasing on these intervals.

**Theorem.** In a hypothetical infinite rational square-greedy orbit put
$$
 \lambda=\liminf_i\frac{\log n_{i+1}}{\log n_i}.
$$
If $\lambda>\theta_2$ then only finitely many pairs of consecutive remainders agree in square class. If $\lambda>\theta_3$ then only finitely many **triples** of consecutive remainders agree in square class. In particular the latter holds for $\lambda\ge7/4$. Equivalently, in these respective regimes every sufficiently late window of length two or three has a class change. The assertion counts pre-root states, not roots that are square integers.

The proof concerns the original strict ordinary suffix reached after a late skip, as in [R80-X §1](../../round80/r80-X/report.md). It gives no reason yet that arbitrary orbits must enter one of these growth regimes or exhibit those repetitions.

## 1. The integer and the cusp

Write four successive roots $n,m,z,w$, and $A/B$ for the reduced pre-n remainder. Use **raw**, unreduced numerators
$$
 A,\quad C=A n^2-B,\quad U=Cm^2-Bn^2,\quad V=Uz^2-Bn^2m^2 .
$$
The corresponding denominators are B times the accumulated squared roots. Since $(A,C)=1$, agreement of the first two classes is exactly
$$ A=a^2,\qquad C=b^2,\qquad (a,b)=1 $$
for positive integers a,b. For three equal classes we have in addition $U=c^2$ with integral $c>0$, without any coprimality condition on c. There is no square requirement on B or V.

For a pair of equal classes define
$$ k=a n^2-bm,\qquad L=b^2-2ak.$$
The identity
$$ U=k^2+n^2 L \tag{1}$$
is obtained by expansion. In particular $L=0$ is the exact halving edge of [R20-X](../../round20/r20-X/report.md): the gap root $H=\sqrt{n^2-B/A}=b/a$ satisfies $m=n^2/H-H/2$. A rational H satisfying $H^2+2mH-2n^2=0$ is a positive even integer. The next gap root is $H/2$, by the exact inverse after subtraction $n^4/H^2-n^2$. Thus the next two classes agree too, including the one past the original pair.

For three equal classes put
$$ k'=b m^2-cz,\qquad L'=c^2-2bk',\qquad
 G=\frac{4a^2 L'+L^2}{b},\qquad T=\frac{G^2-L^3}{a} . \tag{2}$$
**Both G and T are integers.** Indeed, modulo b,
$$ L'\equiv c^2\equiv-a^2n^4,\qquad L\equiv-2a^2n^2.$$
This gives the first division; modulo a one has $L\equiv b^2$ and $G\equiv b^3$ by coprimality, giving the second. The term $L^2$ must not be discarded even when it is much smaller than $4a^2L'$.

**Rigidity of zero.** If $T=0$ then $G^2=L^3$, so either $L=0$ or $L=x^2,G=\pm x^3$ with $x>0$, $(a,x)=1$. In the latter case
$$
 4a^2 L'=x^3(\pm b-x),\qquad a^2\mid\pm b-x .                         \tag{3}
$$
In particular if $x<b$ then $a^2\le b+x<2b$. This extra lifted congruence is what prevents a small value of T from being absorbed by exact coincidences.

## 2. Growth estimates

We may work with a fixed lower growth exponent $\theta\in(1.7492,1.76)$ below $\lambda$, chosen above the threshold in use. Thus $m\ge n^\theta$, $z\ge m^\theta$, $w\ge z^\theta$ eventually. Write $h=h(\theta), D=D(\theta)$. Since B divides a fixed initial denominator times the product of earlier squared roots, backward geometric summation gives $a\le n^{h+o(1)}$ at a square-class pair: $A/B\asymp n^{-2}$. Even when the common class is not the trivial one this controls the *integer* a.

The cells at n,m give
$$
 b\asymp a n^2/m,\qquad m\ll a n^2 .
$$
Indeed $b^2=B n^2 R_{\rm after\ n}$, and $B\asymp a^2n^2$. Similarly $U\asymp b^2m^4/z^2$. For k, the exact identity $(an^2)^2=b^2(m^2+n^2)-U$ gives
$$
 |k|\ll \frac{b^2 n^2+U}{bm}\ll b n^2/m .
$$
For the last bound $U/b^2=m^2-1/R_{\rm after\ n}<2m$ by the m cell, but m could exceed $n^2$. Instead use $U/b^2\ll m^{4-2\theta}\ll n^2$ by $m\ll a n^2\le n^{2+h+o(1)}$ and $(2+h)(4-2\theta)<2$. Thus from (1)
$$
 |L|\ll a^2\left(\frac{n^2 m^2}{z^2}+\frac{n^6}{m^4}\right)
 \ll a^2 n^D .                                                        \tag{4}
$$
Here $D>6-4\theta$ for $\theta<2$. Also $|L|/b^2\ll m^{4-2\theta}/n^2+n^2/m^2=o(1)$. At a triple the same argument gives $|L'|\ll b^2 m^D$. This step is allowed even if the second fraction was not reduced, since $b\ll a n^2/m\le m^{(h+2)/\theta-1+o(1)}=m^{h+o(1)}$, and $c$ is a positive integer. There is no assumption that the raw fractions remain reduced.

## 3. Nonzero terms have a cost

For $\theta>\theta_2$ the integer L tends to zero by (4), forcing exact halving. Thus any sufficiently late pair of equal classes would give another pair one step later. Infinite iteration is impossible for positive even integer gaps that halve at every step.

For $\theta>\theta_3$ we bound $|T|\le G^2/a+|L|^3/a$ before invoking (3). By (4),
$$
 \frac{|L|^3}{a}\ll a^5n^{3D},\qquad
 \frac{G^2}{a}\ll a^5\left(n^4 m^{2D-2}
                +n^4 m^{10-8\theta}+n^{20}m^{-14}\right).             \tag{5}
$$
For the first term in the G bound use $L'\ll b^2m^D$, and for the other two retain both unrounded terms of (4) in $L^4/(ab^2)$ with $z\ge m^\theta$. The respective log exponents with base n, up to $o(1)$, are bounded by
$$
 5h+3D,\qquad 5h+4+2\theta(D-1),\qquad
 5h+4+\theta(10-8\theta),\qquad 5h+20-14\theta .
$$
The second is negative by the choice of $\theta$, and the others are already negative at $1.7492$ and decreasing. Hence $T=0$ eventually. If $L\ne0$ then (4) gives $x<b$, so (3) gives $a^2<2b$, hence $a\ll n^{2-\theta}$. Substituting this stronger estimate into (4) gives $|L|\ll n^{4-2\theta+D}=o(1)$, impossible. Therefore every sufficiently late triple has an exact first halving.

One must still justify iteration for a **triple**, since a single halving initially supplies only equality of two classes. Its successor has gap $H/2$, an integer $h_1$. In particular the following edge has the same class on both sides. If that edge is not itself an exact halving, one needs the additional argument in §4; the overlap of the first triple alone would not suffice.

## 4. The reset after even one halving

After any late exact halving the pre-m remainder equals $1/(m^2-h_1^2)$ with $h_1$ integral. It therefore has **reduced numerator one**, and its class agrees with that of the next remainder since its gap root is rational. Restart §2 there with $a=1$. Now the integer of (4) has magnitude $\ll m^D=o(1)$ already for every fixed $\theta$ in our chosen range. Hence this edge is itself an exact halving. The same reset applies indefinitely, a contradiction.

In fact for this last step only a lower growth exponent above $(1+\sqrt5)/2$ is needed: at a pair with $a=1$, $m\ll n^2$, so $m^{4-2\theta}=o(n^2)$ and $D<0$ in (4) for $\theta$ just above that value. Thus if $\lambda>(1+\sqrt5)/2$, there are only finitely many exact halvings and only finitely many same-class pairs starting with numerator one. This uses the lower growth at the *following* step as well.

## 5. Check and limit

Run **python3 -B verify.py** here. The script scans actual rational words of several classes, including cases with nontrivial raw cancellation; it also brackets both thresholds by exact rational tests. This is a finite sanity check, not a claim that late growth is always large. The theorem does not exclude arbitrarily many different square classes on a general orbit, or even returns to the same class with intervening changes.

## 6. Sharper halving threshold and a sharp local control for pairs

**Halving.** In fact $\lambda>8/5$ suffices to exclude infinitely many exact halvings. After one such edge write $H=2h_1$ as in §4. The ordinary cell implies $n>2h_1^2$, so $m=n^2/(2h_1)-h_1>2h_1^3-h_1\ge h_1^3$. The next root is comparable to $m^2/h_1$, hence $m^{5/3}\ll z\ll m^2$. At the m cut the reduced numerator is one. For any fixed $\theta\in(8/5,\min(\lambda,1.7))$, use the two terms in (4) there, not the final common bound. The needed estimate $z^{4-2\theta}\ll m^2$ follows from $z\ll m^2$. Thus the integer there has absolute value
$$ \ll m^2 z^{2-2\theta}+m^6/z^4
       \ll m^{2+(5/3)(2-2\theta)}+m^{-2/3}=o(1). $$
This forces the next exact halving, and the same argument repeats.

**Pair threshold: genuine local sharpness.** Set $\theta=\theta_2$, $h=h(\theta)$, $v=h+2-\theta$. Thus $0<h<v<1$, $h=\theta^2-\theta-1$, $2v-h<1$. For large j choose
$$
 r=2^j,\qquad b=2r^2+1,\qquad a=2^{\lfloor(2j+1)h/v\rfloor}.
$$
Let $X=b^{1/v}$. Take any integer $n\in[X,2X]$ with $an\equiv r\bmod b$, possible since $(a,b)=1$ and $b=o(X)$. Put
$$
 B=a^2n^2-b^2,\qquad
 m=\frac{2a^2n^2-b^2+1}{2ab},\qquad R=a^2/B .
$$
Here $2a\mid b^2-1$, and b divides the numerator by the construction of n, so m is integral. The logarithmic powers of a,b relative to n tend to h,v. In particular $(b/a)^2=o(n)$ so this is an actual ordinary n cell, with reduced fraction R. Also $b^2=o(an)$ puts B strictly between consecutive squares: the common class is genuinely nonsquare.

By construction $L=1$, $k=(b^2-1)/(2a)=o(n)$, $m\sim an^2/b$, and $U=n^2+k^2\sim n^2$. Thus $0<m^2-Bn^2/b^2=U/b^2=o(m)$, so m is the actual next strict choice. Its successor $z\sim anm$ exists. We obtain
$$
 \frac{\log m}{\log n}\longrightarrow\theta,\qquad
 \frac{\log z}{\log m}\longrightarrow\theta,\qquad
 \frac{\log B}{\log n}\longrightarrow 2(h+1)=\frac2{\theta-1}.
$$
This realizes the exponent boundary for **local** pair exclusion, including the incoming denominator budget and the following jump. The starts vary with j and no common rational history is claimed.
