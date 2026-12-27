SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R23-X | Full payment at a unit step forces a change or a larger numerator

This concerns equality in the elementary $k_i\mid d_i$ of [R22-X](../../round22/r22-X/report.md), not the entire subpower branch. The test uses the **actual reduced** fractions, without assuming a small historical lcm or a fixed square-class field. It includes split prime factors, for which last round's nonsquare argument is unavailable. Section 5 gives a sharp power loss during exact halvings, not just a prohibition on equality.

## 1. Local statement

Write $R_i=a_i/b_i$, $n_i=\lceil R_i^{-1/2}\rceil$ on a strict suffix, $h_i^2=n_i^2-1/R_i$, $d_i=\gcd(b_i,n_i^2)$ and $k_i=\operatorname{lcm}(b_i,n_i^2)/b_{i+1}$. Suppose
$$ a_{i-1}=a_i=a_{i+1}=1,\qquad [R_{i-1}]=[R_i],\qquad k_i=d_i . $$
Here brackets denote rational square class. Let $N=n_{i-1}$ and $m=n_i$. Then $h_i=g^2$ for an integer $g\ge1$.

* If $g>1$ is odd, then $[R_{i+2}]\ne[R_{i+1}]$. This conclusion also holds if $k_i=d_i$ is replaced by the weaker direct condition that $h_i$ is an odd integer square greater than one.
* If $g$ is even, the actual reduced numerator $a_{i+2}=g^4/4>1$.
* If $g=1$ and $m$ is sufficiently large, then $a_{i+3}\asymp m^2$.

Independently, an even integral gap $H=h_i$ with three consecutive unit numerators from $i$ forces $d_i/k_i\ge H/2$, with equality attained at arbitrarily large $H$.

In particular, in a sufficiently late block of **five** consecutive unit numerators in one square class, the second position has $d_i/k_i\ge4$; the same holds at every position with this much surrounding room. The result does not require switching fields to come from a fixed menu.

## 2. Unit identities

Let $h=h_{i-1}$. Since $h^2=N^2 R_i/R_{i-1}$ is a rational square and also an integer, $h$ is integral. The identity $1/R_i=N^4/h^2-N^2$ forces $N^2/h$ integral. More generally at a unit step with integer gap $H$ and root $r$, followed by another unit numerator, the next root is
$$ r'=r^2/H-\lfloor H/2\rfloor . $$
Indeed $x'=\sqrt{r^4/H^2-r^2}$ is below $Y=r^2/H-H/2$ by $H/(2w^2)$ where $w=(r+\sqrt{r^2-H^2})/H$. Strictness gives $H<w$ and hence the difference is less than $1/2$. Consequently
$$ (H')^2=\begin{cases} H^2/4 & H\ \mathrm{even},\\
 r'+(H^2-1)/4 & H\ \mathrm{odd}.
 \end{cases} \tag{1} $$

At the central unit step, $h_i^2=d_i k_i$ by the reduced formula, so under full payment $h_i=d_i$. Since $b_i=m^2-d_i^2$, taking the gcd with $m^2$ gives $\gcd(m^2,d_i^2)=d_i$. The left side is a square, hence $d_i=g^2$, $m=gt$ and $\gcd(t,g)=1$. If instead $h_i=g^2$ is assumed directly, $g\mid m$ still follows from $m^2/h_i$ integral; coprimality will only be used for the even case.

## 3. Odd square: the obstruction at distance $1/8$

For $g\ge3$ odd apply (1) at the central step:
$$ h_{i+1}^2=t^2+A^2,\qquad A=(g^2-1)/2 . $$
If $h$ was even then $h=2g^2$, $N>h^2/2$ by strictness, and $m>2g^6-g^2$. Thus $0<A^2<2t+1$ and this is not a square.

For odd $h$ put $C=(h^2-1)/4$. Equation (1) gives $m=g^4-C$ and $t=g^3-C/g$. Also $m>h^3/4-(h-1)/2\ge h^3/8$ for odd $h\ge1$, so $h<2g^{4/3}$ and $C<g^{8/3}$. The exact comparison is
$$ t^2+A^2-(t+g/8)^2=C/4+1/4-33g^2/64 . $$
The absolute value divided by $2t$ is less than $1/8$: for $g\ge5$ use
$$ \frac{\max(g^{8/3}/4+1/4,33g^2/64)}{2g^3(1-g^{-4/3})}<1/8 $$
(each normalized term decreases and the inequality holds at 5); for $g=3$, $h<9$ gives $C\le12$ and $t\ge23$. Therefore $h_{i+1}$ lies strictly within $1/8$ of $t+g/8$, which itself is at least $1/8$ from every integer. The integer $h_{i+1}^2$ cannot be a square. Since $h_{i+1}^2=n_{i+1}^2 R_{i+2}/R_{i+1}$, the class changes, regardless of whether the next numerator stays one. This proof uses both sides of the central cut; an isolated unit step would not give the estimate on $C$.

## 4. Even square and the final unit gap

If $g$ is even then (1) gives $y=n_{i+1}=t^2-g^2/2$ and $h_{i+1}=g^2/2$. Coprimality of $g,t$ gives $\gcd(y,g^2/2)=1$. Subtracting $1/y^2$ from $1/(y^2-g^4/4)$ therefore leaves numerator exactly $g^4/4$.

When $g=1$, (1) forces $h=2$ for large $m$. Hence $m=N^2/2-1$ is odd and the next roots are $m^2$ and $y=m^3-(m-1)/2$. At $y$ the defect is $D=m^3+(m-1)^2/4$ and $a_{i+3}=D/\gcd(D,y^4)$, as in [R20-X §4](../../round20/r20-X/report.md). To see the order directly, $4D=(m+1)(4m^2-3m+1)$ and $4(D-y)=m^2-1$. The quadratic factor has gcd with $y$ at most 16 by reduction at $1,-1$. Conversely $(m+1)/2$ divides both $D$ and $y$. Thus the numerator is of order $m^2$.

Finally, equal classes at the central step force $h_i$ integral, so $d_i/k_i=(h_i/k_i)^2$ is an integer square. Excluding equality gives the claimed factor four. This is a constant loss per interior step, **not** a power saving relative to $n_i$. Neither nonsquare gaps nor varying reduced numerators have been excluded.

## 5. Exact loss for repeated halvings, without the full-payment hypothesis

Suppose the integral gaps starting at $H=h_i$ undergo $r\ge1$ exact halvings with roots evolving by $m'=m^2/H-H/2$ (shift the gap too). For instance by (1) this holds through $r$ steps when $2^r\mid H$ and the corresponding numerators are one. Write $T=m/H=t/q$ reduced. Since $m^2/H$ is integral, $q^2\mid H$. Directly
$$
 d_i=\gcd(m^2,H^2)=(H/q)^2,\qquad k_i=q^2,\qquad d_i/k_i=H^2/q^4 .
$$
The normalized ratio after a halving is $2T^2-1$. Its denominator is $q^2/\gcd(2,q^2)$; if $q$ is even it stays even. Thus $q_r=q^{2^r}/\sigma^{2^r-1}$ with $\sigma=\gcd(q,2)$. Put $H_r=H/2^r$. The numerator one step beyond that state is exactly
$$ a_{i+r+1}=\left(\frac{q_r^2}{\gcd(H_r,q_r^2)}\right)^2 . $$
Indeed $1/R_{i+r+1}=(m_r^2/H_r)^2-m_r^2$, and $m_r^2/H_r=H_r(t_r/q_r)^2$. Consequently
$$
 k_i^{2^r}\mid \sigma^{2(2^r-1)}H_r\sqrt{a_{i+r+1}} .
$$
In the unit exit case $r=1$ this gives $k_i^2\mid 2H$ and hence $d_i/k_i\ge H/2$. For larger $r$ it gives $k_i\le4 H^{1/2^r}$ in the unit exit case, an increasingly restrictive power budget. The loss is measured against the gap, not necessarily the root.

Sharpness: fix $r$ and any even $q\ge2$, define $q_r$ as above, take $H=2^r q_r^2$, $t=qH+1$, $m=Ht/q$ and $R_i=1/(m^2-H^2)$. This is strictly greedy at $m$ since $2m-1>H^2$. Every $q_j$ divides $q_r$ for $j\le r$, so $q_j^2\mid H/2^j$. Formula (1) and the exact numerator formula inductively give the $r$ halvings and the unit exit; the displayed divisibility holds with equality. At $r=1$, $H=q^4/2$ and $d_i/k_i=H/2$ exactly. The next state with gap $q_r^2$ is fully paid, so §4 forces a nonunit numerator one step after that unit exit. These are finite starts, not infinitely recurring blocks on one seed.
