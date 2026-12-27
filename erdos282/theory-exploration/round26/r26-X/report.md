SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R26-X | A fourth power and two neighbouring cubes forced by separated halvings

Take the D,O,D packet of [R25-X §1](../../round25/r25-X/report.md) on the ordinary strict square-greedy suffix. **No incoming rational-gap or square-class hypothesis** is made here. The conclusion is a necessary condition, not the exclusion of all such packets.

## 1. Exact fourth-power price

Write $(r,2h),(n,h),(m,H)$ for the first three (root, gap) pairs starting at $i-1$. Here a D is exact rational halving, O means non-D. Put
$$
 A=(h-1)/2,\quad B=(h+1)/2,\quad C=AB,\quad
 u/s=r/(2h),\quad t/l=H/C
$$
in lowest terms; $Z=\sqrt{a_{i+3}}$ refers to the actual reduced numerator two steps after the last D source. R25 gives $h\ge3$ odd, $H$ even, $r>2h^2$, and
$$
 n=r^2/(2h)-h,\quad H^2=n^2/h+A^2=m+C,\quad H\mid C^2,\quad Z\in\mathbb N,\quad t^4\mid 2HZ,\quad t^3\mid 2CZ .
$$
In particular $l\mid C$ and $t\mid C$ by coprimality. Since $r$ is even, $n>2h^3$, hence $t/l>8\sqrt h$. We prove
$$
 \boxed{s^4\mid h,\qquad s^{24} Z^5>4h^2.} \tag{1}
$$

Indeed $s$ is odd, $n/h=(2u^2-s^2)/s^2$ in lowest terms, and $h\mid n^2$, so $h=Js^4$ for integral $J$. Then
$$ H^2-A^2=J(2u^2-s^2)^2. $$
Multiply by $16l^2$ and reduce modulo $J$, using $H=Ct/l$. This gives $J\mid t^2-4l^2$. Put $v=(t^2-4l^2)/J$. By $t^3\mid Z(h^2-1)$ and $vh=s^4(t^2-4l^2)$,
$$ t^2\mid Z(v^2-16l^4s^8). $$
The zero case raised in the [candidate](candidate.md) is impossible: $t^2>4l^2(h+1)$ implies $v>4l^2s^4$. Consequently
$$ t^2<Zv^2<Zs^8t^4/h^2. $$
Cube this last bound after cancelling $t^2$, and use $t^6\le4C^2Z^2<h^4Z^2/4$ to obtain (1).

For example, if $h$ has no fourth-power divisor greater than one, $a_{i+3}>(4h^2)^{2/5}$. More generally, if $a_j=n_j^{o(1)}$ along an infinite trajectory, any arbitrarily late such packets satisfy
$$
 Z=h^{o(1)},\quad s^4>h^{1/3-o(1)},\quad
 8\sqrt h<t\ll h^{2/3+o(1)},\quad l\ll h^{1/8+o(1)}. \tag{2}
$$
To check scales, the root after the last D is $y=m^2/H-H/2\le H^3$, and $n_{i+3}\le2y^2/H+1\ll H^5$. Also $H=Ct/l\ll h^{8/3}Z^{1/3}$, so $\log Z=o(\log H)$ implies $\log Z=o(\log h)$ and $h$ tends to infinity. Use (1) and $l^4\le 2C^4 Z/H^3$ for the other claims.

## 2. The two sides of the cube divisor have different prime restrictions

Factor $t=t_A t_B$ by the coprime sides $A,B$ of $C$. In fact $A$ is odd: $n$ is odd and $H$ even. Then
$$ t_A^3\mid AZ,\qquad t_B^3\mid 2BZ. $$
Under (2) both $t_A,t_B$ must be $\gg h^{1/6-o(1)}$, since each is at most $O(h^{1/3}Z^{1/3})$ and their product exceeds $8\sqrt h$.

* **Every prime of $t_A$ is 1 modulo 8.** For $p\mid t_A$, $v_p(H)>v_p(A)$, and $n^2=h(H^2-A^2)$ gives $v_p(n)=v_p(A)$. Thus $(n/A)^2\equiv-1\bmod p$ since $h\equiv1$. Meanwhile $r^2=2h(n+h)$ gives $r^2\equiv2\bmod p$. Both conditions together give the assertion. Moreover the entire part of $A$ supported on primes 3 or 5 modulo 8 divides $l$. For such a prime, $p\mid H$ would already imply $p\mid n$ and the prohibited square root of 2. Use $H=Ct/l$.
* For odd $p\mid t_B$, write $b=v_p(B)$. Then $v_p(H)>b$ and $(n-h)(n+h)=h(H^2-B^2)$. Exactly one of $n\pm h$ has valuation $2b$. If it is $n+h$, then $v_p(r)=b$ and $(r/B)^2\equiv-1\bmod p$ by dividing the product by $B^2$ and using $h\equiv-1$. Otherwise $r\equiv\pm 2h\bmod p^{2b}$. In particular the latter location is compulsory when $p\equiv3\bmod4$. No such argument is applied at 2.

## 3. A counting consequence without an incoming class condition

In $X\le h<2X$ count possible **middle gaps**, not all states. Under the finite cutoff $Z\le X^\epsilon$, $0\le\epsilon<1/2$, their count is $O(X^{1/2+\epsilon})$. Put $a=t_A/\gcd(t_A,Z)$ and $b=t_B/\gcd(t_B,2Z)$; then $a^3\mid A,b^3\mid B$ and $ab\ge t/(2Z)$. One side has a cube divisor $d^3$ with $d\gg X^{1/4-\epsilon/2}$. For each $d\ll X^{1/3}$ one has $h\equiv1$ or $-1\bmod 2d^3$, giving at most $O(X/d^3+1)$ possibilities. Summing proves the bound. For each fixed $h$, $H\mid C^2$ gives $X^{o(1)}$ choices and $H,h$ determine positive $n,r$ uniquely. This is not a count of infinite trajectories.

**Boundary.** We have not excluded simultaneous large fourth powers in $h$ and large cube factors on both sides. Switching class before D,O,D is no longer a free escape from these constraints, but it still escapes R25's stronger local numerator inequality. No claim is made that the trajectory must realize this packet.
