SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R32-X | Counting equal-class starts, including the price of a finite lookahead

Take the actual square greedy iteration on positive rational remainders $R_i=a_i/b_i$ reduced. Write $n_i=\lceil1/\sqrt{R_i}\rceil$, $R_{i+1}=R_i-1/n_i^2$. Use strict indices, so $(n_i-1)^2<1/R_i<n_i^2$; write $n=n_0$, $m=n_1$, $h_i^2=n_i^2-1/R_i$, $h=h_0>0$. An equal-class start means $R_1/R_0$ is a rational square, equivalently $h$ is rational. **No** further square-class agreements are assumed.

Let $\epsilon(X)\ge0$ tend to zero. For any integer $J\ge6$ count distinct starting rationals with $X\le n<2X$, an equal-class start, steps strict through index $J$, and
$$ a_i\le n_i^{\epsilon(X)}\quad (0\le i\le J). $$
Then uniformly in $J$ the count is
$$ \boxed{\ \le X^{o(1)}(\sqrt X+X/2^J).\ } \tag{1} $$
For $6\le J\le\frac12\log_2 X$ it is also $\gg X/2^J$, even with numerator cap one. Thus a fixed lookahead cannot give a power saving below $X$ by this test. About half a binary logarithm suffices to reach the square-root bound. This is an upper bound, not claimed optimal beyond that transition.

For windows of that length or longer, the [R31 band](../../round31/r31-X/report.md) estimate for $|Y^2-(n^2+m^2)|\le X^\delta$, fixed $0\le\delta<1$, now holds **without** removing $d=0$: that equality implies $h=2(Y-m)$ rational, so (1) covers its root pairs. For exact squares keep R31's smaller estimate when its separate exception exclusion applies. We are not turning counts into frequency along an orbit.

## 1. Recovering the start from a divisor

For each fixed initial number of steps the roots are polynomial in $X$: $n_{i+1}\asymp n_i^2/h_i$, $n_i^{3/2}\ll n_{i+1}\ll n_i^{2+\epsilon(X)/2}$ since $1/a_i\le h_i^2<2n_i$. Thus at these indices the numerator caps are $X^{o(1)}$. At a rational gap the rational denominators of $h,n^2/h$ are subpower since their squares are $n^2-1/R_0$ and $1/R_1+n^2$. As in [R28 §1](../../round28/r28-X/report.md), the rational offset $c=2m-2n^2/h+h$ has subpower height and $0\le c<2$ for large $X$. Indeed the next unrounded root lies strictly below $n^2/h-h/2$ by $O(n^{-1/2})$.

When $c>0$ and $c\ne h$, put $D=a_1$, $A=\operatorname{den}(4Dc)$, $B=AD(h^2-c^2)$ and $L=Dm^2-b_1$. Then
$$
 B=4AL-4ADcm\in\mathbb Z\setminus\{0\},\qquad
 L\mid a_2 B^4 .
$$
This follows from $h_1^2=cm+(h^2-c^2)/4$ and $a_2=L/(L,m^4)$ by subtraction. At fixed $h,c,D,a_2$, enumerate **only divisors** of the latter nonzero integer, of polynomial size. Each of the $X^{o(1)}$ possible positive $L$ recovers a unique candidate
$$ m=(4AL-B)/(4ADc),\quad n^2=h(2m+h-c)/2,\quad R_0=1/(n^2-h^2). $$
There are $\le X^{1/2+o(1)}$ choices of $h$ and subpower choices for all remaining parameters. In fact the bound with $h\le T$ is $(1+T)X^{o(1)}$ on this regular branch.

If $c=0$ call the edge D (distinct from the numerator notation). Then $h$ is an even positive integer, by the monic equation $h^2+2mh-2n^2=0$, and $h_1=h/2$. If the next edge is regular, apply the same divisor recovery there with this **prescribed** $h_1$, then recover $n^2=h(m+h/2)$. This still costs $\le X^{1/2+o(1)}$, not the square root of the larger second root.

## 2. What can evade the divisor count?

Call $c=h$ a collision. Then $h$ has subpower height, $m=n^2/h$ and $h_1=n$. A collision at index 0 or 1 requires **two immediately following D edges** under our caps, for sufficiently large $X$. Here it is important not to apply an orbit-dependent eventual statement uniformly over seeds. We spell out why the local proof of R28 §2 suffices.

Use $n,h$ at the collision, and $s$ the next offset. If $s>0$, the polynomial $4sT^3+h^2(T-s)^2$ evaluated at $T=n$ equals $4h^2 h_2^2$ in relative indices. By the divisor relation at the next edge this value divides $(T^2-s^2)^4$ up to nonzero rational factors of subpower height. If $s=0$ but the following offset $u>0$, put $T=n/2$ (integral); the corresponding polynomial at this value is $4uT(8T^2-h^2)^2+h^4(T-u)^2=4h^4 h_3^2$, and divides $(T^2-u^2)^4$ up to the same kind of factors. In each case the new gap before the tested step is $T$, much larger than the offset. The cubic cannot have all roots at $\pm s$ (evaluate at $s$ and compare the linear coefficient with a cube). The quintic cannot have all roots at $\pm u$ (zero fourth coefficient and odd degree). Strip those linear factors and clear denominators; the remaining nonconstant integer polynomial has value $\ge X^{1-o(1)}$ in absolute value, but gcd with each cleared linear factor is subpower by evaluation at the two roots, a contradiction. All coefficients and clearing factors have subpower height, degrees are fixed, and the furthest numerator needed is four steps after the collision.

A D immediately followed by a collision would force $h/2=1$, $n$ even and $m=n^2/2-1$ odd. The gap after that collision is $m$, so the required next D is impossible. Consequently the only outstanding cases are DD at index 0 or collision at 0 then DD at index 1.

## 3. Exit and finite horizon

If a D run of length at least two first fails at index $t$, then $t>J-3$. Indeed the [R24 §1](../../round24/r24-X/report.md) exit argument uses only the two preceding edges and the next three numerators. For clarity let $z=n_t$, $g=h_t$ integral. The previous two halvings give $z>97g^5$. For $g\ge2$, write $y=n_{t+1}$ and $q=\operatorname{den}(z^2/g)$. Then $y\gg g^9$, $a_{t+1}=q^2$ and $a_{t+2}\ge y/(g^8q^7)$ by R24. The cap forces $q\le y^{\epsilon(X)/2}$, hence $a_{t+2}\gg y^{1/9-7\epsilon(X)/2}$, impossible since $n_{t+2}\ll y^{2+\epsilon(X)/2}$. For $g=1$, $z$ is odd by the preceding D and R24 gives $a_{t+3}\gg z^2$, $n_{t+3}\asymp z^{9/2}$, also impossible. These estimates are local with absolute constants; no bound on $n_t$ by a fixed power of $X$ is being used.

For $s$ consecutive D steps both $2^s\mid h$ and $2^s\mid n$ at their start. The first is immediate. For the second, induct backwards from $n^2=h(m+h/2)$: both terms inside the parentheses are divisible by $2^{s-1}$, so $2^{2s-1}\mid n^2$. With DD at 0 we have $s\ge J-2$, and $h\mid n^2$ gives only $X^{o(1)}$ choices at fixed $n$. With collision then DD, the new gap is $n$ itself, so $2^{J-3}\mid n$ and the initial collision gap has subpower height. Both exceptions cost $O((1+X/2^J)X^{o(1)})$. This proves (1).

Conversely set $h=2^J$ and take every multiple $n$ of $h$ in $[X,2X)$ when $2^J\le\sqrt X$. Start at $R_0=1/(n^2-h^2)$. At each step with even gap $g$ dividing the root $z$, the predicted next root $y=z^2/g-g/2$ is integral, divisible by $g/2$, and the new reciprocal remainder is $y^2-(g/2)^2$. This is strictly between $(y-1)^2$ and $y^2$ since $g^2\le z$ and $y>z$ for large $X$. Induct through $J$ steps. The final gap 1 is still strict. All the remainders through $J$ are unit fractions, and distinct choices of $n$ give distinct starts. This proves the lower bound.

[Divisor check](fibres.py) · [run generation](runs.py) · [independent finite review](../r32-redteam/audit_x.py). The numerator caps and initial rational gap are real restrictions. No general seed is known here to maintain them.
