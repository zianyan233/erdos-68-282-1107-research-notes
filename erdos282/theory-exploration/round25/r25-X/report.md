SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R25-X | An isolated pair of exact halvings forces a class switch or a power cost

Use the actual strict square-greedy suffix as in [R24-X](../../round24/r24-X/report.md), $R_i=a_i/b_i$ reduced, $n_i=\lceil 1/\sqrt{R_i}\rceil$, $h_i^2=n_i^2-1/R_i$. Call an edge D when its gap $h_i$ is rational and $n_{i+1}=n_i^2/h_i-h_i/2$. Then $h_i$ is an even integer and $h_{i+1}=h_i/2$. Write O for **any** non-D edge here. Rationality of $h_i$ is equivalent to $[R_i]=[R_{i+1}]$ by $h_i^2=n_i^2 R_{i+1}/R_i$.

## Statement

Suppose edges $i-1,i,i+1$ are D,O,D and $[R_{i-2}]=[R_{i-1}]$. For all sufficiently late such packets, with an absolute implied constant,
$$
 n_{i-1}\ll a_{i-2}^{225/2} a_{i+3}^{18}. \tag{1}
$$
In particular, if $\limsup \log a_j/\log n_j<2/585$, every sufficiently late D,O,D requires a class switch **immediately before** the first D. No bounded class rank or history assumption. On that same branch, late DD is forbidden by R24. Consecutive D positions are therefore separated by at least two, and two consecutive separations of two are impossible: the intervening O begins with the integral gap left by a D. Thus any late $W$ edges contain at most $2W/5+O(1)$ D edges, or $W/3+O(1)$ inside a constant-class interval.

## 1. Exact reduction of the middle edge

Write the successive (root, gap) pairs from $i-2$ to $i+1$ as
$$ (N,g),\quad(r,2h),\quad(n,h),\quad(m,H). $$
Here $g$ is rational, $h$ is integral, and $H$ is even integral. The first D gives $r>2h^2$ by strictness, $n=r^2/(2h)-h$. The [candidate](candidate.md) allowed a denominator $q$ at the middle exit. In fact $m^2-H^2=(n^2/h)^2-n^2$ is integral, so $h\mid n^2$. The ceiling differs from $n^2/h-h/2$ by either zero or $1/2$: the latter expression exceeds the unrounded next reciprocal root by $h/(2w^2)<1/2$ with $w=(n+1/\sqrt{R_i})/h>h$. Thus O forces $h$ odd and
$$
 m=n^2/h-(h-1)/2,\quad H^2=m+C=n^2/h+(h-1)^2/4,\quad C=(h^2-1)/4.
$$
If $h=1$ then $n=r^2/2-1$ is odd and $H=n$ cannot be even. Hence $h\ge3$, $C>0$, $H\asymp r^2/h^{3/2}\gg h^{5/2}$.

Put $t=\operatorname{den}(m/H)$ and $l=Ct/H$. Since $(m,H)=(C,H)$, $l$ is a positive integer coprime to $t$, and $t/l=H/C$. Write $Z=\sqrt{a_{i+3}}$. The final D, starting at $m$, implies
$$
 Z\in\mathbb N,\qquad t^4\mid 2HZ.
$$
Indeed at the next state the root is $y=m^2/H-H/2$, gap $H/2$, and $y/(H/2)=2(m/H)^2-1$ has denominator $t^2/(2,t^2)$. Then $Z$ is exactly the denominator of $y^2/(H/2)$ by the reciprocal-square update. This is the one-D calculation of [R23-X §5](../../round23/r23-X/report.md). In particular
$$
 t^3\mid 2CZ,\qquad t\gg \sqrt h\,l,\qquad
 l^4\le 2C^4 Z/H^3\ll Z h^{1/2}. \tag{2}
$$
The large cube divisor alone did not yield the result. The preceding rational gap supplies the extra real approximation.

## 2. The incoming edge

Write $g$ in lowest terms with denominator $B$. As $g^2=N^2-b_{i-2}/a_{i-2}$, $B^2=a_{i-2}$. Also $N^2/g$ is integral by $r^2-4h^2=(N^2/g)^2-N^2$. Hence
$$
 c=2r-2N^2/g+g=A/B,\quad A\in\mathbb Z,\qquad
 4h^2=cr+(g^2-c^2)/4. \tag{3}
$$
We have $-1<c<2$, $g\ll r^{1/3}$: indeed $g<\sqrt{2N}$, $r\gg N^{3/2}$ and the rounding correction before the ceiling is $g/(2w_0^2)$, $w_0=(N+1/\sqrt{R_{i-2}})/g>g$, $w_0>1$.

If $c<0$, then $1/B\le |c|\le g/w_0^2<1/w_0$ and $r-1<Nw_0<w_0^3$ (use $N=g(w_0+1/w_0)/2$). Thus $r\ll B^3$. If $c=0$, then $g=4h$, $N>8h^2$ and $r=N^2/(4h)-2h\gg h^3$. By (2),
$Z\ge H^3/(2C^4)\gg r^6/h^{25/2}\gg r^{11/6}$. Both cases imply (1).

For $c>0$, $r/B\le4h^2+1$ by (3), so $r\ll Bh^2$. If $B\ge h$ we are done. Otherwise $B<h$ and
$$
 cr=4h^2+O(r^{2/3}),\qquad
 c^4 H^2/C^2=1024 h+O(B^{2/3} h^{1/3}). \tag{4}
$$
Indeed $H^2=r^4/(4h^3)-r^2/h+h+(h-1)^2/4$ and $C^2=(h^4/16)(1+O(h^{-2}))$. The main term is $4(cr)^4/h^7$; the error from replacing $cr$ by $4h^2$ is $O(r^{2/3}/h)$ since $cr\ll h^2$. All remaining errors are $O(1/h)$ using $c\le2$ and $cr\ll h^2$.

## 3. An integer too small for the congruence

Put $L=1024 B^4$ and $K=Lhl^2-A^4t^2$. By (4),
$$ |K|\ll B^{14/3} h^{1/3} l^2. $$
By (2), $t^3\mid Z(h^2-1)$. Squaring the congruence for $K$ modulo $t^2$ therefore gives
$$ t^2\mid Z(K^2-L^2l^4). $$
When the right side is nonzero,
$$
 1\ll Z B^{28/3} h^{-1/3}l^2
 \ll Z^{3/2} B^{28/3} h^{-1/12}.
$$
It follows that $h\ll Z^{18}B^{112}$.

For equality $K=\pm Ll^2$, write $A^4 t^2=Ll^2(h\mp1)$. Multiply $Z(h^2-1)$ by $L^2 l^4$ and use the two factors $A^4t^2$ and $A^4t^2\pm 2Ll^2$. Divisibility by $t^3$ gives $t\mid 2ZA^4L$ since $(t,l)=1$. Thus $h\ll t^2\ll Z^2 B^{16}$, also sufficient. In either case $r\ll Bh^2\ll Z^{36}B^{225}$, proving (1).

Finally $N\le r$, $m\ll r^4$ and $H\ge\sqrt m$. Then $y\le m^{3/2}$ and $n_{i+3}\le 2y^2/H+1\ll m^{5/2}\ll r^{10}$. Bounding both numerator exponents by $\eta<2/585$ in (1) gives $r\ll r^{(225/2+180)\eta}$, impossible at arbitrarily late positions.

**Boundary.** The argument does not bound the frequency of class switches from above, rule out D-free tails, or handle the large-numerator branch. The power exponent is a sufficient threshold, not a sharp estimate. The scan in [isolated.py](isolated.py) was exploratory and is not used as a proof.

## 4. Finite exclusion independent of the incoming edge

For D,O,D alone, the middle gap $h$ must be at least 10000 in the strict regime by the following finite check. Indeed $r$ is even, hence $n=r^2/(2h)-h$ is odd since $h$ is odd. Even $H$ then requires $(h-1)/2$ odd by $H^2=n^2/h+(h-1)^2/4$. Thus $h\equiv3\bmod4$. Also $H\mid m^2$ at the last D, hence $H\mid C^2$. Strictness gives $H\ge n/\sqrt h>(2h^3-h)/\sqrt h>2C$. The [reverse enumeration](../r25-redteam/audit_x.py) factors $C$ by trial division and generates every positive divisor of $C^2$ by doubling its prime exponents. Over $3\le h<10000$ in this residue class, **none** of the 534,746 even divisors $H>2C$ make $h(H^2-(h-1)^2/4)$ a square. This eliminates all prior root sizes in the specified gap range, not just the initial scan's finite root windows. It does not justify extrapolation to unbounded gaps.
