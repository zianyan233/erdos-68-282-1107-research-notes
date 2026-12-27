SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R109-O | Direct doubling test for the original algorithm

**Not proved:** normalizing a doubled finite ordinary word. This is the only implication used as the target here. The folded expansion below is bookkeeping, **not** a replacement algorithm claimed to solve the problem.

Use fresh runs below $1/3$ with odd reduced denominator, as justified in [R107](../../round107/r107-O/report.md). Write $T(x)$ for subtracting the leading odd unit fraction, with zero final. Call x finite when repeated T reaches zero. For any $0<\varepsilon\le1/6$, the full assertion would follow from
$$
\tag{D} 0<u<\varepsilon,\qquad u\ \text{finite}\ \Longrightarrow\ 2u\ \text{finite}.
$$
Indeed from any bad input there would be arbitrarily small bad even-numerator tails: each positive step from a reduced head a has new numerator below $2a$ of opposite parity, and the tail tends to zero. Choose $u=a/b$ reduced in the indicated range with $2u$ bad, minimizing a. If u is bad and a even, taking $u/2$ contradicts minimality. If u is bad and a odd, $T(u)$ is bad with an even numerator below $2a$ and taking $T(u)/2$ again contradicts minimality. Thus u is finite. Conversely the full assertion implies (D).

This is also why merely supplying a finite binary-weighted presentation cannot work. For an even numerator halve the fraction, for an odd numerator subtract the ordinary leading term and then halve. Each move strictly decreases the reduced numerator; unfolding gives a finite sum with weights powers of two. It does not show that carrying those powers into the true greedy word stops.

## Restricting the carry that would have to fail

For the minimal witness write
$$
 u=1/n+v,\qquad h=an-b,\qquad 0\le h<2a,\qquad h\ne a.
$$
The last exclusion uses odd b. Let m and s be the two first digits of $2u$ and $c=2m-n$. Direct use of the odd ceilings gives
$$
c=\begin{cases}
1& n=1\bmod4,\\
3& n=3\bmod4,\ h<a,\\
-1& n=3\bmod4,\ h>a .
\end{cases}
$$
Indeed $1/(2u)\in((n-2)/2,n/2]$, and in the second and third cases the dividing point is $(n-1)/2$. Define the positive odd raw gap $r=ca+h=2am-b$ and the least nonnegative remainder $R=(-a m^2)\bmod r$. Then
$$
 T(2u)=2v+c/(mn)=r/(bm),\qquad T^2(2u)/2=R/(bms),
$$
since $(rs-bm)/2=r(s+m)/2-am^2\in[0,r)$.

At the first child the reduced odd numerator must exceed a, since otherwise its next even successor can be halved to violate minimality. At the second, $R/\gcd(R,bms)\ge a$. Thus the negative-carry branch is impossible. Since $R<r<4a$, the odd total cancellation $\gcd(R,bms)$ can only be one or three, and only one for $c=1$.

When $c=1$ or when $c=3$ divides $mn$, set $E=mn/c$ (odd). The carry is exactly a staircase of increasing unit fractions:
$$
 j=\left\lfloor\frac{E^2v}{1+2Ev}\right\rfloor,\qquad
 s=E-2j,\qquad
 \frac{T^2(2u)}{2}
 =v-\frac{j}{E(E-2j)}
 =v-\sum_{k=1}^j\frac1{(E-2k)(E-2k+2)}.
$$
For $c=1$ the floor is $\lfloor m^2h/(a+h)\rfloor$. If $j=0$, then $T^2(2u)=2v$. In that case $bms=bn\,m^2/c$; $m^2/c$ is integral since $c=3\mid mn$ forces $3\mid m$ as well. The common reduction would include $m^2/c>3$ since $m\ge5$, excluding $j=0$.

**Boundary.** A proof is needed in the colliding staircases and the $c=3,\ 3\nmid mn$ branch, even for single-digit u in the latter branch. Finiteness of v cannot be transferred by the displayed real inequality alone. For instance $u=1/7$ has $T^2(2u)/2=2/(35\cdot13)>v=0$. Even where the staircase does subtract, it does not follow the ordinary greedy order of v.

[check.py](check.py) checks both the literal two-digit map and the formulas on 5,457 reduced inputs of odd denominator at most 401, plus folded presentations for initial numerators through eight there. Surviving the two arithmetic filters (867 and 709 inputs) is neither a stopping test nor evidence for a bad input.
