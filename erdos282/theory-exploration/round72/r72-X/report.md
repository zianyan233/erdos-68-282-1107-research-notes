SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R72-X | Three versus four terminal roots

Use ordinary square greedy with first root $n\ge5$, and any positive integer M with $M^2R$ integral at the beginning of the suffix. Use the actual history update $M'=\mathrm{lcm}(M,n)$ and call $V=M^2R$ a lift. Include the last nonzero remainder among the cuts. A root direction is the integer tuple divided by its common gcd, **not** a claim that the shortened tuple begins in the original input windows.

* With **three** terminal roots there are infinitely many directions even for the same lift vector $(18,2,1)$, starting with the minimal square clearer.
* With **four** terminal roots and every lift $\le B$ ($B\ge2$), across all seeds and heights there are
$$
 \boxed{O(B^3\log^2(2B))}
$$
directions. The number of actual tuples for each fixed B is therefore finite as well: for a fixed direction the strictly positive gap at the first step scales linearly with the common multiplier and must stay below 1. The polynomial estimate counts directions only.

## 1. The infinite side

Take positive $v,b$ with $v^2-2b^2=-1$, e.g. start at $(1,1)$ and repeatedly send $(v,b)$ to $(3v+4b,2v+3b)$. Modulo 3 neither is divisible by 3. Put
$$
 T=2v^2+1,\quad M=4vb(2T+1),\quad
 n=T(2T+1)/3,\quad m=T(2T-1)(T+1)/3,\quad N=v(2T+1)m .
$$
Here $3\mid T$, $T+1=4b^2$, and $T^2-1=8v^2 b^2$. Start at $18/M^2=9/(M^2/2)$, reduced since $3\nmid M$; M is minimal. Since $(T,4vb)=1$, $g=(M,n)=2T+1$ and the next lift is $2T^2-16v^2 b^2=2$, with $M'=MT/3$. The first gap is
$$ n-M/\sqrt{18}=\frac{2T+1}{3(T+\sqrt{T^2-1})}\in(0,1).
$$
Since $M'/m=v(2T+1)/(b(2T-1))$, the displayed fraction is reduced: $v$ is coprime to $b(2T-1)$ and $2T+1$ to $b(2T-1)$. The next lift is $2b^2(2T-1)^2-v^2(2T+1)^2=1$, and $M''=m v(2T+1)=N$. The second gap equals
$$
 m-M'/\sqrt2
 =\frac{T}{3}\left[(2T-1)(T+1)-(2T+1)\sqrt{T^2-1}\right]
 =\frac{T}{3}\frac{2(T+1)}{(2T-1)(T+1)+(2T+1)\sqrt{T^2-1}} .
$$
The last expression follows by squaring the two terms and is strictly between 0 and 1. This verifies the **actual** choices and final equality. Since $(2T+1,(2T-1)(T+1))=1$, the common gcd equals $T/3$ and the primitive first coordinate $2T+1$ grows without bound. This is the square-ending specialization of the [R14 S formulas](../../round14/r14-X/report.md), not a nonterminating example.

## 2. Finite matching lemma

For four roots let $V_0,\ldots,V_3$ be the lifts. The last is square, as $V_3=(M_3/n_3)^2$. First consider $\log n\ge10^{16}$ and $B\le n^{10^{-14}}$. Each strict lift is nonsquare by [R71 §2](../../round71/r71-X/report.md). For each of the two edges between strict cuts use local letters $V,U,Z$ for the three lifts, $n,m$ for the first two roots and the notation of R71. At each strict cut write
$$
 x=M/\sqrt V,\quad H=\sqrt{n^2-x^2},\quad w=(n+x)/H,\quad u=w^2.
$$
Use primes for the following cut. If $[V]=[U]$ then
$$
 w'=w^{l/k},\qquad l/k\in\{2,1,3/2,4/3\}. \tag{1}
$$
Here is a local proof so that no infinite continuation is required.

Write $L=\log n,X=u^2,Y=u'$ and $J=(st,S)$ as in R71. Now conjugation in the single quadratic field inverts both quantities. We have $\log J\ge.24 L$ and $\log X,\log Y\in[L,5L]$ by the same elementary estimates. Since $J$ divides $U^2(X-1)$ and $Z(Y-1)$ in the integer ring, for $1\le d\le100$ and $1\le r\le501$ it divides $U^{2r} Z^d(X^r-Y^d)$. Pigeonholing the fractional parts of the first 101 multiples (including zero) of $\log Y/\log X$ gives such d,r with $|r\log X-d\log Y|\le .05 L$. If the difference of powers were nonzero its norm would give $\log J\le(2r+d)\log B+.025L$, impossible. Reduce $2r/d=l/k$ to lowest terms.

Set $\gamma=u^{1/k}=(u')^{1/l}$; Bézout puts it in the field with conjugate inverse. Let $e=(2k,l)$. Choose $2k a+l b=e$ with $|a|,|b|\le 2000$. Both inverse congruences follow by conjugation, so $J$ divides $U^{2|a|}Z^{|b|}(\gamma^e-1)$ after telescoping positive or negative powers. Its nonzero norm gives
$$ \log J\le(e/k)\log w+6000\log B. $$
Also $S\mid gst$, so $S\le gJ$. From $S=\sqrt Z(w'-(w')^{-1})/2$ one gets $S\ge w'/4$. The strict first gap gives $H<w$ and $g=H\sqrt{V/U}\le w\sqrt B$. Since $m>x'=nx/H=H(w^2-w^{-2})/4$ and $m<(w')^2$, also $g\le8\sqrt B(w')^2/w^2$. Combining gives
$$
 l-e\le \min(k,2l-2k)+ k(6002\log B+\log32)/\log w .
$$
The error is below 1 since $k\le100$ and $\log w>L/2$. The integral inequality with $e=1$ for odd l and 2 otherwise yields exactly (1).

## 3. Why consecutive matches cannot end here

Use the [R14 §3.1](../../round14/r14-X/report.md) algebraic rows, not its infinite exit. Put $z=w+w^{-1}=2n/H$ and $C=2m-2n^2/H+H$. On a match $V=D a^2,U=D b^2$, so $H=gb/a,\ n^2/H=gat^2/b$ and C has denominator at most $ab\le B$. By substitution in $m=x'((w')^2+1)/((w')^2-1)$ and $H'=2x'/(w'-(w')^{-1})$ one gets:

|$l/k$|C|$H'$|$z'=w'+1/w'$|
|---|---|---|---|
|2|0|$H/2$|$z^2-2$|
|1|H|n|z|
|3/2|$H/(z+1)$|$C j z/2$|$j(z-1)$, $j=\sqrt{z+2}$|
|4/3|$H/y$|$C(y^2-1)/2$|$y^2-2$, $y=w^{2/3}+w^{-2/3}$|

Here y in the last row is rational since $H,C$ are rational and nonzero. If both edges match, the second must be the 3/2 row with its j irrational: the final $H'=g'\sqrt{Z/U}$ there is irrational since Z is square and U nonsquare. For the first edge, the rows 2 and 4/3 therefore fail since $z'+2$ would be a rational square.

In row 1 we have $H=C<2$: indeed $n^2/H-H/2>x'$ by squaring, so $C<2(m-x')<2$. The next parameter $C'=n/(z+1)$ would differ from $H/2$ by the nonzero amount $H/(2(z+1))<1/n$. But both rationals have denominators at most $2B$, impossible. In row 3/2 the first j is rational because $H'$ is rational. Then $z=j^2-2$ and
$$
 C'=\frac C2\frac{j(j^2-2)}{j^3-3j+1}.
$$
Its difference from $C/2$ is strictly positive and at most $2/j^2$ for large j. Again both denominators are at most $2B$ and $j^2=z+2>\sqrt{2n}$. This excludes the last case. No rounding after the terminal root is used.

## 4. Counting directions

Fix $V_0,V_1,V_2$ first. If the first edge changes class there are $O(\tau(V_1)\tau(V_2))$ shapes by R71 §§2–4. **Do not pay for a free final square.** The shared strict coordinate $u_1$ is fixed. If the next edge matches, (1) gives at most four choices for $u_2$. If it changes, the fixed-X axis argument in R71 §4 gives an absolute number of choices for $u_2$ even with $V_3$ variable: the field of $u_2$ is fixed by $V_2$, the J's still divide the same $s_1 t_1$, and in the difference norm one uses $V_{3,a}V_{3,b}$ in place of Z, costing at most $2\eta F$ in that notation. For each $u_2$ the reduced pair $s_2,t_2$ is determined since $s_2/t_2=\sqrt{V_2}(u_2-1)/(u_2+1)$. This fixes $V_3$. Summing over the initial three lifts costs $O(B^3\log^2(2B))$.

If instead the first edge matches, the second changes. Now fix all four lifts. There are $O(\tau(V_2)\tau(V_3))$ shapes on the second edge, with at most four possibilities for $u_0$ from (1). There are $O(B\log(2B))$ choices of $V_0,V_1$ by common squarefree part and $\sum_{d\le\sqrt B}\tau(d^2)\le\sum_{d\le\sqrt B}2d=O(B)$ since $V_3$ is square. This gives the same bound. In either order the three reduced pairs fix the root direction since $M_{i+1}=M_i t_i$, $n_i=M_i t_i/s_i$ and $n_3=M_3/\sqrt{V_3}$.

For smaller initial roots, all logs of strict roots are $O(\log(2B))$ by $m\le n^2\sqrt B$ at each transition. Given the current V, group possible next lifts in dyadic $[W,2W)$ and t in a fixed dyadic interval. As in R71 §5 there are $O(1+W/\sqrt V)$ choices for the reduced fraction $s/t$. Sum over $V_0\le B$ and the next three dyadic lift ranges of sizes A,C,E up to B. The sum of
$$ (1+A/\sqrt{V_0})(1+C/\sqrt A)(1+E/\sqrt C) $$
is $O(B^{5/2}\log^3(2B))$: each expanded term with $A,C,E\in[1,B]$ sums over $V_0$ to $O(B^{5/2})$ by bounding positive powers at B and negative powers at 1. The t ranges cost three more logs. Absorb four logs in a half power of B. This count allows square lifts without a special rule.

**Boundary.** The four-lift constraint need not hold with fixed B on arbitrary terminal words. Neither the implicit bound on the roots for fixed B nor the direction count controls how many earlier prefixes can arrive there.
