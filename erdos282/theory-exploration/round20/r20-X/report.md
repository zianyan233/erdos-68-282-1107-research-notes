SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R20-X | A short clock for breaks or a 4/9 burst in the actual reduced numerator

Internal paper argument. This concerns a necessary condition on **one infinite rational square-greedy orbit**. There is no construction of one, and no termination proof. Sections 2–4 are elementary. Section 5 imports a quantitative subspace cover with one changed margin. The four rows are from the project; the point here is to control a **finite** dependent run with variable nonintegral traces, and to price its exit in the reduced numerator, not the lifted history.

## 1. Statement

On the ordinary strict suffix use the notation of [R19-X §§1–2](../../round19/r19-X/report.md):
$$
 R_i=a_i/b_i,\quad (a_i,b_i)=1,\quad x_i=R_i^{-1/2},\quad n_i=\lceil x_i\rceil,\quad
 L_i=\log n_i,\quad h_i^2=n_i^2-x_i^2,\quad
 w_i=(n_i+x_i)/h_i,\quad u_i=w_i^2 .
$$
All roots are positive. Such a suffix exists: after removing 1 if required, taking all roots from 2 overspends; a last skip $r\ge2$ leaves less than $r^{-2}$ and would need at least $1/(r+1)$. After a late skip ordinary strict ceilings persist as the next remainder is less than $4/n^3$. Exact hits terminate. In particular $L_{i+1}\ge1.5L_i-O(1)$ and $L_{i+1}\le3.01L_i$ eventually by clearing past squares.

Call edge $i$ a break if $u_i,u_{i+1}$ are multiplicatively independent. Put
$$
 d_i=(b_i,n_i^2),\quad H_i=(a_i n_i^2-b_i)/d_i,\quad
 k_i=(H_i,n_i^2),\quad P_i=H_i/(4,H_i).
$$
As in R19, $a_{i+1}=H_i/k_i$, $b_{i+1}=\operatorname{lcm}(b_i,n_i^2)/k_i$ and $P_i$ is the denominator of $u_i+1/u_i$. A superscript $(S)$ removes all factors in a finite set $S$ of primes.

**Alternative.** Either
$$
 \limsup_i\log a_i/L_i\ \ge\ 4/9,\tag{A}
$$
or **every sufficiently late ten consecutive edges contain a break**. More precisely, if (A) fails, for every finite $S$, every sufficiently late $W$-state window satisfies
$$
 \lfloor W/11\rfloor\le C^{1+|S|}D_W^2+E_W,\qquad
 E_W=\#\{i\text{ in window}: P_i^{(S)}>n_i^{10^{-20}}\},\tag{B}
$$
where $D_W$ counts the different remainder square classes and $C$ is absolute. In particular:

* With bounded total class rank and (A) false, for each fixed $S$, **every sufficiently late eleven consecutive states** contain such a large outside part. In particular the uniform lower proportion is at least $1/11$. R19 only guaranteed infinitely many such events.
* If also $a_i=n_i^{o(1)}$, then $k_i^{(S)}>n_i^{10^{-20}/2}$ in every sufficiently late eleven-state block. These are genuine tied cancellations. Section 6 gives a short-range root-overlap consequence.
* If (A) fails and $E_W=o(W)$ along late growing windows for a fixed $S$, the class rank is at least $\frac12\log_2 W-O_S(1)$. No slow historical LCM hypothesis is made. For windows growing from a fixed sufficiently late start the number of distinct primes dividing the $P_i$ is $\gg\log W$ when (A) fails, by taking $S$ to contain all those primes, 2 and the initial numerator and denominator supports. The lcm update then gives $D_W\le2^{|S|}$. The onset for (B) is uniform in $S$.

## 2. Interior of a dependent run

Suppress subscripts and denote shifts by primes; write $m=n'$. A dependent edge gives $u^l=(u')^k$ for coprime positive $k,l$. Since $u$ generates $\mathbb Q(\sqrt R)$ and its nontrivial conjugate, when present, is $1/u$, positive powers generate the same field. The two classes agree, so $h^2=n^2 R'/R$ is a rational square. Further $P^l=(P')^k$ by monicity of the integral trace-of-powers polynomial. As $a'\mid H$ and $(a',H')=1$, necessarily $a'\mid4$. This uses only one dependent edge, not an eventual chain.

On a run of $B$ dependent edges, number them $0,\ldots,B-1$. On each interior edge $1\le i\le B-2$, both $h,h'$ are rational and $2h,2h'$ integral by $h^2=dH/a$ and its shift. The rational-class case is impossible here: $2x$ would be an integer and strictness gives $2x=2n-1$, hence $(2h)^2=4n-1$. Thus $w,w'$ belong to one real quadratic field, with conjugates their reciprocals.

By Bézout write $w=\beta^k,w'=\beta^l$ with $\beta>1$ of norm one, **not assumed integral**. Write $\beta+1/\beta=p/q$ in lowest terms. Set
$$
 F_j=q^{j-1}\frac{\beta^j-\beta^{-j}}{\beta-\beta^{-1}},\qquad F_0=0,\quad F_1=1 .
$$
This is the integer recurrence $F_{j+1}=pF_j-q^2F_{j-1}$. Each positive-index term is coprime to $q$ by reduction, and consecutive terms are coprime by descent. The addition formula $F_{j+r}=F_jF_{r+1}-q^2F_{j-1}F_r$ gives $(F_i,F_j)=F_{(i,j)}$ at positive indices by Euclidean descent. From $x'=nx/h$ and $n-x=h/w<1$,
$$
 h<w,\quad h'<w',\qquad h'=\frac h2\frac{w^2-w^{-2}}{w'-(w')^{-1}} .
$$
Thus $(2h)F_{2k}q^l=2(2h')F_l q^{2k}$. With $e=(2k,l)=(2,l)$ the factors of $q$ never help the Lucas divisors:
$$
 (q\beta)^{l-e}\le F_l/F_e\le2h<2\beta^k,\qquad
 (q\beta)^{2k-e}\le F_{2k}/F_e\le4h'<4\beta^l .\tag{1}
$$
The lower bounds follow by comparing $1-\beta^{-2j}$ at $j$ and $e$.

Since $q\beta\ge2$ (if $q=1$ the trace is at least 3), these give $l-e<k+1$, $2k-e<l+2$. Thus $k\le 2e+1\le5$ and $l\le7$. Now $\beta\to\infty$ uniformly with $n$ since $w^2>2n-1$. Eventually $2k-e\le l$ as well. The only coprime ratios $l/k$ are $2,1,3/2,4/3$. For $3/2$ the first inequality in (1) forces $q^2<2$, and for $4/3$ the second forces $q^4<4$. Thus **both exceptional fractional rows have integral generator trace**, even though no prime-support hypothesis was used.

## 3. Why ten dependent edges force at least five consecutive halvings

Put $Y=n^2/h-h/2$, $c=2(m-Y)$. We have $Y-x'=h/(2w^2)>0$ and
$(h')^2=cm+(h^2-c^2)/4$. Substitution of $w,w'$ into $2m=h'(w'+1/w')$ gives the [R14-X §3](../../round14/r14-X/report.md) rows:

|ratio|$c$|$h'$|
|---|---|---|
|2 (D)|0|$h/2$|
|1 (R)|$h$|$n$|
|3/2 (S)|$h/(z+1)$, $z=w+1/w$|$(c/2)\sqrt{z+2}\,z$|
|4/3 (T)|$h/z$, $z=w^{2/3}+w^{-2/3}$|$(c/2)(z^2-1)$|

For S,T the trace $w+1/w$ is integral by §2, giving $c=2m-h((w+1/w)^2-2)/2\in\frac14\mathbb Z$. R has the same grid since $2h$ is integral. Therefore $1/4\le c<2$ for non-D and $h'\gg\sqrt m$. Within the interior list a non-D cannot be followed by R or T: R requires $h<2$, T requires $h=O((n/h)^{2/3})$. R followed by S would give $c'=nh/(2n+h)$, strictly below and tending to $h/2$ on a quarter grid. S followed by S would give
$$
 c'=(c/2)v(v^2-2)/(v^3-3v+1),\quad v=\sqrt{z+2},
$$
strictly above and tending to $c/2$ on an eighth grid. Both are impossible eventually. Thus at most two initial non-D rows occur.

At D the rational $h$ satisfies $h^2+2mh-2n^2=0$, hence is an even integer. After D the new gap $h$ in relabeled notation is integral, and if the preceding root was $r$ then $n=r^2/(2h)-h$, $r>2h^2$ by strictness. Therefore $h\le n^{1/3}$, excluding S and T, both of which require $h\gg(n/h)^{2/3}$. R after D requires $h=1$ and $n=r^2/2-1$ odd, so its successor cannot be D either since $h'=n$. Thus R after D must be the **last** interior row. With ten dependent edges there are eight interior rows, of which at least five consecutive rows must be D.

## 4. Paying for the first actual exit, even outside the run

Five D rows have occurred. Follow exact halvings while they continue, regardless of the original window. They must stop since each starts with an even integer. At the first failure use $n,h$ for the current root and integral gap. Starting with gap $32h$ five steps earlier, strictness gives a root $>(32h)^2/2$. Each halving maps the root $r$ to $r^2/H-H/2$ for current gap $H$. The five successive exponents of $h$ starting from exponent 2 are $3,5,9,17,33$ by $e\mapsto2e-1$. Thus
$$
 n\gg h^{33},\qquad m=\lceil x'\rceil\asymp n^2/h\gg h^{65}.
$$
The constants are absolute, and later steps need not be dependent.

**If $h\ge2$.** Now $Y=n^2/h-h/2$ and $0<Y-x'=h/(2w^2)=o(1/h)$. If $Y$ were integral then $m=Y$, $h'=h/2$ and $w'=w^2$, contrary to failure. Hence $m=\lceil Y\rceil$, $1/h\le c=2(m-Y)<2$. Put $q_0=\operatorname{den}(n^2/h)\mid h$, $v=cq_0\in\mathbb Z$, so $c\ge1/q_0$. Write
$$
 x'^2=n^4/h^2-n^2=B/q_0^2,\quad (B,q_0)=1,\quad
 N=q_0^2 m^2-B,\quad 4N=4mvq_0+(hq_0)^2-v^2 .
$$
Then $N\ge m q_0$, and the last difference of squares is positive. The reduced numerator **two steps after the failure** is exactly
$$
 a''=N/(N,Bm^2)=N/(N,m^4)\ \ge\ m q_0/(h q_0)^8\ \ge\ m/h^{15}.
$$
Indeed $B\equiv q_0^2m^2\bmod N$ and $(N,q_0)=1$; $(N,m^4)\le(N,m)^4\le(hq_0)^8$. Also $n''=\lceil m x'/h'\rceil\ll m^{3/2}q_0^{1/2}$, since $(h')^2=N/q_0^2$. Thus $\log a''/\log n''\ge 50/98-o(1)>4/9$ at late exits.

**If $h=1$.** The preceding D forces $n$ odd. Then $m=n^2$, $h'=n$ and $x''^2=n^6-n^4$. At $y=n''=n^3-(n-1)/2$ the next defect is
$$
 D=y^2-x''^2=n^3+(n-1)^2/4,\quad 4D=(n+1)Q,\quad Q=4n^2-3n+1 .
$$
Indeed $0<D<2y-1$ for large $n$. Here $a'''=D/(D,y^4)$. As $4(D-y)=n^2-1$ and $(Q,n^2-1)\le Q(1)Q(-1)=16$ (writing $Q$ as a polynomial), $(Q,y)\le16$. Thus $a'''\gg n^2$. Conversely $(n+1)/2$ divides $y$ and $D$ for odd $n$, so $a'''\ll n^2$. Since $n'''=\lceil y x''/\sqrt D\rceil\asymp n^{9/2}$, the ratio tends to $4/9$. This sharpens the divisibility test of [R6-X §5.3](../../round6/r6-X/report.md) to the cost in the **actual reduced numerator**.

The local exponent is attained: fix $t\ge5$, $h_0=2^t$, and start at $R=1/(n_0^2-h_0^2)$ with $n_0=h_0 M$, $M$ sufficiently large. At each step with even gap dividing the root, $Y$ is integral, $0<Y-x'<1$, and $Y/(h/2)=2(n/h)^2-1$ is odd. Thus exactly $t$ halvings reach the odd case $h=1$. These are varying finite inputs, not a single infinite example or sharpness of (A) along an orbit.

Infinitely many late runs of ten dependent edges would give unbounded exit positions, proving (A). This argument does not locate the numerator burst inside the original ten edges.

## 5. From breaks to the two sources of growth

Suppose (A) fails. With $X=u_i^2,Y=u_{i+1}$ let $G$ be the finite common positive order in log units of $X-1,Y-1$ as in [R19-X §2](../../round19/r19-X/report.md). Its exact reduced identities give
$$
 2G\ge\log u_i+\log u_{i+1}-2L_i-\log a_i-O(1)
 \ge(1/2)L_i-\log a_i-O(1).
$$
In detail, $D_0=b/d,E_0=n^2/d$ give $D'_0\mid D_0E_0 d$ and $2G\ge\log(D_0E_0,D'_0)$, with parentheses denoting gcd. Now $\log D'_0\ge\log u'-O(1)$ and $\log d\le\log a+2L-\log u+O(1)$. Use $u>2n-1$ and $m>n^{3/2}/2$. Thus every late edge has $G\ge L/40$ since $1/2-4/9=1/18>2/40$.

We use the cover in [R19-X §4](../../round19/r19-X/report.md) based on [Evertse–Ferretti, Theorem 2.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=8), replacing $1/25$ by $1/40$ **only in that section**. For clarity: $N=1024$, $m_*=(N+1)^2$, $\epsilon=10^{-20},\rho=10^{-15}$. Every distinct ratio of grid terms on a break has height at least $G$ by the product formula. The finite saving in the first cover and omitted maximum in shortening now give the respective worst margins
$$
 \frac{24N}{m_*-1}-\frac1{40}+e,\qquad
 -\frac{1/40-12N\epsilon}{m_*-1}+e,\quad
 e=18N\epsilon+2N\rho+10^{-12}.
$$
Both are below $-10^{-9}$. Two-term relations with normalized height $\le10^{-12}L$ remain impossible. The place net, bases, height reset and dimension bounds are unchanged. In particular the count is uniform in the identity of $S$, not a separate uncontrolled constant for each field or support. Do not use the R19 small-intersection propagation estimate with this changed threshold.

For each ordered class pair there are at most $C^{1+|S|}$ late breaks with neither endpoint exceptional. Partition into disjoint eleven-state blocks ignoring a final remainder. Each contains a break among its ten internal edges. A block with no exceptional state thus consumes a different break with both endpoints nonexceptional. This proves (B) without charging an exceptional state twice.

For bounded total class rank, the total number of ordered class pairs in the whole infinite suffix is finite. Taking arbitrarily long windows from a fixed late start therefore gives only finitely many nonexceptional breaks in the suffix for fixed $S$. Beyond the last of them **every** eleven-state block, even without a predetermined alignment, contains an exceptional state. The starting index here may depend on $S$ and the orbit. If $a_i=n_i^{o(1)}$, then $\log a_{i+1}=o(L_i)$ since $L_{i+1}\le3.01L_i$; $H_i=a_{i+1}k_i$ gives the stated tie bound.

## 6. Where a large tied cancellation must come from

Assume subpower reduced numerators and bounded class rank. Enlarge $S$ by 2 and the primes in a fixed basis of the remainder classes. Outside it all orders of $b_i,a_i,k_i$ are even by coprimality and the lcm formula. At each large tie from §5, $J=\sqrt{k_i^{(S)}}>n_i^{\epsilon/4}$ divides $n_i$ and $J^2\mid b_i$: a prime of $k_i$ requires $v_p(b_i)=2v_p(n_i)>0$. Let $t=160$. From
$$
 b_i\mid\operatorname{lcm}(b_{i-t}, n_{i-t}^2,\ldots,n_{i-1}^2)
$$
we have $J\le\sqrt{b_{i-t}}\prod_{j=i-t}^{i-1}(J,n_j)$ by comparing orders. By R19-X (2), $\log\sqrt{b_{i-t}}\le2.005(1.49)^{-160}L_i<\epsilon L_i/8$. Hence at one of the last 160 roots,
$$
 (J,n_j)> n_i^{\epsilon/1280}.
$$
This is an actual short-range overlap in every sufficiently late eleven-state block outside any fixed finite prime set, not just a cumulative cost from an arbitrarily distant history.

For an odd prime of $J$ congruent to 3 modulo 4, if its current root order is the maximum among the last 160 roots and twice that order exceeds the old denominator order, then **at least two** earlier roots there must attain it. Otherwise reducing $p^{2v_p(n_i)}R_{i+1}$ mod $p$ leaves minus two nonzero unit squares, nonzero, impossible because $k_i$ reduces that order. A larger intervening order makes this particular test inapplicable. The arguments give no upper bound ruling out the required overlaps, and do not exclude unbounded class rank.
