SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R14-F · Which prime powers can survive a change of square class?

## Executive verdict

**[PROVED — PAPER] A family-level power bound, not a solution of the subpower problem.** At a genuine change of field, the part of the old divisor $st$ that survives in the next $S$ despite local incompatibility can be large only at the expense of the new lift. The same lift occurs in the denominator of the exact real rounding bound. Cancelling it leaves a lower bound on the *compatible* part, even if the lift was not assumed small.

Here is the test. Write $V,U,Z$ for the three lifts, $n,m$ for the first two roots, $g=(M,n)$, $s=M/g$, $t=n/g$, $L=M'=gst$. Write $[a]$ for rational square class. For each $p^e\parallel st$ keep **the whole power** if both numbers in the appropriate row are squares in $\mathbb Q_p^\times$:
$$
\begin{array}{c|cc}
 &\text{test 1}&\text{test 2}\\ \hline
 p\mid s&UZ&VZ\\
 p\mid t&UZ&-Z
\end{array}
$$
Let $P$ be the product kept, empty product 1. Only square classes, not sizes of $U,Z$, enter these tests. For **every** strict window, in particular with $[V]\ne[U]\ne[Z]$,
$$
 \boxed{\quad m<10g^2P^2,\qquad \frac VU>\frac{\sqrt n}{40P^2}.\quad}       \tag{1}
$$
Consequently $P\le n^{1/4-\epsilon}$ forces $V>U n^{2\epsilon}/40$ **at the input cut**, not at an unspecified future height. Infinitely many such windows on one history give $\limsup\log M_i/\log n_i\ge1+\epsilon$. In a proposed triangle $[V][U]=[Z]$, even keeping every power in $st$ at which **$V$ alone** is locally square gives a valid upper bound on $P$. Thus one can reject a proposed dependence before computing the third lift. Section 2 gives an example where both isolated edges exist and their Hilbert tests pass, but the splice fails. Section 3 gives arbitrarily large genuine windows with $P=1$, three independent classes and both following lifts subpower. Their **first** lift pays. They are different entries.

### Hard Gate, scored separately

|Gate|Verdict|Exact extent|
|---|---|---|
|A. Infinite returns with varying classes|[PROVED — PAPER] for specified structures only|No subpower history can return infinitely often to the sparse split pattern in (1), with arbitrary gaps and no common field. Even without a size hypothesis, a triangle cannot straddle a middle residual with nonsquare reduced numerator; §3 gives longer forbidden dependencies. Not a ban on all triangles or all returns.|
|B. Unconditional power burst|[PROVED — PAPER] for the explicit prime-distribution trigger|Equation (1) and the whole-LCM version (10) below. Neither class change by itself nor mere dependence is proved sufficient.|
|C. All subpower tails impossible|[OPEN]|No proof that a split deficit must occur.|
|D. Genuine infinite rational orbit|[OPEN]|No fixed infinite start. Linked finite windows and an unlinked infinite construction have different quantifiers.|
|E. Decisive Odd U/P separation|[OPEN]|[REFUTED] Proposed separation by the analogous norm symbol alone. It also holds on the captured side, §3.7. This score concerns only the mechanism tested here.|

### Round 14 questions B, D, H

Task 087 names these letters without a separate question text. The answers below state the scope explicitly; the letters are not a second scoring of the gate.

* **B — [OPEN] for unrestricted moving classes; [PROVED — PAPER] for a restricted exclusion.** For any fixed window length, the parity vectors in a window are either independent or admit a nonempty zero-sum subset. If no bounded-span dependence recurs arbitrarily late, every fixed length is eventually independent, so global rank is unbounded. Global rank growth alone does not imply local independence: append successive blocks of fresh basis pairs and their sums. The split test works on both sides of this distinction. On a subpower tail, every sufficiently late changing window needs $P\ge n^{1/4-o(1)}$, even for a new independent direction. For a short dependence containing the final pair, the first-column test can be expressed in preceding classes. A triangle also needs the middle denominator and first-class conditions of §3.3.
* **D — [OPEN] for eliminating the last adjacent-match possibility and for a general moving-field bound.** No elimination of a same-class transition is claimed here. Even after an exceptional match, the first genuinely changing pair must obey (10), but nothing forces its split part to be too small. [REFUTED] The proposed reduction of archimedean height to little-oh of the largest individual archimedean height by balancing distinct quadratic characters. The all-sign lower bound is sharp. Rational elimination retains the carry but not a rational carry grid. No return to a fixed field or conjectural inequality is used to bridge this gap.
* **H — [PROVED — PAPER] for a new cross-time test, not a general rigidity theorem.** The useful extra datum is the simultaneous divisibility by the old $st$ and the next $s'$, filtered by two local square tests **before** the real size comparison. This is stronger than just requiring neighboring norm symbols. [OPEN] There is no implication here from rank growth alone to a burst, or from the analogous Odd identities to a forced miss at 13.

The scope is the original rational dynamics. “Proved” below means a mathematical argument given here, not external review, formal verification or a claim of priority.

## 1. Joint conjugation and the exact real cost

### 1.1 Domain and coordinates [PROVED — PAPER]

Take a strict ordinary square-greedy suffix with $n_0\ge8$, rational input $\xi>0$ and fixed $D$ with $\operatorname{den}(\xi)\mid D^2$. Define
$$
 R_i=\xi-\sum_{j<i}n_j^{-2},\quad x_i=R_i^{-1/2},\quad n_i-1<x_i<n_i,\quad
 M_i=\operatorname{lcm}(D,n_0,\ldots,n_{i-1}),\quad V_i=M_i^2R_i.
$$
Equality at the affordable endpoint stops; it is not a strict cut. All the lifts are positive integers on the stated windows, and $[V_i]=[R_i]$. We use a prime for the next cut, not a derivative. In addition to the executive notation write $h=(L,m)$, $S=L/h$, $T=m/h$, $\ell=n_{i+2}$, $W=V_{i+3}$. Direct subtraction gives
$$
 \begin{aligned}
 &n=gt,\quad M=gs,\quad (s,t)=1,\quad L=Mt=ns=gst,\quad U=t^2V-s^2,\\
 &m=hT,\quad L=hS,\quad (S,T)=1,\quad M''=LT,\quad Z=T^2U-S^2.
 \end{aligned}                                                       \tag{2}
$$
In particular $st\mid L$, $(t,U)=1$. Since $R'<(n-1)^{-2}-n^{-2}<4/n^3$, $m>n^{3/2}/2$. Also $M_i=x_i\sqrt{V_i}$; thus subpower LCM means $V_i=n_i^{o(1)}$. At a strict cut $m\le L\le n^2\sqrt V$ (the integer $L$ is at least $x'$). This converts subpowers at a fixed number of following cuts to subpowers of $n$ on such a tail.

Set
$$
 H=\sqrt{n^2-x^2}=g\sqrt{U/V},\qquad Q=n/H=t\sqrt{V/U},\qquad
 u=\frac{n+x}{n-x},\quad w=\frac{n+x}{H},\quad w^2=u .
$$
Here $Q$ is irrational precisely on a class change. For a nonsquare $V$, $u>1$ has quadratic norm 1, not necessarily integral. Its trace and a second identity, by subtraction of squares, are
$$
 u+u^{-1}=2+\frac{4s^2}{U},\qquad
 (u+u^{-1})^2-4=\frac{16V(st)^2}{U^2}.                            \tag{3}
$$
We distinguish inversion of $u$ from a sign change of $H$ or $Q$.

### 1.2 Exact sign tables [PROVED — PAPER]

Represent positive rational classes by their vectors of valuation parities. Let the selected vectors be $c_r$, of rank $d$, written in a basis of their span. Adjoin the positive square roots of representatives of the basis. This gives degree $2^d$: inductively the previously adjoined root monomials form a basis of separate sign characters. If a new independent rational radical lay in that field, each sign change would take it to itself or its negative, so by comparing basis coefficients it would be a rational multiple of a single monomial, a dependence. Adjoining it therefore doubles the degree, and both signs extend each old embedding. This also proves the asserted eigenbasis by induction. All embeddings are real. For $z\in\mathbb F_2^d$ write $\chi_r(z)=(-1)^{z\cdot c_r}$. Then
$$
 x_r\mapsto\chi_r x_r,\qquad u_r\mapsto u_r^{\chi_r},\qquad
 \prod_r X_r^{a_r}\mapsto\prod_r X_r^{a_r\chi_r}\quad(X_r=u_r^{b_r}).
$$
On including the next radical, $H_r,Q_r$ acquire sign $\chi_r\chi_{r+1}$ and $w_r$ maps to $\chi_r\chi_{r+1}w_r^{\chi_r}$, since $(n+x)(n-x)=H^2$. Passing to any larger multiquadratic compositum repeats the rows equally. A rational class gives a constant character, not an extra independent inversion.

For two distinct nonzero classes the exact rows are as follows; $a,b$ are signed real log weights, including the exponents.

|$\chi_1$|$\chi_2$|log of absolute value|sign of $Q_1$ for neighbors|
|---|---|---|---|
|+|+|$a+b$|+|
|+|−|$a-b$|−|
|−|+|$-a+b$|−|
|−|−|$-a-b$|+|

If $c_3=c_1+c_2$ with $c_1,c_2$ independent:

|$\chi_1$|$\chi_2$|$\chi_3$|log of absolute value|$(\chi_1\chi_2,\chi_2\chi_3)$|
|---|---|---|---|---|
|+|+|+|$a+b+c$|$(+,+)$|
|+|−|−|$a-b-c$|$(-,+)$|
|−|+|−|$-a+b-c$|$(-,-)$|
|−|−|+|$-a-b+c$|$(+,-)$|

For a sole four-term relation the rows are exactly
$$
\begin{array}{rrrr|l}
 +&+&+&+&a+b+c+d_4\\
 +&+&-&-&a+b-c-d_4\\
 +&-&+&-&a-b+c-d_4\\
 +&-&-&+&a-b-c+d_4\\
 -&+&+&-&-a+b+c-d_4\\
 -&+&-&+&-a+b-c+d_4\\
 -&-&+&+&-a-b+c+d_4\\
 -&-&-&-&-a-b-c-d_4
\end{array}
$$
For a sole $k$-term relation take each of the first $k-1$ signs freely and the last equal to their product. With more relations take precisely the sign vectors whose product on **each** relation is $+1$: the image has dimension $d$ and is the orthogonal complement of the relation space. Thus the premise that distinct classes prevent simultaneous inversion needs correction. It is possible iff **every** relation has even weight. The obstruction to cancellation below is the presence of *all the other embeddings*, not the absence of one particular row.

### 1.3 Sharp lower bound [PROVED — PAPER]

Combine equal characters first. For nonzero distinct characters let $a_r$ be the resulting real coefficients (for a monomial, signed multiples of $\log X_r$ in the chosen positive embedding). Put $F(z)=\sum_r a_r\chi_r(z)$. A nonzero character sums to zero by pairing $z$ with a translate flipping it. Applying this also to each product of two distinct characters gives
$$
 \mathbb E F=0,\quad \mathbb E(F\chi_r)=a_r,\quad
 \mathbb E F^2=\sum_r a_r^2,\qquad \mathbb E=2^{-d}\sum_{z\in\mathbb F_2^d}.
$$
Therefore the normalized archimedean part of the absolute logarithmic height is exactly
$$
 h_\infty=\mathbb E\max(0,F)=\tfrac12\mathbb E|F|
 \ \ge\ \tfrac12\max_r |a_r|.                                       \tag{4}
$$
Also $\max_z|F(z)|\ge(\sum a_r^2)^{1/2}$. For a maximizing index $j$, equality in (4) requires and suffices that $\chi_j F$ never has the sign opposite to $a_j$ (ignore zero terms), by equality in the triangle inequality. For the pair $h_\infty=(|a+b|+|a-b|)/4=\max(|a|,|b|)/2$. For the triangle it is the sum of the four absolute entries divided by 8, e.g. $3|a|/4$ at $a=b=c$. The factor $1/2$ is sharp already for a single term. A prescribed balanced choice of signs only changes coefficients or permutes the rows. Choosing unrelated exponents at different embeddings is not taking the height of one product.

In particular different nontrivial characters cannot yield a multiplicative identity with nonzero individual log weights. Nor can they yield height strictly below the largest **individual archimedean height**, even by a constant factor. Finite height contributions to the usual affine height are nonnegative. If a rational factor contributes a constant $a_0$, the zero-mean formula need not hold: instead $\mathbb E|a_0+F|\ge\max(|a_0|,\max |a_r|)$ by the same projections, and $h_\infty=(\mathbb E|a_0+F|+a_0)/2$. A negative rational shift can suppress the positive part, not the absolute logs at all embeddings. In a product with norm-one factors the denominator of the rational norm carries at least the compensating negative mean when it is negative (equivalently use the product formula, obtained by taking the rational norm and factoring numerator and denominator). Repeated characters admit within-character cancellation; (4) makes no assertion about the separate terms of such a group. This ends the joint-log approach; it is not an impossibility theorem for nonlinear auxiliary functions.

## 2. Elimination without losing the ceiling or the LCM

### 2.1 Three exact carries and the iterated resultant [PROVED — PAPER]

Write $X_j=M_j^2/V_j=x_j^2$ locally in this section only. The polynomial of $x_j$ is $z^2-X_j$ and that of the positive carry $d_j=n_j-x_j$ is
$$
 f_j(d)=d^2-2n_j d+E_j,\qquad E_j=n_j^2-X_j=g_j^2 V_{j+1}/V_j .
$$
These are minimal for nonsquare $V_j$; in a rational case use the indicated positive root and its linear factor, not a fictitious extra embedding. The quadratic trace and norm of the carry are $2n_j,E_j$. For $j=i,i+1,i+2$ the complete test is
$$
\begin{array}{c|c|c}
\text{root}&\text{scaled constant term}&\text{strict interval}\\ \hline
n &Vn^2-M^2=g^2U&0<g^2U<(2n-1)V\\
m &Um^2-L^2=h^2Z&0<h^2Z<(2m-1)U\\
\ell &Z\ell^2-(LT)^2=g_{i+2}^2W&0<g_{i+2}^2W<(2\ell-1)Z
\end{array}                                                        \tag{5}
$$
Indeed $f_j(0)>0>f_j(1)$ and $f_j$ decreases on $[0,1]$; its other root is $n_j+x_j>1$. Equivalently $(n_j-1)^2<X_j<n_j^2$. These tests with (2) and its next translate are **necessary and sufficient**, not rounded approximations: recompute each gcd, then the next LCM and positive lift. They include the case $n_j\mid M_j$. The strict upper and lower signs cannot be dropped.

The elimination kernel is $B_n(z,y)=(n^2-z^2)y^2-n^2z^2$. Its two evaluations at $\pm x$ give
$$
 \operatorname{Res}_z(z^2-X_i,B_n)
 =((n^2-X_i)y^2-n^2X_i)^2
 =\left(\frac{g^2}{V}\right)^2(Uy^2-L^2)^2.                         \tag{6}
$$
Here we use the resultant as the leading coefficient of the first polynomial to the degree of the second times the product of the second over roots with multiplicity. In general input $c(z^2-X_j)^e$ gives $c^2 E_j^{2e}(y^2-X_{j+1})^{2e}$. In particular after two eliminations the output is
$E_i^4 E_{i+1}^4(z^2-X_{i+2})^4$; after three it is $(E_iE_{i+1}E_{i+2})^8(z^2-X_{i+3})^8$. No scalar vanishes on a strict window. The growing multiplicity is just the two preimage signs at each step, not a count of independent Galois characters. Removing it and using (5) recovers the exact branch. At a strict evaluation cut the value at its ceiling is nonzero, but is only a power of the next carry norm times the displayed scalar. At an exact endpoint it is zero and the history stops; strictness of the preceding cuts alone does not exclude this case. See the regression with $D=336$, initial lift 2255 and roots $8,16,48,336$.

For a direct comparison with clearing a whole prefix, let $D_r=\prod_{j=i}^{i+r-1}n_j^2$ and $F_r=\sum_{j=i}^{i+r-1}n_j^{-2}$ for this calculation only. From $X_{j+1}=n_j^2X_j/E_j$ we get $\prod_{j=i}^{i+r-1}E_j=D_r X_i/X_{i+r}=D_r(1-X_i F_r)$. The unnormalized resultant after $r$ steps is therefore exactly
$$
 \big[D_r\{(1-X_i F_r)z^2-X_i\}\big]^{2^r}.
$$
In particular the normalized polynomial carries just one quadratic condition. Ignoring the scalar $D_r$ while retaining the $2^r$-th power would give a spurious denominator gain. This calculation does not discard the intermediate inequalities in (5).

### 2.2 What replaces the rational carry grid? [PROVED — PAPER]

With $Q$ irrational set
$$
 Y=n^2/H-H/2=\frac{g(2Vt^2-U)}{2\sqrt{VU}},\qquad
 Y^2-x'^2=H^2/4,\qquad x'=nx/H .
$$
These follow by squaring. Since $H^2<2n$ and $x'>n^{3/2}/2$,
$0<Y-x'=H^2/(4(Y+x'))<1/(2\sqrt n)$. Thus $-1/(2\sqrt n)<m-Y<1$; its sign is **not** fixed. The minimal polynomial of $Y$ is $z^2-g^2(2Vt^2-U)^2/(4VU)$. The trace and norm of $m-Y$ are $2m$ and $\mathcal D/(4VU)$, with
$$
 \begin{aligned}
 \mathcal D
 &=\operatorname{Res}_z(4VU z^2-g^2(2Vt^2-U)^2,z-m)\\
 &=4VU m^2-g^2(2Vt^2-U)^2
 =4Vh^2 Z-g^2U^2 \ne0.
 \end{aligned}                                                       \tag{7}
$$
The last identity uses $Um^2=L^2+h^2Z$, $L=gst$, $s^2=Vt^2-U$. Nonvanishing is by the irrationality of $Y$, not by the sign of the real carry. The exact size comparison is
$$
 \frac{(g,h)^2}{4VU(m+Y)}
 \le |m-Y|=\frac{|4Vh^2Z-g^2U^2|}{4VU(m+Y)}<1.                       \tag{8}
$$
Indeed $(g,h)^2\mid\mathcal D$. The other conjugate costs $m+Y\asymp m$, so even at subpower $V,U$ the integrality floor without the gcd is only $m^{-1-o(1)}$. More pointedly, if $g,h,V,U,Z$ are subpower of $m$, the nonzero numerator in (8) is between 1 and $m^{o(1)}$; a discrepancy of order $m^{-1+o(1)}$ is exactly consistent with both bounds. This is a balance calculation, not an assertion that such windows exist arbitrarily far out. Dividing by $h^2$ in the original integer carry gives *exactly* $Z$, not an extra unspent factor.

At the second edge form $\widetilde Y,\widetilde{\mathcal D}$ by shifting $(n,m,g,h,V,U,Z)$ to $(m,\ell,h,g_{i+2},U,Z,W)$. If the three classes are pairwise distinct then $[VU],[UZ]$ are distinct nonzero characters, even in the dependent triangle. The sign pairs of the centers are all four rows of the pair table, also the last column of the triangle table. In their degree-four field the norm of the joint discrepancy is
$$
 N\big((m-Y)(\ell-\widetilde Y)\big)
 =\left(\frac{\mathcal D\,\widetilde{\mathcal D}}{16VU^2 Z}\right)^2 .
$$
In a larger compositum raise this norm to the relative degree. More generally, in degree $2^d$ with all edges irrational, the norm of a product of such factors is the product of the individual quadratic norms each to $2^{d-1}$, even for dependent or repeated center characters. This follows by counting both signs of **each** character in the full product. For clarity, the archimedean height of the two-factor product in the independent case is
$\frac14\sum_{\sigma,\tau=\pm1}\log^+|(m-\sigma Y)(\ell-\tau\widetilde Y)|$, not the log of the favored factor. Thus this particular multiplied resultant just repeats (8); there is no extra degree saving.

[EXACT COMPUTATION] At $(D,V)=(23,8)$ the successive roots are $9,19,375$, lifts $8,119,110,29$ and $\mathcal D=-10641$. At $(3381,8)$ the first two $\mathcal D$ are $35542751,34960670496$. Both signs occur with the true strict ceiling. This rules out treating the quadratic norm as a positive rational carry.

### 2.3 A retained divisor yields a power bound [PROVED — PAPER]

Call $a\ne0$ split at $p$ if it is a square in $\mathbb Q_p^\times$, **including** the case of trivial rational class. Explicitly the order must be even and the unit part a square modulo odd $p$, or $1\bmod8$ at 2. Necessity follows by squaring; for sufficiency lift a unit root by adding a multiple of $p^j$ at precision $p^j$ for odd $p$ (the derivative is invertible). At 2, starting at precision 8, adding $2^{j-1}$ toggles the next bit of the square modulo $2^{j+1}$ for $j\ge3$. The roots converge and the even valuation is restored by scaling. In particular if $b\equiv Z\bmod p^{2a}$ and $2a>v_p(Z)+2\,\mathbf1_{p=2}$, then $b/Z$ is a local square. The comparison is **after** dividing out the common order.

Put $G=(st,S)$, let $G_+$ be its part on the primes kept in $P$, and $G_-=G/G_+$. We prove
$$
                G_-^2\mid 4Z,\qquad S\le gG,\qquad G_+\mid P.         \tag{9}
$$
For $p^a\parallel G$, $Z\equiv T^2U\bmod p^{2a}$. In addition, substitute the previous edge **before reducing**:
$$
 Z=(Tt)^2V-(Ts)^2-S^2
 \equiv
 \begin{cases}
 (Tt)^2V & p\mid s,\\
 -(Ts)^2 & p\mid t
 \end{cases}\pmod {p^{2a}} .
$$
Exactly one of the cases applies, and each congruence has precision $2a$, not just radical precision. If $2a>v_p(Z)+2\,\mathbf1_{p=2}$, both tests in the executive table now follow, since replacing a ratio by a product changes it by a square. This proves the first divisibility for **all** primes, including ramification and the possible extra bit of the divisor at 2. Second, $S\mid gst$ by the actual LCM; at each prime the order in $S/(st,S)$ is at most that in $g$. The last assertion is by definition.

Now (5) gives
$$
 \frac{S^2}{Z}=\frac{x'^2}{m^2-x'^2}>\frac{(m-1)^2}{2m-1}>\frac{2m}{5}.
$$
The last inequality is $m^2-8m+5>0$ for $m\ge8$. But (9) gives $S^2/Z\le4g^2G_+^2$. Therefore $m<10g^2G_+^2$. Use $m>n^{3/2}/2$ and $g^2<2nV/U$ from (5) to prove (1), in fact with $G_+$ in place of $P$. Nothing about $Z$ being small was needed. A test based on **only the outer classes** is possible by dropping the first column and keeping more primes. The two-column test retains both constraints, not an assertion that they are independent at every prime.

There is also a middle-cut bound. For any integer $B_0>0$ let $B_0[a]$ denote its full prime-power part split at $a$, i.e. the product of $p^e\parallel B_0$ for which $a$ is split at $p$. With $P_L=L[UZ]$ one has
$$
                m<10P_L^2.                                         \tag{10}
$$
Apply only the first congruence to each $p^a\parallel S$, without intersecting with $st$. The nonsplit part squared divides $4Z$, and the remaining part divides $P_L$. Use the same strict real bound. Thus if $P_L\le L^{1/2-\delta}$ for fixed $0<\delta<1/2$, then $M_{i+1}=L>(m/10)^{1/(1-2\delta)}$. This is a burst at the middle height, not a conclusion about the size of $Z$.

For (1) with $0<\epsilon\le1/4$ the triggered inequality gives
$M_i>(n-1)n^\epsilon\sqrt{U/40}$. Along an infinite strict orbit $n_i\to\infty$, so the limsup assertion follows. Changing the fixed seed for measuring exponents changes the two LCMs by bounded factors: each divides the other times its own seed. The local tests themselves use the declared scale. On a subpower tail the bounds become
$$
 G_+\ge n^{1/4-o(1)},\qquad L[UZ]>\sqrt{m/10}.
$$
This is a requirement on which primes carry the overlap, not just on the size of $(st,S)$. In particular if a proposed dependence on any set of cuts contains the last two indices of a consecutive pair, replace $[UZ]$ in the first column and in (10) by the product of the **other** classes of the relation. No pair of equal classes or bounded class list is needed.

### 2.4 An inadmissible splice and a genuine triangle

[EXACT COMPUTATION] At $(M,V)=(66,10)$ the data are $(n,g,s,t,L,U)=(21,3,22,7,462,6)$. An isolated edge from $(18,6)$ has $(m,h,S,T,Z)=(8,2,9,4,15)$. Thus both edges of the class pattern $10,6,15$ exist, and the middle lift agrees. The middle numerator on the first path is 1 after reduction, so the numerator test below does not exclude it. But for this triangle $[UZ]=[10]$. At 2 the order of 10 is odd, at 7 it is $3\bmod7$, and at 11 it is $-1\bmod11$, both nonsquares. These exhaust $st=154$. Hence $P=1$ and $m<90$ would be necessary, whereas $462/\sqrt6>90$. In fact the actual $m=189$ gives $Z=2$. This rejection uses the preceding LCM, not a missing Hilbert symbol on the isolated edges.

Conversely $(D,V)=(3381,8)$ gives a genuine linked triangle:

|cut|$M_j$|$V_j$|$n_j$|$g_j$|$s_j$|$t_j$|
|---|---:|---:|---:|---:|---:|---:|
|0|3381|8|1196|23|147|52|
|1|175812|23|36660|156|1127|235|
|2|41315820|46|6091686|6|6885970|1015281|

The next lift is $10571306$. Here $[2][23]=[46]$, both $Q$'s are irrational, $P=G_+=49$ and $V_j^{10}<n_j^3$ for the three displayed inputs. A finite exponent bound is **not** a subpower asymptotic. Replacing the first $g=23$ by 1, hence starting at $(147,8)$, preserves $s,t,U$ but gives $(L,m,Z)=(7644,1594,2123)$, not the triangle. Both histories use exact gcds. The lost factor 23 has a necessary role in §3.3.

## 3. Valuations, reciprocity, rank and the limits of the test

### 3.1 Exact prime transport [PROVED — PAPER]

Fix $p$ and put $a=v_p(V)$, $b=v_p(U)$, $c=v_p(s)$, $d=v_p(t)$, $e=v_p(M)$, $f=v_p(n)$. Then
$$
 v_p(g)=\min(e,f),\quad c=(e-f)_+,\quad d=(f-e)_+,\quad
 v_p(L)=\max(e,f).
$$
Write $V=p^a u$, $s=p^c r$ with $p$-unit $u,r$. The following determines the parity as well as the full order.

|case|$b$ and precision|
|---|---|
|$d>0$ (new layer)|$c=0,\ b=0,\ U\equiv-s^2\bmod p^{2d+a}$|
|$d=0,\ a<2c$|$b=a$, unit part $t^2u-p^{2c-a}r^2$|
|$d=0,\ a>2c$|$b=2c$, unit part $p^{a-2c}t^2u-r^2$|
|$d=0,\ a=2c$|$b=a+v_p(t^2u-r^2)$, with no truncation|

These are just the orders of the two terms in (2), including the tie. When $e=f$, including $p\nmid Mn$, one has $c=d=0$; a positive $a$ is lost and a unit may create new factors. For $p=2$ in the tie, $t,r$ are odd and $t^2u-r^2\equiv u-1\bmod8$: the extra order is 1 for $u\equiv3,7$, 2 for $u\equiv5$, at least 3 for $u\equiv1$, then determined by the same exact difference. At a dyadic record $U\equiv-1\bmod4$, even $-1\bmod8$ when $2d+a\ge3$. No uniform parity is assigned to an unresolved equal-order difference.

Put $A=\operatorname{sf}(V)$, $B=\operatorname{sf}(U)$, $C=\operatorname{sf}(Z)$, where $\operatorname{sf}$ keeps primes of odd order. In particular:

* $p\mid B,\ p\nmid A$ forces $d=0,\ 2c=a<b$. For odd $p$, $t^2u\equiv r^2\bmod p$, hence $(A/p)=+1$ even if $p$ divided the old square factor. If $p\nmid V$ as well, then $p\nmid st$. It is **$V$**, not $-s^2$, that is forced square modulo a fresh odd prime in this last case. For example $V=7,s=19,t=8,U=87$ creates 3, and $-19^2$ is nonsquare modulo 3.
* $p\mid A,\ p\nmid B$ implies $(-B/p)=+1$ for odd $p$: either the record case or the square term has smaller order, since $a$ is odd.
* $p\mid A,B$ forces $a=b<2c$, $d=0$. At odd $p$ this gives a square unit modulo $p$ on multiplying the two **integer quotients** $A/p$ and $B/p$. Equivalently $\left(\frac{(A/p)(B/p)}{p}\right)=1$. The Legendre symbol of $A$ itself at a shared prime is zero, not $+1$.

### 3.2 Hilbert and reciprocity calculation [PROVED — PAPER]

Use $(a_0,b_0)_p=+1$ when $X^2=a_0Y^2+b_0Z_0^2$ has a nonzero local solution, and $-1$ otherwise. The rational solution $(s,t,1)$ gives $(V,-U)_p=1$ at every place, including infinity. Here are explicit formulae and their justification so no local-to-global theorem is needed. Write $a_0=p^\alpha u$, $b_0=p^\beta v$ with unit parts $u,v$, reducing exponents modulo 2 by square scaling. For odd $p$ write $\chi_p$ for the Legendre symbol on units. Then
$$
\begin{split}
 (a_0,b_0)_p
 &=(-1)^{\alpha\beta(p-1)/2}\chi_p(u)^\beta\chi_p(v)^\alpha,\quad p>2,\\
 (a_0,b_0)_2
 &=(-1)^{\,E(u)E(v)+\alpha F(v)+\beta F(u)},\quad
 E(u)=(u-1)/2,\quad F(u)=(u^2-1)/8\quad\bmod2 .
\end{split}                                                        \tag{11}
$$
For odd $p$ and two units, the sets of squares and $u$ times squares plus $v$ each have $(p+1)/2$ elements and meet. With $Z_0=1$ this gives a solution modulo $p$ with some nonzero derivative, hence a lift by changing that coordinate one digit at a time. With one odd order, primitivity forces the other unit to be square modulo $p$, sufficient by lifting with the odd-order coordinate set to zero. With both orders odd one has $p\mid X$, and $uY^2+vZ_0^2=0\bmod p$ requires $-uv$ square, sufficient by taking $X=0$ and lifting the unit ratio. These four cases give the first line.

For 2 the exact acceptance table after removing squares is:

|$(\alpha,\beta)$|condition for $+1$|
|---|---|
|$(0,0)$|$u\equiv1\bmod4$ or $v\equiv1\bmod4$|
|$(1,0)$|$v\equiv1$ or $v+2u\equiv1\bmod8$ (both tests modulo 8)|
|$(0,1)$|$u\equiv1$ or $u+2v\equiv1\bmod8$ (both tests modulo 8)|
|$(1,1)$|$u+v\equiv0,2\bmod8$|

Indeed take a primitive integral solution. With two units exactly two coordinates are odd, giving the first necessity modulo 4. Conversely use an odd variable on a coefficient $1\bmod4$ and an even variable 0 or 2 on the other to obtain $1\bmod8$. In the mixed case $X$ and the variable on the odd coefficient must be odd or primitivity fails modulo 4; the remaining square contributes 0 or 2 times the unit modulo 8. With both orders odd write $X=2W_0$ and divide by 2: $2W_0^2=uY^2+vZ_0^2$ with $Y,Z_0$ odd. This gives the last row, and conversely choose $W_0=0,1$ accordingly. In each case a unit-coefficient odd variable lifts by toggling square bits as in §2.3. Substitution of residues $1,3,5,7$ gives $(E,F)=(0,0),(1,1),(0,1),(1,0)$ respectively, proving the dyadic formula (all 64 cases are checked).

Both lines are symmetric and multiplicative in each argument: parity of the order is additive, and the two unit characters at 2 are additive modulo 2 on products by expansion. Also $(a_0,-a_0)_p=1$ by $(0,1,1)$. Thus the actual edge condition is
$$
       (A,-B)_p=1,\qquad (A,B)_p=(A,-1)_p,                          \tag{12}
$$
not $(A,B)_p=1$ in general. For instance $(M,V)=(18,3)$ gives $U=39$, $(3,39)_3=-1$ and $(3,-39)_3=1$. At odd primes the three nontrivial cases of (12) are exactly the character tests in §3.1. At infinity $A,B>0$ causes no obstruction.

For explicit quadratic reciprocity let $d_0=(A,B)$ here denote the **integer gcd**, $a_1=A/d_0$, $b_1=B/d_0$, and use subscript $o$ for odd part. The odd-prime tests imply the Jacobi products
$$
 \left(\frac{-B}{(a_1)_o}\right)=
 \left(\frac{A}{(b_1)_o}\right)=
 \left(\frac{a_1b_1}{(d_0)_o}\right)=1,                            \tag{13}
$$
with value 1 at denominator 1. For $p\mid d_0$ the discarded factor $(d_0/p)^2$ is a square unit. To see exactly what reversing these tests contributes, for coprime odd positive $r,q$ the reversal sign is $(-1)^{E(r)E(q)}$; the supplements for $-1,2$ are $(-1)^{E(q)},(-1)^{F(q)}$. Here is a short proof. For an odd prime $p$ replace the multiples $ju$, $1\le j\le(p-1)/2$, by their least absolute representatives. Their magnitudes permute the half interval since $j\not\equiv -k$ there. Products give $u^{(p-1)/2}\equiv(-1)^N$ for $N$ negative signs. This power equals the square character: multiplication permutes the nonzero residues, giving $u^{p-1}=1$, and the half power equals 1 on exactly the $(p-1)/2$ nonzero squares by the polynomial root bound. Counting negatives for $-1,2$ gives $(p-1)/2$ and $(p-1)/2-\lfloor p/4\rfloor$, respectively. For odd positive $u$, summing the signed representatives modulo 2 gives $N\equiv\sum_j\lfloor ju/p\rfloor\bmod2$ (each negative adds one more subtraction of $p$). For distinct odd primes $p,q$ the two floor sums count opposite sides of $qj=pk$ in the rectangle $1\le j\le(p-1)/2,\ 1\le k\le(q-1)/2$ with no equality. This proves reciprocity, and multiplication extends it to coprime odd denominators.

In particular multiplying (11) over the odd primes for $(A,-B)$ gives $(-1)^{E(u)E(v)+\alpha F(v)+\beta F(u)}$ with $A=2^\alpha u$, $-B=2^\beta v$. To check also shared factors, expand by multiplicativity into pairs of generators $-1,2,$ odd primes. Two different odd primes give the reversal sign; a repeated prime gives $(-1)^{(p-1)/2}$, a pair with $-1$ or 2 gives the corresponding supplement. Pairs entirely in $\{-1,2\}$ here have first entry 2 and sign $+1$. These give exactly the displayed exponent. Thus the combined reciprocity sign agrees with the dyadic test; it does not yield an extra independent charge on every edge.

### 3.3 What a dependent triangle must pay [PROVED — PAPER]

Suppose $[V][U]=[Z]$ with $A,B,C$ nontrivial and distinct. Apply (12) twice **at the same place**:
$$
 1=(B,-C)_p=(B,-AB)_p=(B,-B)_p(B,A)_p=(A,B)_p=(A,-1)_p .
$$
Thus **no prime $3\bmod4$ divides $A$**. At 2 the odd part of $A$ must be $1\bmod4$, already implied. This conclusion concerns the *first* class, not the other two. More generally, if a relation predicts $[Z]=[U]\prod_j [D_j]$, then $\prod_j(B,D_j)_p=1$ at each place. This test only uses the predicted product, not a recurrence of any one field.

There is a separate constraint on the **actual LCM**. Take $p\mid B$, so $b=v_p(U)$ is odd, and put $c'=v_p(S)$. At an odd input order $b$ the comparison of $b$ with $2c'$ cannot tie; a record also makes the outgoing order even. Therefore $v_p(Z)$ is odd iff $2c'>b$.

* If $p\mid A$, then $a=b<2c$, and $p\nmid C$, so $2c'<b$. Thus $v_p(L)\ge c>b/2$ and $v_p(h)=v_p(L)-c'\ge v_p(g)+1$.
* If $p\nmid A$, then $a=2c<b$, $d=0$ and $p\mid C$, so $2c'>b$. Since $S\mid L= gst$, $v_p(g)\ge (b+1-a)/2$ and again $v_p(L)>b/2$.

These assertions include 2. In particular
$$
       B/(A,B)\mid g,\qquad
       \operatorname{num}(R')=\frac{U}{(U,L^2)}\text{ is a square}.   \tag{14}
$$
Here the parentheses without a place denote gcd. Every odd-order prime of $U$ is actually in the reduced **denominator** of $R'$. The two cases pay through different divisors: it is false that every such prime must divide $S$. At $D=4326$ the lifts $2,14,847$ have shared prime 2 and $S=16583$ odd. At $D=3381$ the new prime 23 must divide $g$; it does not at $D=147$. No comparison of archimedean heights gives (14).

### 3.4 Local rank and an obstruction beyond triangles [PROVED — PAPER]

One can see the numerator obstruction directly and extend it. For any cut $j$ with $v_p(R_j)>0$ odd, the two neighbors, when present, have even order: add $1/n_{j-1}^2$ going back, subtract $1/n_j^2$ going forward. Each added term has nonpositive even order, so dominates. If $p\equiv3\bmod4$, the same holds at distance **two** in both directions. Indeed the two reciprocal squares there occur with the same sign. Their sum has the lesser order, also in a tie: cancellation of two unit squares modulo $p$ would make $-1$ a square. Hence the $p$-parity coordinate isolates $[R_j]$ throughout this five-cut window. No relation inside the window can contain that term. This excludes returns of such dependent patterns even with arbitrarily high lifts. The distance-two argument does not extend just by counting terms: three unit squares can sum to zero modulo 3.

More generally if a block contains $r$ cuts each admitting an odd-order coordinate absent at the other selected cuts, its rank is at least $r$ by projection. In particular every first occurrence of an odd prime-order coordinate not present in the preceding span raises the running rank by one. There is no deduction of positive density of such coordinates. Likewise, whenever a new odd-order prime is absent from the old lift and $M$, it is absent from $st$ by §3.1 and from $L$, hence gives a positive odd order in $R'$. A new class prime is not necessarily new to the LCM; (14) exploits precisely that distinction.

[EXACT COMPUTATION] $(D,V)=(17,5)$ gives lifts $5,31,879,2591,5658079$, roots $8,25,115,1537,50530$ and 3-orders of the residuals $0,0,1,0,0$. All 16 subsets involving the center fail the square-product test. This is a local rank statement, not a bound on rank over an infinite history.

### 3.5 Genuine independent-class windows: the power trigger is nonempty [PROVED — PAPER]

Here is a family with $P=1$, both $s,t$ unbounded, and the two following lifts subpower. It neither postulates a desired factorization of the next gcd nor changes the seed inside a window.

Choose $j\ge1$, $t=17^j$, $s=3^k$, $k\equiv19\bmod24$. Choose $b>5$ with
$$
 b\equiv1\bmod15,\qquad b\equiv0\bmod7,\qquad
 b^2+1\equiv-9^k\bmod t^2 .
$$
Indeed $9^k\equiv15\bmod17$ since $9$ has order 8 and $k\equiv3\bmod8$. Start at $b=1\bmod17$ and lift using the unit derivative. Combine the coprime moduli by the elementary Chinese remainder construction (sum each residue times a multiplier that is 1 at that modulus and 0 at the others, using modular inverses). Put
$$
 U=b^2+1,\qquad Z=b^2-24=U-25,\qquad V=(s^2+U)/t^2 .
$$
Take $j\to\infty$, $k$ sufficiently large that $\log(bt)=o(\log s)$; without further congruences a positive representative $b\le105t^2+6$ and $k=19+240j^2$ suffice. The square characters on the indicated units are
$$
 \begin{array}{c|rrr}
       &V&U&Z\\ \hline
  3&-&-&+\\
  5&+&-&-\\
  7&-&+&+
 \end{array}                                                       \tag{15}
$$
For 3 use $s\equiv0$; for 5 use $9^k\equiv4$; for 7 use $9^k\equiv2$. Division by $t^2$ has no effect. Reading minus as 1 gives rank three: the last row isolates the first column, the first then determines the second, the second the third. Also $U\equiv2$, $Z\equiv11\bmod17$ with $2$ square and 11 nonsquare modulo 17. Thus $UZ$ is nonsplit at **both** 3 and 17, exhausting $st$. In particular $P=1$.

For this one entry use the explicit norm-one number $\varepsilon=2b^2+1+2b\sqrt U$. Form
$$
       g+T\sqrt U=(5+\sqrt U)\varepsilon^r
$$
at the first nonnegative integer $r$ with $g>stZ$. The positive integer coefficients grow without bound and $g^2-UT^2=-Z$. Multiplication has integral matrix of determinant 1, so $\gcd(g,T)=\gcd(5,1)=1$. At the preceding index $g_0\le stZ$, $T_0\sqrt U=\sqrt{g_0^2+Z}\le g_0+\sqrt Z$. Hence $g\le(2b^2+1)stZ+2b\sqrt U(stZ+\sqrt Z)=s^{1+o(1)}$ and $g>s$.

Start $D=M=gs$, $\xi=V/M^2$. The proposed first root $n=gt$ satisfies
$$
 0<n-x=\frac{gtU}{\sqrt{s^2+U}(\sqrt{s^2+U}+s)}=s^{-1+o(1)}<1
$$
eventually, and $(M,n)=g$. Its actual output is $(L,U)=(gst,U)$. The next proposed root $m=stT$ has
$$
 0<m-x'=\frac{stZ}{\sqrt U(T\sqrt U+g)}<1,\qquad
 (L,m)=st .
$$
So the true $S=g$, $T=m/(st)$ give $Z$, at $M''=LT$. Since $Z$ is nonsquare by (15), the third ceiling is strict as well. In particular $n=s^{1+o(1)}$, $m=s^{2+o(1)}$, $V=s^{2+o(1)}$, $U,Z=s^{o(1)}$. All roots and lifts here arise in order. Even the middle bound (10) has the correct exponent of $m$ for the required split product: $\sqrt{m/10}<P_L\le g=m^{1/2+o(1)}$ since no prime of $st$ survives. This does **not** assert sharpness of the exponent $1/4$ in the other test.

**The fields can be forced to keep changing across samples too.** For completeness one may arrange three new independent coordinates per sample. Choose fresh distinct odd primes $p,q,r_*$ avoiding all preceding lifts and the prime divisors of $2\cdot3\cdot5\cdot7\cdot17\cdot(9^{19}+25)(9^{19}+1)\cdot 24$, such that respectively $-1,24,-1-9^{19}$ are square units at them. Existence for each fixed nonzero target $d$ is elementary: take $w$ a large multiple of $d$ and all excluded primes. A prime factor of $|d(w/d)^2-1|>1$ outside the list exists by making $w/d$ a multiple of the list, and divides $w^2-d$ without dividing $d$. Enlarge the list at each choice. Impose additionally $k\equiv19$ modulo $q-1$ and $r_*-1$, compatible with the earlier congruence. Then $s^2\equiv9^{19}$ at $q,r_*$. Impose $v_p(b^2+1)=v_q(b^2-24)=v_{r_*}(b^2+1+s^2)=1$ by choosing a root modulo each prime and avoiding the unique lifting digit modulo its square. At each of these primes the other two lifts are units by the exclusions and $p,q,r_*\nmid st$. This gives three separate pivots. Choose $k$ on its progression so large relative to $j,\log(pqr_*)$ that a CRT representative of size at most $105t^2(pqr_*)^2+6$ still has $\log(bt)=o(\log s)$. This choice is made **before** selecting the representative for that $k$. Thus even a fixed finite multiquadratic field for the samples is unnecessary. No claim of concatenating these samples is made.

[EXACT COMPUTATION] The four samples in the verifier use the basic congruences, not the optional fresh-prime refinement. The three character rows and both strict gcds are checked directly, including $P=1$ without factoring large lifts.

### 3.6 What local symbols and rank alone allow

**[PROVED — PAPER] An infinite sequence of compatible lift labels with arbitrarily light individual edges, not an orbit.** Begin at $V=2$. Given a nonsquare $V$ and the finite list of prime divisors of all lifts so far, choose $q_0$ a positive multiple of 2 and that list, large enough that $Vq_0^2-1>1$. Any prime factor $p$ is odd, new, and the derivative $2Vq_0$ is a unit at $p$. Choose $q\equiv q_0\bmod p$ avoiding the unique bad lift modulo $p^2$, and put $U=Vq^2-1>1$. Thus $p$ has order 1 and $[U]$ raises rank. Repeat with this $U$. All consecutive pairs have the norm certificate $(s,t)=(1,q)$.

To make each individual edge strict at arbitrarily large height we need a positive integral norm-one unit in each separate $\mathbb Z[\sqrt V]$. Here is an existence proof. Among $N+1$ fractional parts of multiples of $\sqrt V$ two lie in one of $N$ equal subintervals. This gives $1\le y\le N$, $|x-y\sqrt V|\le1/N$; the denominators are unbounded by irrationality. The nonzero integer norms $x^2-Vy^2$ have bounded absolute value at fixed $V$. Choose two increasing positive elements with the same signed norm $d$ and both coefficients congruent modulo $|d|$. Dividing the larger by the smaller gives integral coefficients by multiplying by the conjugate and dividing by $d$. Its norm is 1, its real value is $>1$ and the conjugate is its positive reciprocal, so both coefficients are positive. Denote it by $\epsilon_V$.

Multiply $1+q\sqrt V$ by successive powers of $\epsilon_V$. The new $s+t\sqrt V$ still has norm $-U$, positive coefficients tending to infinity, and $(s,t)=1$ by the determinant-one matrix. Use $M=s$, $g=1$, $n=t$. Indeed $0<t-s/\sqrt V=U/(\sqrt V(t\sqrt V+s))<1$ eventually. The actual output is $(st,U)$ and $m=\lceil st/\sqrt U\rceil$ is strict. For any prescribed exponent $\eta_j>0$, even tending to zero, choose the power so that $V\le n^{\eta_j}$ and $U\le m^{\eta_j}$. Every individual LCM edge and every local symbol is exact. At the next label choose a new input scale larger than the previous output. **The equality of the old output LCM and the new input LCM is deliberately absent.** This refutes a rank bound or power burst based on these separate edge checks alone, not the linked version.

[EXACT COMPUTATION] For a small reproducible unlinked test $q=2$ suffices at eight edges. The resulting kernels are $2,7,3,107,427,1707,6827,27307,109227$ with fresh prime pivots and rank 9. The code finds norm-one certificates, checks the exact norms, both endpoint exponents $\le1/64$, and all seven failed joins. The construction with arbitrary new primes is the argument for unlimited rank; this finite list is not extrapolated. The last two light lifts of §3.5, by contrast, are part of a **linked** sample with a large preceding lift.

**[OPEN] Exact remaining obstruction.** A subpower tail could in principle put at least $n^{1/4-o(1)}$ of the actual overlap on compatible powers at every step and keep supplying the next $S$ from the very same $L$. Neither orthogonality, the scalar resultants, nor reciprocity bounds this supply from above. No distribution of primes of $s,t$ among moving square characters has been assumed. A single denominator can carry old layers for many steps; summing the split products as fresh payments would count the same powers repeatedly.

### 3.7 Odd Greedy: the norm test does not select U [PROVED — PAPER]

For the eight-phase comparison of [R13-O §§1–3](../../round13/r13-O/report.md), write the heads $8,11,16,13,16,11,8,13$ cyclically. With $a$ the current head and $r$ the next, the reconstructed unit-fee quadratic is $ac=b(b+r)$, where $c$ is the next integer. An ordinary row additionally needs the least odd label $n=(b+r)/a$, the gap $0<r<2a$ and fee $(r,b^2)=1$ with reduced input. In the unit case U the reconstructed denominators stay 13-units; in P the 13-coordinate has been captured. The exact identity
$$
                  b^2-ac=-br
$$
gives $(-br,ac)_p=1$ everywhere by $(X,Y,Z_0)=(b,1,1)$. It uses **neither** label integrality nor the fee condition. Consequently the symbol is forced also on any captured integer replay. There is no analogue here of requiring the explicit next unused LCM divisor $S$ in (9).

[EXACT COMPUTATION] At $b_0=63081551245$ and $362129395029389$ the difference is $134\cdot176\cdot123904^2$. One lap of integer quadratics exists in both cases. The first has 13-residues $11,1,11,10,9,8,1,5$ and all fees one; the second has eight zeros and already a fee of 13 at zero-based row 2. At $2,11,13$ all the displayed Hilbert identities hold for both. The reduced denominators of $(b_8-b_0)/b_0^2$ are 1 and 13. The latter diagnostic is not generated by the Hilbert identity. These are finite comparisons, **not** two infinite reconstructed starts or a claim that the second is an ordinary greedy lap. [OPEN] The argument does not force either capture or perpetual avoidance for the unique integer of an infinite reconstruction.

## 4. External-Dependency Reliability Table

|Input|Reliability and exact use|
|---|---|
|[R13-F §§2–3](../../round13/r13-F/report.md) and [R13-X §§4.3, 5–6](../../round13/r13-X/report.md)|Internal baselines for the carry, all-sign warning and old LCM overlap. Equations (2)–(10) are derived here. No rational-grid inference is made on an irrational edge. No fixed-field theorem, exception list, or uniformity in the discriminant is imported.|
|[R13-O §§1–3](../../round13/r13-O/report.md)|Internal source of the head word and two comparison integers. Identity and one-lap tests redone here; no infinite classification is imported.|
|Elementary algebra and number theory|Sign action, log projection, resultant evaluation, local square lifting, both Hilbert formulas, reciprocity, prime transport, CRT and the needed norm-one existence argument are given above. No external research estimate or local-to-global existence theorem is assumed.|
|EffectiveSubspace.lean (ES)|**ZERO use.** Neither an unconditional input nor a conditional step of this report.|
|Vojta Conjecture 9|**ZERO use.** No conjectural proximity or gcd bound.|
|Python 3 standard library|[EXACT COMPUTATION] Integer arithmetic and exact fractions. No fitting, floating logs, probabilistic primality calls, network inputs or formal proof claims.|

There are no conditional proof steps. In particular a quantified theorem with an explicit test on a finite window is not a proof that the test will ever fire on a particular infinite orbit.

## 5. 6-Tier Honesty Classification

|Tier|Status and boundary|
|---|---|
|1. Full resolution|[OPEN] Neither original greedy problem is decided.|
|2. Closing a full branch|[OPEN] No closure of arbitrary subpower tails, all varying fields, or Odd U versus P.|
|3. Excluding or constructing a specific family|[PROVED — PAPER] Excludes infinite returns to the split-deficit patterns on subpower histories; forbids the stated dependent windows by (12)–(14) and §3.4. Constructs genuine finite independent windows with the input price, not an infinite ordinary history.|
|4. New necessary condition|[PROVED — PAPER] $G_-^2\mid4Z$, a lower bound on compatible prime-power overlap and on $L[UZ]$, and separate old/new prime obligations in a triangle.|
|5. Equivalence|[PROVED — PAPER] Local only: exact integer carry intervals with the gcd updates are equivalent to the strict cuts; the character rows are exactly the relation annihilator. [REFUTED] Sufficiency of neighboring norm compatibility for gluing two LCM edges.|
|6. Finite calculation|[EXACT COMPUTATION] Sign and local tables, finite grid, linked and unlinked controls, four sparse windows and one-lap Odd comparisons. No infinite conclusion follows from their counts.|

## 6. Reproduction and exact stdout

From the lab root, with assertions enabled:

~~~sh
python3 -B theory-exploration/round14/r14-closeout/verify_r14_f.py
~~~

The grid uses $12\le M\le160$, $2\le V\le65$, $49V<M^2$, excluding exact endpoints. “Double changes” counts windows with two strict subtractions and both adjacent classes different. Negative norms and $P=1$ in that line are counted within those windows. The three-cut linked controls compare the iterated resultant at each next integer with the direct prefix formula and multiply all four signed conjugates in the biquadratic basis to check the joint norm. The sign sweep enumerates parity lengths 3 through 8, checks projections and integer weight vectors (the 754 count excludes the separate two-sign sweep), and is separate from the proof for all ranks. The verifier checks concrete identities and examples, not the asymptotic or infinite arguments.

[EXACT COMPUTATION] Exit status 0, empty stderr. Exact stdout:

~~~text
signs: pair, parity lengths 3..8; Fourier weight vectors: 754
local tables: 64 dyadic cases; 276 odd prime pairs
grid: strict edges, double changes, negative norms, P=1 changes: 7578 7023 192 27
linked (D,U,Z,W): [(3381, 23, 46, 10571306), (147, 23, 2123, 62003), (4326, 14, 847, 28931231), (8385, 15, 6, 1689837), (23, 119, 110, 29), (18, 39, 183, 69951), (19, 87, 2039, 45535)]
forbidden splice: 10 -> 6 -> 15, actual 2; five-cut 3-orders: [0, 0, 1, 0, 0]
unlinked: rank 9; endpoint exponent <= 1/64; kernels: [2, 7, 3, 107, 427, 1707, 6827, 27307, 109227]
P=1 linked (j,b,n bits,m bits): [(1, 23716, 453, 849), (2, 8266846, 1661, 3190), (3, 706790896, 3567, 6991), (4, 141535210201, 6292, 12371)]
Odd (13 residues, quotient denominator, row-2 fee): [([11, 1, 11, 10, 9, 8, 1, 5], 1, 1), ([0, 0, 0, 0, 0, 0, 0, 0], 13, 13)]
[EXACT COMPUTATION] R14-F PASS (finite checks only)
~~~
