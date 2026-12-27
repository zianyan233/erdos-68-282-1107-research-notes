SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R51-X | Effective loss in the maximal root of a terminating word

Use the two original windows and distinct-root convention of [R38 §1](../../round38/r38-X/report.md). Take any terminating word of length $R\ge3$ starting at a reduced rational of denominator q. Let N be its last root. With an absolute implicit constant, **uniform in the length**,
$$
 \boxed{\quad N^{1/2^{R-2}}\ \ll\ q/(\log(2q))^{1/102400}.\quad}                 \tag{1}
$$
In particular the ordinary reduced denominator of **any strict terminal triple** with last root N is $\gg \sqrt N(\log(2N))^{1/102400}$. Here strict means the ordinary greedy intervals, including equality at the last subtraction. This is a worst-case bound, not a count or a restriction on prime support. The gain over iterated denominator squaring is logarithmic, not a better base of the exponential. It does not bridge the all-length counting gap.

## 1. Keep both raw errors

Index from zero and let $t=R-1$. First take ordinary roots starting at $n=n_0\ge5$ so each future root is the ceiling of the inverse square root. Write $a_i/q_i$ for the reduced remainder before $n_i$; $a=a_0$, $q=q_0$, $m=n_1$. Then
$$ n_i^2\le 4q_i/a_i,\qquad q_{i+1}\le4q_i^2/a_i. $$
In particular $n_t^{1/2^{t-1}}\le(4q_j)^{1/2^j}$ for $0\le j\le t$, by propagating $4q_{i+1}\le(4q_i)^2$. Use **unreduced** integers
$$
 u=a n^2-q>0,\qquad \delta=u m^2-q n^2>0,\qquad
 g=\gcd(\delta,q n^2m^2).
$$
Thus $a_2=\delta/g$, $q_2=q n^2m^2/g$. We have $m^2\le4qn^2/u$, so $q_2\le64q^4/(a^2ug)$. For $t=2$ use $n_2^2\le4q_2/a_2$ directly. For $t\ge3$ use $q_3\le4q_2^2/a_2$ and propagate. In both cases
$$
 n_t^{1/2^{t-1}}\ll q(a^2u)^{-1/4}\delta^{-1/8}.                         \tag{2}
$$
The $t=2$ case even gives the exponent $-1/4$ on $\delta$. Large cancellation g cannot remove the cost. This calculation also works without termination whenever $n_t$ exists.

## 2. Quartic threshold and the unique degeneration

The integer point
$$ u m^2=a n^4-u n^2+\delta $$
lies on a squarefree quartic unless $u^2=4a\delta$ (differentiate and use $\delta>0$). In the nonsingular case apply [Bérczes–Evertse–Győry, Theorem 2.2, (2.6)](https://arxiv.org/pdf/1301.7168#page=4) over $\mathbb Q$ with just the infinite place, degree 4, multiplier u, coefficients $(a,0,-u,0,\delta)$. Their joint logarithmic height is $\log\max(a,u,\delta)$, and the field discriminant and finite-place product are one. It gives
$$ \log n\le C\max(a,u,\delta)^{50\cdot4^4}. $$
Since $q<a n^2$, also $\log(2q)\ll\max(a,u,\delta)^{12800}$. Insert this in (2) to get (1). The constant from this input is very large; no usable numerical onset is claimed.

In the singular case write $h=\sqrt{u/a}$ and $x=\sqrt{q/a}$. Completing the square gives
$$ m=n^2/h-h/2,\qquad h=(2n^2-h^2)/(2m)\in\mathbb Q . $$
The sign is positive since $h^2=n^2-x^2<n^2$. By $h^2+2mh=2n^2$, h is an even positive integer. Thus $a=1$, $q=n^2-h^2$ and the next squared gap is
$$ m^2-1/R_1=m^2-n^2(n^2-h^2)/h^2=h^2/4>0, $$
where $R_i=a_i/q_i$. This is the exact halving edge D of [R24](../../round24/r24-X/report.md). Conversely a D edge with this gap has zero quartic discriminant.

## 3. Control the exit, even for arbitrarily long D runs

After l consecutive D edges, at the first failure write z for that root and H for its gap. A failure must occur since positive integers cannot be halved indefinitely, and a D edge cannot produce the last root (its output gap is positive). We have $q_l=z^2-H^2$, $a_l=1$, and $H\ge1$ integral. Write $x=\sqrt{q_l}$ and $x'=zx/H$ for the next inverse square root. With $Y=z^2/H-H/2$,
$$ 0<Y-x'=H^3/(2(z+x)^2)<1/(2H) $$
since $H^2=(z-x)(z+x)<z+x$. The number Y has denominator dividing $2H$. If integral it would give the next root and another D. Otherwise the next root $m'=\lceil Y\rceil$ is strictly above $x'$ by at least $1/(2H)$. In particular it cannot be the terminal root, so $t-l\ge2$. At this shifted start
$$
 u_l=H^2,\qquad \delta_l=H^2((m')^2-(x')^2)\ge Hm'/2\ge zx/2\ge q_l/2 .
$$
Apply (2) from there. Taking the $2^l$-th root and using $4q_l\le (4q)^{2^l}$ gives $n_t^{1/2^{t-1}}\ll q^{7/8}$. This handles the entire singular family, not a fixed number of halvings. The same estimate holds for later roots on a nonterminating orbit once this exit and its next two roots have been reached.

### Power gain from even one square-class repeat on adjacent states

In fact, at any ordinary position with at least three roots remaining, if $R_1/R_0$ in relative indices is a rational square ($au$ square), then the **whole remaining word** satisfies the normalized bound $\ll q^{7/8}$. In the singular case use §3. Otherwise,
$$
 (2an^2-u)^2-4au m^2=u^2-4a\delta\ne0 .
$$
The two squares are integral and the first base exceeds q, so $q\le u^2+4a\delta$. In either case $a^4u^2\delta\gg q$, which is exactly the eighth power of the loss in (2). Transporting the estimate back to the start costs no exponent, since $4q_i\le (4q)^{2^i}$. Thus a single such repeat anywhere through the third-last root suffices for the power gain in (1), including when its position depends on q.

More generally let K be the number of these equal-class edges which are **not** D. Starting at an ordinary root at least 5, one has, for an absolute constant C,
$$
 N^{1/2^{R-2}}\le C q^{(7/8)^{\lceil K/3\rceil}} .
$$
To see this, greedily select every earliest remaining qualifying edge and omit starts one and two steps later, obtaining at least $\lceil K/3\rceil$ disjoint blocks. For a selected position i with $i+3\le t$, §1 gives $q_{i+3}\le 4\cdot64^2 q_i^8/(a_i^4u^2\delta)$, hence $\le C_1 q_i^7$. At $i+2=t$ use the terminal bound (2) instead. Propagate on other steps by $q_{i+1}\le4q_i^2$. In $2^{-i}\log q_i$ coordinates each completed block contracts by $7/8$ up to an additive $O(2^{-i})$; the last root uses $2^{1-t}\log N$ with the same contraction if selected. All additive errors sum to an absolute constant. A D run is not counted once per halving; its exit qualifies only when there are enough remaining roots. This does not assert that many repeats occur.

## 4. Initial exceptions and actual examples

If the first root is below 5, let j be the first index with ordinary root $\ge5$, if present. Before j, $n_i\le4+i$: a nonordinary choice above 4 must immediately follow the preceding root. Thus $q_j\le q((j+4)!)^2$. Once at j ordinary choices persist by R38. For $j\ge1$ the bound $(4q_j)^{1/2^j}\ll\sqrt q$ is uniform since $\log((j+4)!)/2^j$ is bounded. If j does not exist, $N\le4+t$ suffices. An initial root at least 5 is automatically ordinary. This proves (1) also in the upper window. For triples the logarithms can be exchanged by $N\ll q^2$.

[Product search](product.py) and [initial proposal](candidate.md) concerned only roots $b,a,ab$ up to scaling. The value $3/5041$ has actual roots $41,2059,84419$: a universal bound $N\le q$ would already be wrong. A fixed Pell multiplier cannot propagate these examples indefinitely because the first greedy gap eventually fails. The quartic proof above instead handles **all** terminal triples. A triple result alone cannot exclude a start with many more steps: (1) is compatible even with last roots superpolynomial in q as R grows.

## 5. A separate gain for triples with little new denominator

For an ordinary terminal triple $n,m,N$ put $r/s=N/(nm)$ reduced. Thus r measures exactly the factor of the final root not covered by the product of the other two, with multiplicities. We obtain
$$
 N\ll q^{3/2}r^2(\log(2q))^{-1/25600},
 \qquad N\ll q^{5/4} r^{3/2}\quad\text{if } au\text{ is square}.
$$
In particular if $N\mid nm$ the log gain applies at **exponent $3/2$**, and the power gain applies in the equal-class case ($R_1/R_0=u/(an^2)$). No hypothesis on the cofactor s. Indeed
$$
 r^2u m^2=(r^2 n^2+s^2)(a n^2-u),\qquad N\ll q^{3/2} r/L,\quad L=a s\sqrt u .
$$
The product on the right has four simple roots, two real and two purely imaginary. Its coefficients and the multiplier are bounded by $2r^2 L^2$, so the same degree-four bound gives $\log(2q)\ll(rL)^{25600}$. For the power bound note
$$
 (2 a r^2n^2+a s^2-u r^2)^2-4au r^4m^2=(a s^2+u r^2)^2.
$$
When au is square the first two terms differ as integer squares; the first base exceeds $r^2 q$. Thus $r^2 q\le(a s^2+u r^2)^2\le4r^4 L^4$, proving the claim. The example above has $r=1$ but does not have square au. Large r remains possible, so §5 is not a replacement for (1).

[Arithmetic checks](exit.py) · [Internal review](../r51-redteam/report.md)
