SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R62-X | Remote returns on the thin two-root families

## 1. A cut inequality and the stronger question

For a positive rational state S write $b(S)$ for the least integer b with $b^2S$ integral. If two ordinary choices n,m lead to a positive state T with next root N, put $u=b(S),v=b(T),D=[n,m]$ (lcm), $G=(u,v)$ (gcd). Then
$$ H=u/(u,D)=v/(v,D),\qquad
 (n-1)(N-1)<uv\mid D H G,\quad H\mid G . $$
Indeed $v\mid[u,D]$ and conversely, so $[u,D]=[v,D]=DH$; also $u>n-1,v>N-1$. Thus $G\gg\sqrt{N/m}$. In a terminating trajectory G divides both the lcm of the earlier roots together with the initial b, and the lcm of roots starting with N. This is a pointwise need for overlap across the gap; it does not even require bounding the number of later roots. It is unsafe to delete H in this argument ([direct tests](cuts.py)).

The rest of the report shows a much stronger phenomenon across **arbitrarily many** ordinary steps on the sparse families where both first roots already overlap the initial denominator heavily.

## 2. Statement

Use the [R60 ordinary pair](../../round60/r60-X/report.md) sample: distinct reduced starts $S=a/q$ with $q\le Q$ and first ordinary choices $5\le n<m$, conditioned on the exact value $w=q/(q,nm)$. This is in the lower original window; adding one gives the upper version after removing root one. Fix $0<\epsilon<1/21$. Uniformly for
$$ 1\le w\le Q^{1/21-\epsilon}, $$
write $R=Q/w$. Take **any fixed** k further choices after m, let P be their product, and B the reduced denominator of the state just after them. With probability tending to one these choices exist with positive remainder. In probability, with every exponent error measured against Q,
$$
 nm=R Q^{o(1)},\qquad
 \boxed{\quad E=w(nmP)^2/B=Q^{o(1)},\qquad (nm,P)=Q^{o(1)}.\quad} \tag{1}
$$
The j-th choice after m is $R^{(9/10)(3/2)^{j-1}}Q^{o(1)}$ for $1\le j\le k$. Thus for any fixed C, choose k so that the last of these exceeds $Q^C$. If the expansion terminates, the lcm L of roots **strictly later** must satisfy
$$ \frac{nmP}{(nmP,L)}\mid E,\qquad
 \frac{nm}{(nm,L)}\le E,\qquad \frac{q}{(q,L)}\le w E . $$
Indeed $B\mid L^2$, so $nmP\mid EL$ by valuations, and $q\mid wnm$. Almost the entire product nm must therefore occur again in later prime powers even though intervening overlap with nm is subpower. This is not the absence of all returns or an infinite-word construction. The all-grid [R39](../../round39/r39-X/report.md) estimate does not imply this conditional assertion. The range extends R60's subpower restriction for later-root growth; here we need no full box-distribution assertion after conditioning.

## 3. Removing exceptional parameters

Keep R60 notation $A=t/w$, $J=X/w^2,G_0=Y/w^3$ (write $G_0$ for the old G), $Z=(nm)^2T$, $g=(t,nm)=(t,XY)$. Write $M=Q^{1/5} w^{4/5}$ and $L_2=\log\log Q$. By R60 §3 the sample size is $M\exp(O(\log Q/L_2))$, with
$$ w^5/M\le Q^{-21\epsilon/5}. $$
For clarity on the error scale, every divisor bound there or below on integers $Q^{O(1)}$ costs $\exp(O(\log Q/L_2))$: split prime factors at $\sqrt{\log Q}$, bounding each small exponent by $O(\log Q)$ and the sum of large exponents by $O(\log Q/L_2)$. The lower bound uses $\varphi(w)/w\ge1/\tau(w)$. Constants in such factors may depend on fixed parameters only.

Discard $t<200 w^4$ at cost $w^5\exp(O(\log Q/L_2))$ by R60. We have $X\le2w^2,Y\le2w^3$. For compatible X,Y there are at most $d=(X,w^5)=(Y,w^5)$ classes of t modulo $w^5$ by R60 (3); $d\mid X,Y$. Importantly we pay for the d classes, **not** for the full modulus times XY. With
$$ T_X=(Q w^8/X^2)^{1/5}, $$
the exact cutoff implies $t\le 2 T_X g^{1/5}$ by R60 §2 (the crude bounds give factor $12^{1/5}<2$). For fixed $g\mid XY$ prime to w, count **all** multiples of g in these classes, at cost
$$ O(d(1+T_X g^{-4/5}/w^5)). \tag{2} $$
We use $\sum d\le w^5\exp(O(\log Q/L_2))$ and
$\sum d T_X/w^5\le M\exp(O(\log Q/L_2))$ from R60. Thus for
$$ K=\exp(\log Q/L_2^{3/4}) $$
the fraction with $g>K$ tends to zero. Over the remaining classes even ignoring g we need only $t\le 2T_X K^{1/5}$. The part $t<T_X/K$ is negligible by direct progression counting. So are $X<w^2/K$ or $Y<w^3/K$: in the weighted sum with $T_X$, majorize d by the sum of common divisors e dividing $w^5$ and sum over multiples of e. A shortened X range gains $K^{-3/5}$ and a shortened Y range $K^{-1}$ before the factor $K^{1/5}$. Consequently $t=M Q^{o(1)}$, $J,G_0=Q^{o(1)}$, $A=R^{1/5}Q^{o(1)}$, and
$$ n=R^{2/5}Q^{o(1)},\quad m=R^{3/5}Q^{o(1)},\quad
 Z=AJG_0-J^2-G_0^2=R^{1/5}Q^{o(1)}. \tag{3} $$

We also have $(X,Y)\le K^2$ off a vanishing fraction. In the above weighted sum the part $d>K$ costs a factor at most $K^{-1}\tau(w^5)$ by summing $1/e$ over divisors $e>K$ of $w^5$. For $d\le K$ use $d\le K$ and sum over all common divisors $h>K^2$: the unweighted-by-d cost relative to M is $O(\sum_{h>K^2}h^{-2})$ by summing multiples. Both savings absorb $K^{1/5}$ and the divisor factors.

In particular $(n,m)\mid (X,Y)$ by $f=tn-wm,\ X=tf-w^2 n,\ Y=tX-w^2f$. Also $(n,w)=(X,w)\le K^2$ by reduction. On one class modulo $w^5$, R60's cubic for m gives
$$ m(t+w^5 j)\equiv m(t)+j t^2 X\bmod w $$
by $Y\equiv tX\bmod w$. For any $l\mid w$ above $K^4$, divisibility by l therefore costs at most a $K^{-2}$ proportion plus one point per class. Summing gives $(m,w)\le K^4$ off a vanishing fraction. Since $z=wZ=t nm-w(n^2+m^2)$,
$$
 (z,nm)\le (n,w)(m,w)(n,m)^4,\qquad (z,w)=(nm,w).
$$
Hence the initial cancellation $(z,w(nm)^2)=Q^{o(1)}$. In particular it is **not** enough to bound just $(n,m)$ when w grows.

## 4. Nonresonant thinning and actual later choices

On the remaining X,Y classes cover $T_X/K\le t\le 2T_X K^{1/5}$ by full dyadic intervals $D<t\le2D$ extending by at most a factor two at the ends. Ignore all g restrictions. The total number of covered progression points with multiplicity is at most
$$ M K^{1/5}\exp(O(\log Q/L_2)) $$
by the same sums (logarithmic factors absorbed). Each such block in a class modulo $w^5$ contains at least $Q^{21\epsilon/5-o(1)}$ points. All inverse formulas are valid on the enlarged blocks: $t/w^4\ge Q^{\epsilon'}$ for some fixed $\epsilon'>0$ and (3) holds uniformly there. The gcd restrictions at the end of §3 are not needed for the local estimates.

Put $a_*=(9/10)(1-\log w/\log Q)$. Choose a fixed integer h so large that $\beta=a_* /(h+1/2)<\epsilon$ and split each progression into stride classes in its **index**, with stride $\lfloor D/(w^5 Q^\beta)\rfloor$. In each class write $t=t_0+s j$ with $s$ the resulting t-step, j starting at zero. There are $Q^{\beta+o(1)}$ consecutive indices. The inverse root $U=nm/\sqrt Z$ has, for every fixed order i including zero,
$$ |(d/dj)^i U|=Q^{a_*-i\beta+o(1)}. $$
Indeed as a function of t it is a quintic divided by the square root of a linear polynomial. Relative to its leading monomial $J^2(t/w)^{9/2}/\sqrt{JG_0}$ the lower terms are power-small on the block since $A$ grows by a fixed power and $J,G_0=Q^{o(1)}$. This remains true termwise at each fixed derivative order by expanding the linear inverse square root at infinity; the falling factorial at $9/2$ never vanishes. Finally $s/D=Q^{-\beta+o(1)}$.

We may now use the local lemmas [R38](../../round38/r38-X/lifting.md) and [R39 §1](../../round39/r39-X/report.md) on these strides. Along any subsequence take a further one on which $a_*$ converges: the limiting ratio is always the noninteger $h+1/2$. This proves uniformity by contradiction for the error $O(\exp(-\log Q/\sqrt{L_2}))$ in proportion, for fixed k and fixed tolerance. For R39 take the integral polynomial in j given by $w(w^4n)(w^5m)$ from R60. Its degree is five, coefficients polynomially bounded, and its values contain wnm as a divisor. Thus each later root has gcd $\le Q^\delta$ with wnm times all earlier post-pair roots outside that error, for any fixed $\delta>0$. R38 also excludes offsets below $Q^{-\delta}$ with the same error. The enlarged total mass above makes this error negligible even after returning to the original sample. No uniformity in derivative order or k is used.

At a later choice l, the preceding reduced denominator divides w times the square of nm times the squared product of earlier post-pair roots. Its gcd with $l^2$ is $\le Q^{2\delta}$ since both sides divide squares of the arguments of the preceding gcd test. The cancellation in one subtraction is at most the square of this gcd: at a prime with unequal orders in the denominator and $l^2$ the smaller order cancels, and in a tie at most the sum cancels. Hence each step costs $\le Q^{4\delta}$. Combining with §3 proves (1) by arbitrary fixed $\delta$. The offset formula of R38 gives the successive root exponents from $U=R^{9/10}Q^{o(1)}$. All assertions are for fixed depths or fixed powers, never for the whole infinite future at once.
