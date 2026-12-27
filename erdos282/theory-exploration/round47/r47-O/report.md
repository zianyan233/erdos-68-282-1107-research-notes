SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R47-O | Two different scales on the same climb

On an ascending segment of a fresh reduced suffix in the original odd greedy problem use persistent primes (dividing every reduced denominator) and charged levels (crossed upwards by a rise greater than 3) as in [R46](../../round46/r46-O/report.md). Fix $A\ge2$ and let $4\le X\le Y$, $Y\to\infty$. Take a primes in $[X,2X]$ and k in $[Y,2Y]$, all persistent, allowing overlap of the lists. Put
$$ T=\log Y,\qquad \alpha=\min(1,kT/Y),\qquad
 T^{-1/100}\le\alpha,\sigma\le1. $$
In **every** interval I of width $G=\sigma XY$ between the segment's starting and final heights, contained in $[X,Y^A]$, the number H of distinct charged integer levels satisfies
$$ H\gg_A \alpha\sigma^2 ak. $$
No density hypothesis is needed on the smaller band: even a single persistent prime can be used. The density condition on the larger band remains. Neither first-power presence nor net gain alone implies persistence on this interval.

## 1. Two local consequences of the earlier sign sieve

Here is the localization of [R42 §§1–4](../../round42/r42-O/report.md) used below. Test first crossings on the central half of I only. The levels with any excess rise among the last m steps, or too few steps available, cost $O(mH)$ for $9\le m\le T^{1/5}$. Indeed too few steps with no excess cannot reach the central half. After the last excess there are at most m rises of size at most 3, so some charged level inside I lies at distance at most $3m+1$ below or at the tested level. This also covers jumps entering from outside. Apart from this common exceptional set, the progression estimate gives m equal final jumps at all but a vanishing fraction on any progression of step with at most three distinct prime factors and length comparable to Y or larger, or at least $Y^{1/2}$ (use any exponent strictly between $1/5$ and $1/2$ there). We apply the sieve only to the levels without such a recent excess. The direction of first crossing and the bounds on the preceding heights are unchanged.

If $X\le T^{1/10}$ and $a>0$, take $m=\max(9,p)$ for one small prime p. Equal jumps 1 or 3 pass a forbidden multiple of p in the input heights, so $H\gg G/X$. This suffices since $a\le2X$, $k\ll Y/T$ by [R40 §2](../../round40/r40-X/report.md).

For $T^{1/10}<X<Y^{1/5}$ and $a\ge2$, we will also use
$$ H\gg G a^2/X^2. \tag{1} $$
Take distinct small primes p,r and test levels with
$z=0\bmod3,\ z=1\bmod p,\ z=2\bmod r$.
The last nine equal unit rises would hit a forbidden multiple. Nine equal rises of 3 cannot land at z by adjacent coprimality; landing at $z+1$ forces input $z-2$ and at $z+2$ forces input $z-1$. Each progression has $\gg \sigma Y/X$ levels in the central half. Summing the labels gives $\gg G a^2/X^2$ on the common exceptional set. Their second moment on the central half is $O(G(a^2/X^2+a^3/X^3+a^4/X^4))$: two labels involve two to four distinct primes, their joint period is at most $3(2X)^4=o(G)$, and inconsistent offsets contribute zero. Cauchy gives (1). This does not use the large primes.

## 2. Inverse residues across many periods

Now $X>T^{1/10}$. Fix a small-band prime p. For nonzero c modulo p and circular arc J of length t, the number of large-band primes s distinct from p with $(c\bar s\bmod p)/p\in J$ is
$$ \ll (t+1/p)Y/T+Y^{9/10}. \tag{2} $$
To see this, write $\nu$ for the number of nonzero residues in this arc divided by p, so $\nu=t+O(1/p)$. For any $l\le Y^{1/25}$ prime to p the count on integers $s=lv\in[Y,2Y]$, excluding multiples of p and imposing the inverse condition, is
$$ \nu Y/l+O(1+p^{3/4}\log^2 p). $$
Full periods give their **exact** count with mean $\nu$; on the single leftover interval use [R46 §1](../../round46/r46-O/report.md) with coefficient $c/l$, splitting a wrap. It would not be legitimate to incur a separate rounding error for each full period and sum it against the absolute sieve weights. Use the R46 weights at $R=Y^{1/50}$ on squarefree integers prime to p. This is still divisor closed, and deleting multiples of p costs a vanishing fraction in the elementary squarefree lower density, so the same inversion and $B\gg\log R$ hold. The main term is $\nu Y/B$ and the error is $O(R^4(1+p^{3/4}\log^2 p))=O(Y^{9/10})$. This proves (2).

## 3. Demands, multiplicity, and the switch of bands

Take $M=\lceil B_0/(\alpha\sigma)\rceil$ with large fixed $B_0$. Use the R46 §2 rotation with step $\bar s/p-1/(ps)$, gaps $d=8+3j$ for $0\le j<M$, and starts $y\equiv2\bmod3$, $p\mid y$, $s\mid y+d$. For a small absolute c discard s=p and those s for which a multiplier $1\le m<c\alpha M$ gives distance at most $1/M$ from an integer. The number discarded per p by (2) is
$$ 1+O(c\alpha M((1/M+1/p)Y/T+Y^{9/10}))\le k/3 $$
for sufficiently large Y: $M=O(T^{.02})$, $p>T^{.1}$, and the perturbation is $O(M/(XY))$. The middle half of I projects to an arc of length at least $\sigma/24$ and less than one modulo the period $3ps$ in normalized units. The translated grid argument of R46 now gives at least $c_0 ak M\sigma$ labeled demands $[y,y+d+4]\subset I$ for an absolute $c_0>0$.

By [R44 §§2–3](../../round44/r44-O/report.md), if such a demand has no charged integer it supplies weight $5/4$ at distinct offsets. For each p,d enlarge to width XY starting at the left endpoint of I and sieve on multiples of p, a progression of length comparable to Y. There are $O_A(1)$ choices of s at each endpoint by $y+d\le Y^A+O(XY)$. With the $O(M^9)$ possible tests the unpaid count is
$$ \ll_A a M^{10}Y T^{-5/4+o(1)}=o(akM\sigma), $$
since $M^{9}/(\alpha\sigma)=O(T^{.20})$. The sign sieve omits the step prime as in R42.

If $X\ge Y^{1/5}$ each endpoint also has $O_A(1)$ possible p. Otherwise use this dichotomy:

* When $a\ge2$ and $a/X\ge c_1 k/Y$, (1) is already $\gg_{c_1}\sigma ak$, stronger than needed.
* Otherwise, if $a=1$ no small-end multiplicity is possible. For $a\ge2$ discard labels whose y has two or more small-list prime divisors. Counting ordered pairs of such divisors, all gaps, and the bounded number of large divisors at $y+d$, the cost is
$$ O_A(M a^2(G/X^2+1))=O_A(c_1 M\sigma ak). $$
Choose $c_1>0$ sufficiently small depending on A. This is less than a quarter of the initial lower bound. No control of the maximum number of small prime factors in a large integer was assumed.

In the cases not already settled, a charged level can now cover $O_A(M^2)$ retained labels by choosing y and d. Thus $H\gg_A ak\sigma/M$, as asserted. Zero a is trivial. In particular, on intervals of this size the excess cost is at least $H/3$ since positive rises are odd. This does not force a contradiction without a supply of persistent primes and a competing upper bound.

[Translation and incidence test](unbalanced.py) · [Internal review](../r47-redteam/report.md)
