SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R48-O | Sparse large primes: charge the prime condition at the same time

On the reduced fresh suffix of the [original odd greedy problem](../../round44/r44-O/report.md), let a net climb have $a$ persistent primes in $[X,2X]$ and k persistent primes in $[Y,2Y]$. Persistence means divisibility of every reduced denominator on the segment. Write $T=\log Y$, $r=\lceil\log T\rceil$. Fix $0<\epsilon<1/2$, $0<\sigma\le1$. Suppose
$$
 T^{1/10}<X\le Y^{1/5},\qquad k\ge Y/T^{9/4-\epsilon},
$$
and either
$$
 a\ge4r,\ (2X)^r\le Y^{1/2},\qquad\text{or}\qquad a\ge T^{9/8}.
$$
Then for Y sufficiently large, **every** height window I of width $G=\sigma XY$ between the starting and ending heights, contained in $[X,Y^{2-\epsilon}]$, has
$$
 H_I\gg_{\epsilon,\sigma} a k
$$
distinct integer levels crossed upwards by rises greater than three. No distribution of the given prime sets is assumed. In contrast with [R47](../../round47/r47-O/report.md), the larger band can be substantially sparser and the factor $\alpha$ is removed at fixed width fraction. This does not subsume the one-small-prime or high-window cases there.

## 1. Most large primes have enough useful small partners

For each p in the small list, mark a residue s modulo p bad if it is zero or if
$$
 \|m\bar s/p\|\le2/M\quad\text{for some }1\le m\le m_0.
$$
Here $m_0$ is a fixed integer at least $1000/\sigma$ and M a sufficiently large fixed integer depending on $m_0$. The bad fraction is at most $1/p+m_0(4/M+2/p)<1/1000$ for large Y, by taking M big enough. For nonbad s the rotation of [R46 §2](../../round46/r46-O/report.md) with step $\bar s/p-1/(ps)$ has no Dirichlet approximant from that argument with denominator at most $m_0$. As in R47 the middle half of I has normalized length at least $\sigma/24$ modulo $3ps$. A complete block of m points for some $m_0<m\le M$ is within $1/M$ of a translated grid of spacing $1/m$. Hence at least one gap $d=8+3j$, $0\le j<M$, gives a guarded demand
$$
 [y,y+d+4]\subset I,\qquad y\equiv2\bmod3,\qquad p\mid y,\quad s\mid y+d.
$$
The same good pairs work for every translate of I.

Count even **integers** s in $[Y,2Y]$ bad at half or more of the a primes. Under the first condition sample r different primes uniformly without replacement. For such an integer, the chance all r selected primes mark it bad is at least $4^{-r}$. For any fixed sample the number so marked is at most $2Y(1/1000)^r$ for large Y by CRT, since the period is at most $\sqrt Y$. Averaging gives at most $2Y(4/1000)^r=o(k)$ exceptions.

Under the second condition subtract each prime's complete-period mean from its bad indicator and sum the centered functions. Its fourth moment summed over the integer interval is
$$ O(Ya^2+a^4(2X)^4). $$
Indeed in the expansion, a singleton prime factor in the index tuple gives zero complete-period mean by CRT. The other tuples number $O(a^2)$, and every incomplete-period error is $O((2X)^4)$. At a bad integer the centered sum exceeds $a/3$. Hence there are $O(Y/a^2+X^4)=o(k)$ such integers. Either way we have $\gg ak$ labeled demands; take just one per good pair in the window.

## 2. A joint sieve on the large prime and the crossing centers

Fix p,d. In counting unpaid demands we may drop the requirement that the pair passed the rotation test, since the sampling only supplied a lower bound on available pairs. Put $t=y+d=v s$, with v a positive integer. Write Z for the upper end of I, so $Z\le Y^{2-\epsilon}$. The possible v satisfy
$$ 1\le v\le Z/Y,\qquad (Z-G)/(2Y)\le v. $$
Since $p>d$ for large Y, $p\nmid v$, and $s\equiv d/v\bmod p$. For each v the integer progression of candidates s has length at most
$$ 1+\min(Y,G/v)/p . $$
If necessary enlarge it in its index to length at least $Y^{\epsilon/2}$; denote the resulting length by N. The sum of N over v is $O(Y)$: for $Z\le 2G$ there are $O(X)$ terms with original length $O(Y/X)$, and otherwise $v\ge Z/(4Y)$ gives a total $O(Z/Y+G/p)$. Padding costs at most $O(Y^{1-\epsilon/2})$. Empty progressions may be skipped.

Suppose a demand contains no charged integer. [R44 §2](../../round44/r44-O/report.md) gives tests of total weight at least $5/4$ at distinct center offsets $y+c$. **None has $c=d$**. The change centers are actual heights and cannot equal t, a multiple of a persistent denominator prime. The extra center $Q+3$ in the two-change case is likewise an actual height before the second final rise. Here the total number of test patterns is bounded in terms of M only. The tests are necessary conditions; we may count the surviving arithmetic candidates without checking that a trajectory realizes them.

For the index of the progression $s=s_0+p j$ impose simultaneously:

1. no small sieving prime divides s (since the actual s is prime and $s\ge Y$);
2. at each center $v s+c-d$ avoid its forbidden primes from the sign test.

Use the sieve of [R42 §1](../../round42/r42-O/report.md) on N indices. Remove primes dividing $vp$ and finitely many small primes from the patterns. This costs negligible reciprocal mass: $vp\le 2Y^2$ and the sieve starts above $\exp((\log N)^\eta)$ for arbitrarily small fixed $\eta>0$. All remaining slopes are units; each center cuts out one residue when active and none coincide with each other or with $s=0$ since the offsets $c-d$ are distinct bounded nonzero integers. The extra forbidden class contributes exactly one more unit of sieve weight. More explicitly with even $l$ just above $2000\log\log N$ use primes up to $N^{1/(4l)}$; the sum of forbidden counts divided by the primes is at least $(1-\eta)(9/4)\log\log N+o(\log\log N)$. The R42 upper Bonferroni argument applies unchanged to these at most four residues per prime, since it counts in j, not in y. In particular the primality test is not multiplied in as an independence assumption. The number surviving is
$$ \ll_{\epsilon,\sigma} N T^{-9/4+o(1)}, $$
using $\log N\asymp_\epsilon T$ and taking $\eta$ arbitrarily small. Summing v, patterns, d and p bounds unpaid labels by $aY T^{-9/4+o(1)}=o(ak)$. Without the height restriction the padded lengths might be too costly.

## 3. Overlap and limitations

The small-prime estimate [R47 §1, (1)](../../round47/r47-O/report.md) gives $H_I\gg G a^2/X^2$ where $X<Y^{1/5}$; its proof includes equality since $3(2X)^4=o(G)$ also there. This suffices when $a/X\ge c_1 k/Y$ for a sufficiently small fixed $c_1>0$. Otherwise remove labels with at least two small divisors of y. Their cost is $O_\sigma(a^2(1+G/X^2))$, by counting ordered pairs, the bounded gaps and at most two large-band divisors of t by size. Choose $c_1$ small enough that $\gg ak$ paid labels remain. Now one charged level covers only $O_\sigma(1)$ of them. This proves the window bound.

The proof uses neither a bound on all heights of a survivor nor a way to force enough persistent primes on every climb. The [alignment example](alignment.md) shows why extending the argument to a single small prime and a sparse large list is not just a matter of using a larger constant gap.

[Joint sieve checks](../r48-redteam/offsets.py) · [Internal review](../r48-redteam/report.md)
