SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R46-O | Excess on every short height window of a dense prime climb

This concerns the **original odd greedy** on a fresh reduced suffix of a hypothetical survivor. A prime is persistent on a segment if it divides every reduced denominator there. We combine the directional crossing lemma of [R44 §§1–3](../../round44/r44-O/report.md) with a simultaneous-in-gap restriction on actual prime multiples. The [abstract example](model.md) explains why a statement just about short-gap multiplicities need not supply a good packing.

**Window theorem (paper).** Fix $A\ge2$. Suppose k distinct primes of $[X,2X]$ persist on an ascending segment (positive net gain, not necessarily monotone), and put
$$
 \alpha=\min(1,k\log X/X),\quad T=\log X,\qquad
 T^{-1/100}\le \alpha,\sigma\le1.
$$
For **every** real window $I=[Y,Y+\sigma X^2]\subset[X,X^A]$ between its initial and final heights, let $H_I$ be the set of integer levels of I crossed upwards by jumps $v>3$ (from a to $a+v$, count $(a,a+v]$). Then uniformly for sufficiently large X,
$$
 \boxed{|H_I|\gg_A \alpha\sigma^2 k^2.} \tag{1}
$$
The same statement holds simultaneously for all $\sigma$ in this range. The total excess $\sum(v-3)_+$ is at least one third the number of distinct charged levels, since rises greater than three are odd and at least five. This gives location information even **before** an initial denominator prime could be lost. It is not a logarithmic improvement of the total when $\sigma$ is constant.

## 1. Uniform inverse-residue count

For a prime $p\in[X,2X]$, a nonzero residue c modulo p and a circular interval J of fractional length t, the number of primes $s\in[X,2X]$ different from p with
$$
 (c\bar s\bmod p)/p\ \in J
$$
is $\ll t X/\log X+X^{9/10}$, where $\bar s$ denotes the inverse modulo p. We give the argument to specify the uniformity in c and the loss for sparse prime sets.

Write $e_p(u)=\exp(2\pi i u/p)$ and $K(a,b)=\sum_{x\ne0}e_p(ax+b/x)$. For $b\ne0$ we have $|K(a,b)|\ll p^{3/4}$. Indeed summing the fourth powers of absolute values over a,b gives $p^2$ times the number of ordered nonzero quadruples with equal pair sums and equal inverse pair sums. If the common sum is nonzero, this fixes the product and hence the second pair up to order. At sum zero there are $(p-1)^2$ choices. Thus the total is at most $3p^4$. By scaling x, the sum over a is the same for every nonzero b, proving the bound.

For a divisor $l\le X^{1/25}$ count the integers $s=lv$ in the band with the specified inverse residue, ignoring primality. The v interval has length at most $p+1$ in integer points. Omitting zero and splitting any wrap, Fourier expansion on the two intervals gives
$$
 \frac{tX}{l}+O(X^{3/4}\log^2 X). \tag{2}
$$
Indeed a residue interval has sum of absolute normalized coefficients $O(\log p)$ by the geometric-series bound. Use the preceding estimate with the factor $c/l$ in the inverse coordinate, and bound the terms with only a nonzero linear frequency by 1. The constant term has rounding error $O(1)$, including the missing residue zero.

For the upper sieve take $R=X^{1/50}$ and squarefree $d\le R$. Put $B=\sum_d1/\varphi(d)$, $\lambda_d=d\sum_{d\mid j}\mu(j/d)\mu(j)/(B\varphi(j))$, with j in this same set. As in [R40 §2](../../round40/r40-X/report.md), $\lambda_1=1$, $|\lambda_d|\le d$ and $\sum_{d,e}\lambda_d\lambda_e/[d,e]=1/B$ by inversion. Also $B\gg\log R$ since squarefree integers have positive lower density by excluding the multiples of $n^2$ for $n\ge2$ and partial summation. On prime s the weight $(\sum_{d\mid s}\lambda_d)^2$ is one. Apply (2) at $l=[d,e]$; its total error is $O(R^4 X^{3/4}\log^2 X)=O(X^{9/10})$. This proves the claimed inverse count.

## 2. Many gaps for the same two primes in any window

Use ordered pairs of distinct primes p,s from the set. Let $z\in[0,3ps)$ satisfy
$$
 z=0\bmod p,\quad z=-1\bmod s,\quad z=1\bmod3 .
$$
For each $d=8+3j$, the candidate $y=d z\bmod 3ps$ has $y\equiv2\bmod3$, $p\mid y$, $s\mid y+d$. Use **all translates** of this candidate. As j runs the rotation modulo 1 for $y/(3ps)$ has step
$$
 \theta=z/(ps)\bmod1=\bar s/p-1/(ps)\bmod1 ,
$$
since $(z+1)/s$ is an inverse of s modulo p. One must use this common rotation, not assume independent positions for the different gaps.

Fix a sufficiently small absolute c, then a sufficiently large absolute B. Put $M=\lceil B/(\alpha\sigma)\rceil$. Except for at most $k/3$ choices of s for each p (including p), there is no $1\le m<c\alpha M$ with $\|m\theta\|\le1/M$. Indeed each such m implies $\|m\bar s/p\|\le2/M$ for large X. Section 1 and a union bound give $O(c\alpha X/\log X)+O(MX^{9/10})$ exceptions, plus p, as claimed.

For the remaining pairs, Dirichlet approximation gives a reduced fraction $a/m$ with
$$
 c\alpha M\le m\le M,\qquad |\theta-a/m|\le1/(mM)
$$
using a real lift. In any consecutive group of m rotations the points are within $1/M$ of a translated m-point equispaced grid. The middle half of I projects modulo $3ps$ to a circular interval of length at least $\sigma/24$. After deleting both end strips of length $1/M$, at least $m\sigma/50$ grid points remain by the choice of B. Thus among the first M rotations at least $M\sigma/100$ starts lie inside that middle half, by grouping complete blocks. Each gives $[y,y+d+4]\subset I$ using the unique translate there. Here and below M is polylogarithmic, while the margin is of order $\sigma X^2$. In particular **the same good pairs work in every such I** at that width.

## 3. From demands to excess

There are $\gg k^2 M\sigma$ labeled demands. If one lacks a charged integer, use a crossing of $t+4$, $t=y+d$, preceded by the last crossing of y, then the first t crossing after that y crossing, exactly as in [R44 §2](../../round44/r44-O/report.md). Only persistence, y and t forbidden, their orientation and the guarded interval are used there, not the reflection or the total height. The internal jumps have size $O(M)$ and incur sign-sieve weight at least $5/4$ at different centers.

For each p,d count possible y on the **enlarged interval** $[Y,Y+X^2]$ on multiples of p; its number of levels is $\asymp X$. The [R42 progression sieve](../../round42/r42-O/report.md) is uniform in the starting level. At most $O(M^9)$ patterns are needed as in R44. For each remaining $y+d$ there are $O_A(1)$ choices of s by size. The unpaid count is
$$
 \ll_A k M X\, M^9 T^{-5/4+o(1)}
 =o(k^2 M\sigma).
$$
Indeed its ratio is $O_A(M^{10}T^{-1/4+o(1)})$ and $M=O(T^{2/100})$. Each integer z in I covers at most $O_A(M^2)$ labels, by choosing the endpoints within $O(M)$ of z and then their prime divisors. Thus $|H_I|\gg_A k^2\sigma/M$, proving (1). We allow all overlaps; a single jump crossing many levels is not counted as many jumps.

**Application.** If the k primes are present at a starting numerator below X, and the path subsequently reaches $X^2$, they persist to its **first** crossing by $g<a$ and the $p^2$ erasure cost in [the step laws](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT.md). Every window as in (1) up to $X^2$ therefore pays, even if the next step erases a prime and no later return to that height occurs. This differs from the $2X^2$ crossing used for R44's reflected family. The analysis does not guarantee the required initial prime density, and the total or spatial upper bound on actual excess needed for a contradiction is missing.

[Inverse and interval tests](rotation.py) · [review](../r46-redteam/report.md)
