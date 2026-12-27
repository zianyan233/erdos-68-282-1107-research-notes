SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R51-O | The last descent remembers its predecessor

On a segment of the fresh reduced suffix of the original odd greedy orbit write $G>0$ for net numerator gain and $E=\sum(\Delta a-3)_+$. No assumption on actual sizes of jumps. For a persistent denominator prime p we obtain
$$
   3<p\le(\log G)^\rho,\quad 0<\rho<21/40
   \quad\Longrightarrow\quad E\gg_\rho G/p\qquad (G\longrightarrow\infty).
$$
More precisely the entire first-crossing progression lemma of [R42 §1](../../round42/r42-O/report.md) holds throughout this range of $\rho$. Thus its pair and moment consequences and the [R50 first-loss cost](../../round50/r50-O/report.md) hold in the same enlarged open range. The previous endpoint was $513/1024$. The change is to exploit a **quartic inverse obstruction** even when two consecutive descents have unrelated sizes. No assertion for arbitrary growth, or that E has a small upper bound.

## 1. Setup and inherited one-sided weights

Use H levels in an arithmetic progression as in R42 §1 (step with at most three prime divisors) and $9\le m\le(\log H)^\rho$. Put $T=\log H$. Charge the R42 common set with window $m+2$, of size $O(m(1+E))$ across the entire climb. Outside it, the final $m+2$ jumps at the first crossing of X are uncancelled, odd and at most three. If the final m are not equal, the maximal terminal run has $k<m$ copies of $v=1$ or 3. Use the notation
$$
 y+d+e \ \xrightarrow{-e}\ x=y+d\ \xrightarrow{-d}\ y=X-j\ \xrightarrow{v}\ \cdots
$$
where $1\le j\le kv$, $-d\ne v$, $d<j$ and $d+e<j$. Thus $|d|,|e|\ll m$. When $k<10$ there are just boundedly many $(j,d,v)$ and y alone has weight $1/2$ by the adjacent pair.

For $k\ge10$ reuse the shifted centers $y+rv$, $1\le r\le9$, of [R50 §§1–3](../../round50/r50-O/report.md), as well as the pair at y. A total weight w at distinct centers means a count at most $H T^{-w+o(1)}$ for each specified pattern. All d admit weight at least $17/32$: in R50 §2 a successful test at $r\le4$ suffices, and at $d=3v$ the weights at $r=5,6,7,8$ in units of $1/512$ are $8,8,4,2$ (direct square-class calculation). Hence the $O(\log(2m))$ exceptional d of R50 §3 including $d\le1000$ cost at most
$$ H T^{o(1)}m\log(2m)T^{-17/32}=o(H). $$
Here and only here we need not specify e. Of the remaining d, give the ordinary ones weight 1, and group the $O(\sqrt m)$ that lose a shift as the thin set with weight $3/4$. In the thin set, d belongs to a finite union of sets $d=\alpha u^2+\beta$ with fixed nonzero rational $\alpha,\beta$ and integer $u\ll\sqrt m$: a failure involving both $A_r,B_r$ was already exceptional, so $B_r$ has one of finitely many square classes. Now $d>1000$ and x is distinct from every shifted center. If $de$ is nonsquare add $1/2$ at x. This includes $e<0$.

## 2. A nonabelian gain without an exceptional-zero hypothesis

For $e>0$ set $c=-dv<0$ and
$$ D_\pm=d^2\pm 4(d+e)\sqrt c,\qquad M=D_+D_-=d^4+16dv(d+e)^2. $$
Modulo any good prime dividing y, the denominator at y is $-v$ by the next choice. The two preceding denominator steps, using $b' = b(b+a')/a$, require
$$ b_x^2=c,\qquad b_{x+e}(b_{x+e}+d)=(d+e)b_x . $$
Subscripts here mark positions, not globally unique heights. So either c is nonsquare (the original half weight), or if it splits, at least one of $D_\pm$ must be square.

**If M is not a square, add $1/8$ at y.** Indeed $K=\mathbb Q(\sqrt c)$ is imaginary and the positive nonsquare M is not a square in K. Neither D is a square in K by its norm, and their product is not a square there either. Thus $L=K(\sqrt{D_+},\sqrt{D_-})$ is Galois of degree eight. Its absolute discriminant is $\ll m^{O(1)}$: the eight products of the three indicated generators with exponents zero or one form an integral-element basis over $\mathbb Q$ of polynomially bounded conjugates, so their lattice discriminant suffices. At good primes where c and M both split (weight $1/4$ by [R27 §1](../../round27/r27-O/report.md)), the D signs agree. Both positive means complete splitting in L: Frobenius fixes each of the three generators, by distinct reductions of the two signs of each nonzero root. Both negative forbids the configuration.

Here an **upper** estimate for the fully split primes suffices, uniformly in d and e. Use [Lagarias–Odlyzko, Theorem 9.2, (9.4)](https://aareyanmanzoor.github.io/assets/articles/lagarias-odlyzko.pdf#page=36) for the identity class over $\mathbb Q$. The possible exceptional term is subtracted since the character at the identity is one. Dropping it and passing to unramified primes gives
$$
 \sum_{p\le z,\ p\text{ splits fully}}\log p
 \le z/8+O(z\exp(-c_0\sqrt{\log z}))
$$
with absolute $c_0>0$ in the range $z\ge\exp(T^\epsilon)$ for fixed $\epsilon>0$ and H sufficiently large. Indeed the log-discriminant is $O(\log T)$, the degree fixed and prime powers and ramification harmless (the paper also gives the $\theta$ version after §9). Partial summation from the lower sieve endpoint, discarding its nonpositive boundary term, costs at most $1/8$ of the logarithmic prime mass plus $o(1)$. This retains at least $1/8$ from the quarter, disjoint from the old nonsquare test at y. We need no independence between offsets. This is a lower bound on forbidden reciprocal mass, not an assertion that the possible exceptional term in the absolute-error version of Chebotarev is negligible.

Apply the R42 Bonferroni proof with at most eleven offsets and this one enlarged test. The forbidden reciprocal sum is at least $(1-\epsilon)w\log T-o(\log T)$ and at most $20\log T$; use its lower bound for the exponential and upper bound for the truncation error. The CRT remainder is $O(11^{k_0}H^{1/4})$ with even $k_0$ just above $2000\log T$. Bad primes from the new generators are below the lower cutoff. Let $\epsilon$ tend to zero as in R42. Thus the same weight convention applies.

## 3. Costs of resonance

All parameters are $O(m)$ and $m^{o(1)}$ below can be replaced by $O_\epsilon(m^\epsilon)$.

**Norm exception.** For fixed d there are $m^{o(1)}$ possible positive e with M square. Write $dv=s h^2$ with s squarefree. Then $Z^2-sY^2=d^4$ with $Y=4h(d+e)$ and $Z,Y$ polynomially bounded. For $s=1$ factor; otherwise divide by the gcd of Z and Y (divisor of $d^2$). For the primitive pair of norm n the second coordinate is invertible modulo n. Their ratio is a square root of s mod n, with at most $4\cdot 2^{\omega(n)}$ possibilities by squarefreeness and CRT (one class for $n=1$). Two solutions of one class divide in $\mathbb Z[\sqrt s]$: both coefficients of the conjugate product are divisible by n. Their ratio is a norm-one unit, and a positive such unit greater than one is at least $2+\sqrt3$. This gives $O(\log(2m))$ solutions per class.

**Square adjacency.** If $de$ is square then $d=s u^2,e=s w^2$ with s squarefree. There are $O(m\log(2m))$ pairs overall. If also M is square, there are only $m^{3/4+o(1)}$: for $s\le\sqrt m$ count the $O(m^{3/4})$ possible d, then use the norm exception. For $s>\sqrt m$, one has $s\mid v(u^2+w^2)$ apart from a possible factor 2. Indeed
$$ M=s^3 u^2(s u^6+16v(u^2+w^2)^2), $$
so every odd prime of s divides the bracket. There are $O(\sqrt m)$ pairs u,w in this range and only divisor-many possibilities for s.

**Square adjacency within the thin set.** There are $m^{2/3+o(1)}$ such pairs. For a fixed form $d=\alpha t^2+\beta$, write $d=s u^2$. First, the congruence $\alpha t^2+\beta=0\bmod u^2$ after clearing denominators has $m^{o(1)}$ classes since the constant and leading coefficient are fixed and nonzero (at primes dividing them first divide out common powers; the remaining root valuation is bounded). There are $O(1+\sqrt m/u^2)$ possible t per class. To count w we must allow $O(\sqrt{m/s})$ possibilities, not automatically $O(u)$. Localize first to $D\le d<2D$ dyadically and use the split $u=D^{1/3}$. Then $w\ll u\sqrt{m/D}$ and $t\ll\sqrt D$. The small-u count is
$$
 \ll m^{o(1)}\sqrt{m/D}\sum_{u\le D^{1/3}}u(1+\sqrt D/u^2)
 \ll m^{2/3+o(1)} .
$$
Above the split $s\le2D^{1/3}$. For each s the equation $s u^2=\alpha t^2+\beta$ has $O(\log(2m))$ solutions uniformly: after clearing denominators and multiplying by a fixed integer it is a difference of scaled squares with **fixed nonzero norm**, so use the primitive norm argument above after extracting a square factor from the coefficient. Summing $O(\sqrt{m/s})$ over those s proves the claim, also after summing the dyadic bands.

**Triple resonance.** If d is thin, $de$ square and M square, the number of pairs drops to $m^{2/5+o(1)}$. For $D\le m^{4/5}$ count t directly, then use the norm exception per d. On larger bands the square M implies
$$
 s(z^2-u^6)=16v(u^2+w^2)^2
$$
for a positive integer z: divide M by $s^2u^2$, take the square root and use squarefreeness of s. Now $z>u^3$, so $s u^3\ll m^2/s^2$, hence $s u\ll m^{2/3}$ and $u\gg D/m^{2/3}$. For $u>D^{1/3}$ count d alone by the fixed-norm bound, giving $D^{1/3}m^{o(1)}$. For smaller u count the same congruence as above **without** the factor counting w:
$$
 m^{o(1)}\sum_{D/m^{2/3}\ll u\le D^{1/3}}(1+\sqrt D/u^2)
 \ll m^{o(1)}(D^{1/3}+m^{2/3}/\sqrt D).
$$
There are only $m^{o(1)}$ possible e per d by the norm exception. This proves the asserted saving.

## 4. Exponent audit

The following powers a bound the number of $(j,d,e)$ by $m^{a+o(1)}$ and w bounds the weight from below. With $e<0$ use the nonsquare-adjacency, no-extra-gain row. No additional sum over terminal run lengths is needed.

| d | $de$ | extra $1/8$ | a | w |
|---|---|---|---:|---:|
|ordinary|nonsquare|yes|3|13/8|
|ordinary|nonsquare|no|2|3/2|
|ordinary|square|yes|2|9/8|
|ordinary|square|no|7/4|1|
|thin|nonsquare|yes|5/2|11/8|
|thin|nonsquare|no|3/2|5/4|
|thin|square|yes|5/3|7/8|
|thin|square|no|7/5|3/4|

The minimum of $w/a$ is $21/40$, in the thin square-adjacency row with the extra gain. Thus all eight terms $H T^{o(1)}m^aT^{-w}$ are $o(H)$. This proves the progression claim. For one persistent prime take $m=\max(9,p)$: an equal run meets a multiple of p among its input heights, impossible for a reduced numerator. Consequently the common charged set has size $\gg G$, giving the bound since $p$ is polylogarithmic. For the other applications use an intermediate exponent as in R50.

[Finite field checks](quartic.py) · [Counting audit](../r51-redteam/norm.py) · [Review](../r51-redteam/report.md)
