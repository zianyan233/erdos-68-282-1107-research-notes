SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R52-O | Rescue the square branch of the inverse test

Use the [R51 theorem and notation](../../round51/r51-O/report.md) on finite climbs of the original odd greedy orbit. The same progression conclusion, hence the single-prime cost
$$
 E=\sum(\Delta a-3)_+\gg_\rho G/p\qquad
 (3<p\le(\log G)^\rho,\ p\ \text{persistent throughout a net gain }G),
$$
holds for every $0<\rho<13/24$ as $G\to\infty$, previously $21/40$. This improves the allowable power on the log; it is not a bound on how often a prime must occur or an upper bound on E. We retain R51's degree-eight complete splitting input for one center. **No new uniform Chebotarev estimate** for nonidentity classes is needed.

## 1. Which branches require work

Take H levels on the progression, $T=\log H$, $9\le m\le T^\rho$. Outside the same common $O(m(1+E))$ levels, a failure has a last run of $k<m$ identical jumps of $v\in\{1,3\}$, preceded by $-d$ landing at $y=X-j$ and before that $-e$ landing at $x=y+d$. As in R51, $k<10$ costs $o(H)$ by a bounded menu. For $k\ge10$, use the pair at y and nine shifts of [R50](../../round50/r50-O/report.md). At the first shift the two discriminants are
$$ A=5v^2-4vd,\qquad B=4vd-3v^2. $$
The symbol B here denotes a discriminant, not a denominator. In the ordinary group of d no shift fails, giving weight at least 1 including y. In the thin group of $O(\sqrt m)$ values exactly one shift may be lost. If not the first, the weight is at least $7/8$; otherwise at least $3/4$ and **B must be an integer square** since $d>1000$ there and $A<0$. The $O(\log(2m))$ exceptional sizes (including bounded ones) need a better uniform weight than the $17/32$ retained in R51.

## 2. Exceptional sizes without specifying e

Every d has weight at least $1/2+22/512=139/256>13/24$. For the two positive switches and $d\le1000$ this is [checked exactly](rescue.py) by enumerating square subproducts; the lowest case is $d=3v$. For larger d success at shift 1 or 2 suffices. If both fail, [R50 §2](../../round50/r50-O/report.md) gives
$$
 t=d/v=3+21w^2,\qquad 4t-3,\ 1+14w^2\text{ both squares},
$$
and shift 4 succeeds. Shifts 5 and 6 must also succeed. To see this use the normalized last two entries
$$ A_r=r(r+4)-4t,\qquad B_r=r(4t-3r). $$
Since only $B_r$ is positive, an odd relation requires for some signed squarefree kernel c of a subproduct of $-i(3i+4)$, $1\le i<r$, that $cB_r$ be square for positive c, or $cA_rB_r$ square for negative c. Indeed a square requires an even number of negative factors. For each modulus in the table, keep a class c only if some residue of w makes this expression and both preceding squares square residues (zero allowed). Different w may be used per modulus. The [exact table](rescue.py) is:

| shift | initial | mod 256 | mod 243 | mod 125 | mod 343 |
|---|---:|---:|---:|---:|---:|
|5|16|4|2|0|0|
|6|32|12|3|1|0|

Thus the three shifts together give at least $(16+8+4)/512$, as needed. The exceptional contribution is $O(H T^{o(1)}m\log(2m)T^{-139/256})=o(H)$.

## 3. A missing first test supplies two rational branches

Now consider thin d with the first shift lost. We need the following only for $e>0$ and $de$ square. Put $h=d-v,\ l=h+e,\ b=\sqrt B$. At primes dividing $y+v$, the input denominator at y must be $\pm v$, by reversing the regular row. Reversing through x gives $b_x(b_x-v)=\pm hv$, with discriminants A and B. When A is nonsquare the two remaining roots are $(v\pm b)/2$. At the preceding height $x+e$ the inverse discriminants are
$$ D_\pm=h^2+2l(v\pm b). $$
Hence the simultaneous negative signs of $A,D_+,D_-$ exclude this center. The former shift-1 weight was zero, so there is no overlap charge. By R27's quadratic sign test this gains at least $1/8$ except at a zero entry or an odd square relation, i.e. $D_+$ or $D_-$ or $AD_+D_-$ square (A is negative).

**Exception count for fixed d.** Write $d=s u^2,e=s w^2$ with s squarefree. Only $m^{o(1)}$ values of w fail. Indeed each D is linear in $w^2$, with nonzero slopes and nonzero constants $h(h+2v\pm2b)$: a vanishing constant would imply $(d+v)^2=4B$, or $d/v=1,13$. A square value is a norm equation of nonzero right side. For the product condition, view $AD_+D_-$ as a quadratic $a_2 e^2+a_1e+a_0$ in e with distinct roots (since $h,b\ne0$); after completing the square the required norm has right side $a_1^2-4a_2a_0\ne0$. All coefficients, norms and solutions considered are polynomially bounded in m. The [R51 §3 primitive norm argument](../../round51/r51-O/report.md) applies uniformly: extract the square part of the quadratic coefficient and use divisors of the absolute norm, square roots modulo the primitive norm, and geometric spacing per class. A negative squarefree coefficient gives only finitely many norm-one units in that integer order (at most four by the sum of two nonnegative terms); for a negative right side in the real case take absolute embeddings and group signs. Linear zeros cost a bounded number. Thus the exception in this paragraph has $m^{1/2+o(1)}$ pairs overall.

## 4. Sharpen the simultaneous resonance count

Keep R51's weight $1/2$ at x for $de$ nonsquare and the extra $1/8$ at y if $e>0$ and $M=d^4+16dv(d+e)^2$ is nonsquare. In the thin case with $de$ and M both square the R51 bound $m^{2/5+o(1)}$ improves to $m^{1/3+o(1)}$ pairs by changing the band cut. For clarity, use $D\le d<2D$ and $d=\alpha t'^2+\beta$ from that proof. At $D\le m^{2/3}$ simply count $O(\sqrt D)$ possible parameters and then $m^{o(1)}$ values of e per d by the norm bound. Above this, write $d=s u^2,e=s w^2$ again. R51's square gap gives $su\ll m^{2/3}$, so $u\gg D/m^{2/3}$. For $u>D^{1/3}$ count d using $s\le2D^{1/3}$ and the fixed nonzero norm per s. For smaller u the R51 congruence count is at most
$$
 m^{o(1)}\left(D^{1/3}+m^{2/3}/\sqrt D\right)\ll m^{1/3+o(1)}.
$$
In both parts count e only **after** counting d. Sum the logarithmically many bands.

## 5. Audit of the sieve exponents

As before a row means $m^{a+o(1)}$ possible offset patterns with total weight at least w, costing $H T^{-w+o(1)}m^a$. Denote the extra test at y by + and its absence by −. The absence includes a preceding positive jump, which has bounded menu and nonsquare $de$.

| d | $de$ | y | qualification | a | w |
|---|---|---|---|---:|---:|
|ordinary|nonsquare|+|all|3|13/8|
|ordinary|nonsquare|−|all|2|3/2|
|ordinary|square|+|all|2|9/8|
|ordinary|square|−|all|7/4|1|
|thin|nonsquare|+|all|5/2|11/8|
|thin|nonsquare|−|all|3/2|5/4|
|thin|square|+|first shift not lost, or rescued|5/3|1|
|thin|square|+|rescue fails|3/2|7/8|
|thin|square|−|all|4/3|3/4|

The first six rows are unchanged. In the seventh row use $7/8+1/8$, or $3/4+1/8+1/8$; the eighth uses §3, the ninth §4. All new tests have bounded length and polylogarithmic data, at the same offsets. The minimum of $w/a$ is $13/24$, so each contribution is $o(H)$ in the stated open range. The one-prime, pair and moment applications follow as in R51 and R42, including the common (not per-progression) charge set. The finite [generic branch experiment](third.py) is exploratory; the proof only uses split B for the rescue.
