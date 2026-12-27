SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R74-O | Counting short drops followed by several rises

Use the short-drop transition of [R73 §2](../../round73/r73-O/report.md), with the same assumptions on an infinite fresh odd trajectory (unbounded, rise cap three, eventual $g_i^{3/2}\le 9a_i/2$). In particular this is **not** a claim that all record climbs contain such a transition. Write $A=B+3s,\ s=h^2+h+1$, $|h|\ge5$, $A-B\le A^{1/4}/3$. The next two rises after the fall are $+3,+3$. Count distinct **pairs of heights** $(A,B)$, not visits or rational inputs. The following bounds hold for the algebraic menu of sufficiently late transitions with $X\le A\le 2X$:

* two rises: at most $X^{9/8}(\log X)^{-1/2+o(1)}$ pairs;
* three rises: at most $X^{9/8}(\log X)^{-21/32+o(1)}$; if the third is $+1$ the exponent improves to 1;
* for any fixed $r\ge3$ consecutive $+3$ rises, one may replace $21/32$ by
$$ \frac{21}{32}+\sum_{j=3}^{r-1}2^{-2^j}. $$

Thus the extra savings come from the actual dependence of the next choices on the first prime. A test merely comparing successive jumps of 3 would find no obstruction there.

## 1. Pull back through a forced run

For a prime $p>3$ write $\chi$ for its quadratic character. At $p\mid B$, the choice equation $B x=A P^2-BP+B+3$ for the first rising choice x requires $sP^2=-1$ modulo p. Hence $\chi(-s)=-1$ forbids this B.

For $j\ge2$ consider $p\mid B+3j$ and suppose there are j rises by three and one further rise. For $p>3j+3$ we have
$$
 (s-j)P^2+jP+jx-(j-1)=0\pmod p .
$$
For positive rises there is no cancellation. If $z$ is the choice at height $B+3(j-l)$ then the next choice is, modulo p,
$$ F_l(z)=\frac{l z^2-(l-1)z+l-2}{l-1},\quad l=j,j-1,\ldots,2 . $$
This follows directly from $a_{i+1}d_{i+1}=a_i d_i^2-a_{i+1}d_i+a_{i+2}$. At the tested height the incoming choice $y=F_2\circ\cdots\circ F_j(x)$ must satisfy $3y^2$ equal to the outgoing increment modulo p. A final $+1$ therefore excludes all primes with $\chi(3)=-1$.

For a final $+3$, let $T_j(p)$ be the set of x for which $y=\pm1$, of size at most $2^j$. At least one of
$$ \Delta_x(h)=j^2-4(s-j)(jx-j+1),\qquad x\in T_j(p) $$
must be square or zero. We forbid the simultaneous nonsquare case, allowing the set of x to change with p. For $j=2$, $F_2(x)=2x^2-x$. When $\chi(-7)=-1$ only $1,-1/2$ survive and we test $3-s,2s-3$ up to square factors. Otherwise there are at most four tests.

## 2. Why these simultaneous tests have mass

Apart from finitely many primes depending on fixed j, the polynomials $\Delta_x$ are quadratic in h, squarefree, and pairwise coprime. Indeed the constant degeneration would require $x=(j-1)/j$; a double root would require $s=3/4$ at $h=-1/2$ and $x=(j-1)/j-j/(4j-3)$. Both rational x are strictly between 0 and 1 for $j\ge2$. For $l\ge3$, $F_l$ sends this open real interval into itself by convexity and the positive minimum $(l-2)/(l-1)-(l-1)/(4l)$. Finally $-1<F_2(z)<1$ there. Neither rational x can map to $\pm1$, so discard primes dividing the finitely many nonzero numerators or denominators involved. Distinct x force different s at a zero because $s=j$ cannot give zero.

By expansion of the simultaneous nonresidue indicator and the [Weil character bound, Theorem 2.2](https://people.cs.uchicago.edu/~laci/reu02/paley.pdf), the number of forbidden h modulo p is
$p/2^{|T_j(p)|}+O_j(\sqrt p)$: each nonempty product is squarefree of bounded degree, and zeros cost $O_j(1)$. Likewise at B the count is $p/2+O(\sqrt p)$. In the $(h,B)$ plane these disjoint lines have forbidden fraction $\beta_p\ll_r1/p$. The sum of $\beta_p$ up to z is at least $w\log\log z-O_r(1)$ with the stated exponent w, by [Mertens in progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf). In fact $\chi(-7)$ and $\chi(3)$ separately have half density among reduced classes of fixed moduli. For $j=2$ this adds at least $(1/4+1/16)/2=5/32$ to $1/2$ for a third +3, or $1/2$ for a third +1. There is no independence assumption between primes along an orbit.

## 3. A rectangular upper sieve

Enlarge to $|h|\le H=\lceil 2X^{1/8}\rceil,\ 1\le B\le 2X$. Use even $k=2\lceil C_r\log\log X\rceil$ with sufficiently large fixed $C_r$, and $z=H^{1/(4k)}$. Upper Bonferroni through k primes is valid pointwise. For each squarefree product $d\le H^{1/4}$, CRT gives $d^2\prod_{p\mid d}\beta_p$ forbidden intersection classes; counting their rectangle points yields the area (integer side lengths) times $\prod\beta_p$, with error $O(Xd+d^2)$ even using all $d^2$ classes. The sum of errors is $O(XH^{1/2})$. The main sum differs from the full product by at most the area times $\sum_{m>k}(\sum_{p\le z}\beta_p)^m/m!$, less than the area divided by $(\log X)^{w+1}$ for large enough $C_r$. The product is at most $(\log X)^{-w+o(1)}$ since $\log\log z\sim\log\log X$. Each $(h,B)$ determines $(A,B)$, which proves the claims.

**Boundary.** No uniformity in growing r is asserted, nor any count for arbitrary large drops, for visits with multiplicity, or for bounded paths. The algebra after R73 only needs that particular short-drop form and the exact cancellation-free rises.
