SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R55-X | An all-height tail estimate for the original square rule

Two results have different hypotheses. [The exact triple classification](terminal.md) is elementary. In particular the number of denominators $q\le Q$ admitting **any** reduced ordinary terminal triple with first root at least 5 is
$$ O_\eta(Q^{5/6+\eta})\quad(\eta>0). $$
Indeed sum the fixed-b bound up to $Q^{1/6}$, and for larger b count all multiples of $b^2$ up to Q by $\sum Q/b^2$. This is not a bound on the number of *fractions* in that larger-b part.

Here is a separate global estimate, with no assumption on the square part. In the [original two windows](../../round38/r38-X/report.md) consider all terminating reduced starts of length $R\ge3$, last root N, denominator q. Write
$$ H=\frac{N^{1/2^{R-2}}}{q}. $$
For all $L\ge2$ and every $\eta>0$,
$$
 \boxed{\#\{a/q:H\ge 1/L\}\ll_\eta L^{8+\eta},\qquad
 \#\{a/q:R=3,\ H\ge 1/L\}\ll_\eta L^{4+\eta}.}                         \tag{1}
$$
There is **no upper bound on q or R** in the first count. Thus $\sum H^\sigma<\infty$ over the entire terminating set for each $\sigma>8$, and over triples for $\sigma>4$, by dyadic grouping and $H\ll1$. This does not imply convergence at the endpoints. Nor would convergence contradict universal termination: H can be very small.

## 1. A uniform quartic multiplicity lemma

For positive integers $a,u,\delta$ with $u^2\ne4a\delta$, the number of positive integer n admitting an integer m with
$$ u m^2=a n^4-u n^2+\delta $$
is at most $C^{1+\omega(F)}$ for an absolute C, where
$$ F=2au\delta\,|u^2-4a\delta| . $$
Only the count, not a size bound for n, is needed. We give the argument to keep class groups and coefficient dependence explicit.

Let $K$ split $f(X)=X^4-au X^2+a^3\delta$ with distinct roots $\beta_i$. It is obtained by at most three quadratic steps: first split the quadratic in $X^2$, then take the two square roots. Away from primes dividing F all steps are unramified: the first discriminant is $a^2(u^2-4a\delta)$ and the two integral radicands have product $a^3\delta$, hence are units. At odd residue characteristic adjoining the square root of such a unit has unit polynomial discriminant. All root differences are units there by separability of that same factorization modulo the prime. In each field let S include the places over F and infinity.

Let $V_E$ be square classes in a tower field E with even valuations away from S. At a quadratic step $E/D$ the norm maps $V_E$ to $V_D$. Every kernel element z has norm $c^2$. Then $z/c=w/\bar w$: take $w=1+z/c$ unless $z/c=-1$, in which case use any nonzero trace-zero element. Hence $[z]=[c/Nw]$ in E. Even valuations of this descended element outside S hold already in D by unramifiedness. Thus $|V_E|\le |V_D|^2$. Starting with signs and primes over the rationals yields $|V_K|\le 2^{8(1+\omega(F))}$, without any class-number estimate.

At $X=an$, $f(an)=a^3u m^2$ is a nonzero square times an S-unit (the right side of the original quartic at an actual greedy n is positive; if m can vanish, exclude these at most four n and add them back). The factors $an-\beta_i$ are pairwise coprime outside S, so each belongs to a class in $V_K$. Fix the classes of three such factors. Adjoin the square roots of their representatives once, obtaining a common field of degree at most 64 over the rationals. All corresponding
$$ Y_i=\sqrt{an-\beta_i},\quad i=1,2,3 $$
lie in that field and are integral. Each $Y_i\pm Y_j$ is an S-unit since the product is a root difference. Therefore
$$ R_0=(Y_1-Y_2)/(Y_1-Y_3),\qquad 1-R_0=(Y_2-Y_3)/(Y_1-Y_3) $$
are both S-units. The S-unit group has rank at most $64(1+\omega(F))$ by the unit theorem (or map to valuations at the finite places and use the ordinary unit rank for the kernel). Apply [Beukers–Schlickewei, Theorem 1.1](https://webspace.science.uu.nl/~beuke106/s-units.pdf#page=1) to the pair group embedded in $(\mathbb C^\times)^2$, rank at most twice this bound; its rational closure contains the pairs here. The resulting number is at most $2^{8\,\mathrm{rank}+8}$. No free choice of a field per solution is being made.

Finally put $b=\beta_2-\beta_1$, $c=\beta_3-\beta_1$. Then
$$ G=(Y_1-Y_3)^2=\frac{b/R_0-c}{1-R_0},\qquad
 an=\beta_1+(c+G)^2/(4G). $$
All divisions are valid by distinctness. Thus a ratio determines n, and multiplying by the number of class triples proves the lemma. [Finite-field identity check](unit.py) is only a test of this recovery.

## 2. Count starts rather than lengths

For an ordinary start $n=n_0\ge5$, set $m=n_1$, $u=an^2-q>0,\ \delta=u m^2-q n^2>0$. These give precisely the quartic in §1. By [R51 §1](../../round51/r51-X/report.md),
$$ a^4u^2\delta\ll L^8,\qquad a^2u\delta\ll L^4\text{ if }R=3 . $$
Thus F is polynomially bounded in L. For each nonsingular triple $(a,u,\delta)$ the lemma costs $O_\eta(L^\eta)$ by the elementary bound $C^{\omega(F)}\ll_\xi F^\xi$ for every fixed $\xi>0$. For each n the starting fraction is fixed by $q=an^2-u$. Summing the first budget over $a,u$ costs $O(L^8)$; the second costs $O(L^4\log(2L))$. Absorb the logarithm by taking a smaller exponent. These nonsingular counts even allow **any** target root at index $t\ge2$ in place of the last, with the sharper estimate when $t=2$.

When $u^2=4a\delta$ the first transition is D, $a=1$, and the finite exit gives $H\ll q^{-1/8}$ by [R51 §§2–3](../../round51/r51-X/report.md). This costs $O(L^8)$ starts and cannot contribute to a terminal triple: at least three roots remain at the exit. One must not apply the exit bound to an arbitrary earlier root in a halving run. Finally the nonordinary opening with first root below 5 has $H\ll q^{-1/2}$ by R51 §4, giving $O(L^4)$ fractions by brute counting of the two windows. This proves (1).

## 3. A bound for the extra factor of a terminal triple

For the ordinary triple of [the classification](terminal.md), fix the numerator r of $N/(nm)$ and impose $N\ge q^{3/2}r/L$. By [R51 §5](../../round51/r51-X/report.md),
$$ a s\sqrt u\ll L,\qquad r^2 u m^2=(r^2 n^2+s^2)(a n^2-u). $$
For fixed $a,s,u,r$ the same lemma's **proof** applies: make the quartic monic by multiplying the equation by the cube of its leading coefficient and replacing n by that coefficient times n. Its four roots are distinct real and imaginary pairs before scaling, and its splitting field is obtained by adjoining $\sqrt{au}$ and $\sqrt{-1}$. Include the primes dividing the multiplier, leading coefficient and nonzero monic discriminant, a product of polynomial size in $rL$. Thus the multiplicity is $O_\eta((rL)^\eta)$. Summing $L^2/(a^2s^2)$ gives
$$ \#\{\text{ordinary terminal triples with this r and }N\ge q^{3/2}r/L\}
 \ll_\eta L^2(rL)^\eta . $$
The bound does not assume $s=1$ and cannot be summed over unrestricted r for free.
