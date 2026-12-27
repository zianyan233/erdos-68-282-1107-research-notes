SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R79-X | A two-root transfer and an unrestricted five-term count

Write $b(R)$ for the largest integer whose square divides the reduced denominator of a rational R (including $b(0)=1$). Use ordinary square greedy with distinct increasing roots. There is **no squarefreeness condition** in the following results.

**Transfer.** For a family of rational remainders $\mathcal F$ suppose
$$ \#\{R\in\mathcal F:b(R)\le X\}\ll_\epsilon X^{\beta+\epsilon},\qquad \beta\ge1/2 . $$
Across all $a/q$ in lowest terms, $q\le Q$, the number which after two ordinary choices $h<k$ reach a member of $\mathcal F$ is
$$ \ll_\epsilon Q^{\max\{5/6,\;9\beta/(4+4\beta)\}+\epsilon}. \tag{1} $$
In particular any $\beta<4/5$ gives a sublinear all-denominator count. For the [R77 exact 3/2 terminal row](../../round77/r77-X/report.md) one can take $\beta=3/5$. Thus **all ordinary five-root terminating inputs ending in this row** have count $O_\epsilon(Q^{27/32+\epsilon})$, uniformly over the sizes of their square parts. This complements the stronger squarefree-only estimate of [R78](../../round78/r78-X/report.md).

## 1. Two-sided constraints

For $t=b(a/q)$ and $b=b(R)$, set $D=\operatorname{lcm}(b,t)$, $h=g u,k=g v,(u,v)=1$, $L=g u v$. The two-term sum has reduced denominator $L^2/(L^2,u^2+v^2)$, dividing the LCM of the two state denominators. Its square-part root divides D. Each prime of uv is absent from $u^2+v^2$, so
$$ uv\mid D,\qquad L\mid D (u^2+v^2). $$
For the latter, cancellation of s powers costs at most $\lceil s/2\rceil$ powers from L. Therefore at fixed b and t at most $O_\epsilon(D^\epsilon)$ different pairs $(h,k)$ occur, simultaneously over **all** endpoint fractions: u and v divide D and L divides a positive integer at most $2D^3$.

Comparing each endpoint against the other and the two-term sum gives
$b\mid\operatorname{lcm}(t,L)$ and $t\mid\operatorname{lcm}(b,L)$. Thus, writing $j=(b,t)$ and $U=t/j$,
$$ b t/j^2\mid L,\qquad b U^2\le t L . \tag{2} $$
Indeed at a prime with different endpoint orders in b and t, L must have at least the larger order. The loss of j in (2) cannot be omitted in general.

## 2. Combining inverse multiplicity with the forward grid

Work dyadically with $h\asymp H,k\asymp K,t\asymp T$, using S for the count in a box. We have $H,T\ll\sqrt Q$, $K\ll H\sqrt Q$ by the positive remainder denominator after subtracting $1/h^2$. These use $a/q\le4/h^2$, valid at $h\ge2$. For $h=1$ the existence of the next ordinary ceiling $k\ge2$ gives $a/q<2$. Hence all parameters are polynomial in Q by (2).

Given a tail R and U, t has at most $\tau(b)$ choices since $j\mid b$. For dyadic $U\asymp V$, (2) gives $b\ll HKT/V^2$. The pair count and the assumed tail count yield
$$ S\ll_\epsilon Q^\epsilon(H K T)^\beta . \tag{3} $$
Indeed the factor $V^{1-2\beta}$ is at most one, and dyadic losses are absorbed by taking the input epsilons sufficiently small. For a fixed pair and R there is only one input.

There are also two grid bounds:
$$ S\ll Q^2/(T H^2),\qquad
 S\ll HT+Q^2H/(T K^2). \tag{4} $$
For the first there are $O(Q/T)$ denominators, since $t^2\mid q$, and each allows at most $4Q/H^2$ positive numerators up to absolute constants. For the second, fix h and t. Distinct reduced fractions with denominators divisible by $t^2$ are separated by $t^2/Q^2$ (use the cross determinant). They are in an interval of width $O(1/K^2)$ above $1/h^2$ since the next ceiling is k. Sum this bound over h and t.

If the first summand of the second bound dominates, then $S\ll HT$ and $S^3\ll(HT)^2 Q^2/(T H^2)\ll Q^{5/2}$. Otherwise (4) gives
$$ (HKT)^2\ll H Q^4/S^2\ll Q^{9/2}/S^2 . $$
Substituting in (3) yields (1) after summing the boxes.

## 3. The three-root input to the transfer

In R77 notation, $p>r$, $Z=p^2+2r^2$, $l=d\lambda$, $d\mid Z$. For fixed p,r,d the number of scales with $b\le X$ is
$$ \ll \min(p^2/r^9,\ X/(p^3 r^5)) $$
by the first gap and the exact denominator cost in R77. The divisor bound and dyadic p summation, balancing at $p^5=Xr^4$, give $O_\epsilon(X^{3/5+\epsilon})$ after summing r (the r exponent at balance is $-33/5$). This exponent cannot be lowered for the full row: the construction below supplies $\gg X^{3/5}$ entries.

Take $r=1$, $p\asymp Y$ and l a multiple of 16 between $Y^2/16$ and $Y^2/8$. If the square-part root of $p^2+4$ is bounded by an absolute constant, the unreduced denominator already gives $b\ll Y^5$. We only need a positive proportion of such p. For $A<d\le Y^{2/3}$, the congruence $d^2\mid p^2+4$ allows $O_\epsilon(d^\epsilon)$ classes modulo $d^2$ (at 2 the number is bounded since the 2-order of $p^2+4$ is at most three). This costs $O_\epsilon(Y A^{-1+\epsilon}+Y^{(2/3)(1+\epsilon)})$ p. For $d>Y^{2/3}$ write $p^2+4=m d^2$ with $m\ll Y^{2/3}$. For each m the ratios $p/d$ lie within $O(\sqrt m/Y^2)$ of $\sqrt m$ since $d\asymp Y/\sqrt m$. Distinct ratios have spacing $\gg m/Y^2$ and equality fixes p,d by the equation. This costs $O(1)$ per m. Choosing A large proves the assertion, so R77 gives $\gg Y^3$ distinct entries. Hence the order by b has exponent exactly $3/5$ (up to the upper epsilon).

**Boundary.** The transfer is for two preceding choices, not arbitrary length. Counting by b is stricter than counting by the entire denominator; (1) itself does not permit iteration without another square-part estimate. This does not control the other three-term tails.
