SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R54-X | A power bound simultaneous in all starts and all later roots on almost every grid

Use the two [original windows and distinct-root rule](../../round38/r38-X/report.md). Index the selected roots from 0; t denotes any index at least 2 that actually occurs. Put $\epsilon=10^{-13}$. We claim
$$
 \#\{q\in[Q,2Q):\ \exists\text{ reduced admissible }a/q,\ \exists t\ge2:
 \quad n_t^{1/2^{t-1}}>q^{23/32-\epsilon}\}
 \ll Q^{1-\epsilon}. \tag{1}
$$
In fact this bounds the **number of starting fractions** with at least one such t. It applies to terminating words (including the last root) and hypothetical infinite words. Thus on almost every denominator grid the [R51 all-length upper bound](../../round51/r51-X/report.md) for the normalized last root can be changed from a logarithmic improvement on q to a power improvement. We do **not** change the exponential base in t. The bound is compatible with all lengths being finite but very large. This is a paper argument, not a formalization.

## 1. Short data paying for all future height

If the first root is below 5, the [R51 §4](../../round51/r51-X/report.md) factorial estimate gives $O(\sqrt q)$ for every such t: apply it to the word stopped at t, with no need for a zero remainder. Otherwise all choices are ordinary ceilings. Write
$$
 n=n_0,\quad u=a n^2-q,\quad m=n_1,\quad \delta=u m^2-q n^2,\quad
 l=n_2,\quad P_3=\delta l^2-q n^2 m^2 .
$$
Here $u,\delta>0$ and $P_3\ge0$. They are **raw**, without any reductions. For a word counted by (1) put $s=9/4+8\epsilon$. By [R51 §1](../../round51/r51-X/report.md), or iterating $4B_{i+1}\le (4B_i)^2/P_i$ for raw denominators and numerators,
$$
 a^4u^2\delta\ll Q^s,\qquad
 \begin{cases} a^4u^2\delta^2\ll Q^s & (t=2),\\
 a^8u^4\delta^2 P_3\ll Q^{2s},\quad P_3>0 &(t\ge3).
 \end{cases}                                                        \tag{2}
$$
Indeed the root bound $n_t^2\le4B_t/P_t$ counts its own numerator with twice the weight of the next-denominator budget. This argument does not sum an error over t.

## 2. Three different counts in one box

Group $a,u$ dyadically at A,U. Put
$$ N=(Q/A)^{1/2},\quad M=Q/\sqrt{AU},\quad D=C Q^s A^{-4}U^{-2} . $$
Then $n\asymp N,\ m\asymp M,\ U\ll\sqrt{QA}$ (since $u<a(2n-1)$), and $\delta\le D$. The number in a box is bounded by **each** of
$$
 O(ANU),\qquad Q^{o(1)} A N D,\qquad
 O\!\left(AN\big(D/M+(MU)^{1/3}+U/\sqrt M\big)\right).                  \tag{3}
$$
For the first, fixing $a,n,u$ fixes q. For the second, fix $a,n,\delta$ and use
$$ u(m^2+n^2)=a n^4+\delta. $$
There are at most divisor-many choices for u. The divisor estimate here needs only the elementary $d(z)\ll_\rho z^\rho$ for each fixed $\rho>0$: $j+1\le p^{j\rho}$ for all large primes p, and the finitely many other primes cost fixed factors. All quantities have polynomial size in Q.

For the last count keep $a,n$ fixed. On the u interval with $a n^2-u\in[Q,2Q)$ the inverse root
$$ X(u)=n\sqrt{a n^2/u-1} $$
must be within $D/(cUM)$ of an integer since $\delta=u(m-X)(m+X)$. By (2), $A\ll Q^{s/4}$, so $U/Q$ tends to zero by a power. Uniformly, $|X''|\asymp M/U^2$ by direct differentiation. For an arc $\|X\|\le w$ and $1\le H\ll1/w$ with a sufficiently small implied constant, the normalized squared geometric sum of length H majorizes its indicator up to a constant. Expansion and the elementary [second derivative bound in R35 §2](../../round35/r35-X/report.md) give
$$ \#\ll U/H+\sqrt{HM}+U/\sqrt M .$$
Take H of order $\min(1/w,(U^2/M)^{1/3})$, using the trivial estimate if this is bounded. This proves (3) even for a short intersection. No irrationality or nondegeneracy of $au$ is required.

## 3. Only one corner could saturate

Suppose the bound (1) for fractions fails. Along a sequence tending to infinity a dyadic box has at least $Q^{1-\epsilon-o(1)}$ different starts. Pass to a subsequence with $A=Q^{x+o(1)}$, $U=Q^{y+o(1)}$. Then $x,y\ge0$ and (3) implies
$$
 y\le(1+x)/2,\qquad y\ge(1-x)/2-\epsilon,\qquad
 (7/2)x+2y\le 7/4+9\epsilon .
$$
In particular $x\le .301$. The last two error terms in (3) have exponents
$$ 5/6+x/3+y/6,\qquad 3x/4+5y/4 . $$
Both are below .995: $2x+y\le .875+x/4+5\epsilon$, and for the second use $y\le(1+x)/2$ if $x\le1/5$, otherwise $y\le.875-1.75x+5\epsilon$. Hence $AND/M$ must have exponent at least $1-\epsilon$. This gives
$$ 3x+(3/2)y\le 3/4+9\epsilon,\quad
 0\le x\le 5\epsilon,\quad 1/2-4\epsilon\le y\le 1/2+6\epsilon .             \tag{4}
$$
Neither bounding the number of solutions at fixed Pell norm alone nor comparing $u$ to $\sqrt Q$ independently of a gives this localization.

## 4. Escape from the corner requires a third rounding

For each fixed $a,n$ in (4), take the full u block, discarding the grid restriction on q if desired. Write $\theta=\lceil X\rceil-X$ and $Y=(X^{-2}-\lceil X\rceil^{-2})^{-1/2}$ when $\theta>0$. By the [short-progression estimate](progressions.md), apart from $O(U Q^{-10^{-10}})$ choices we have
$$ Q^{-.0001}\le\theta\le1-Q^{-.0001},\qquad \lceil Y\rceil-Y>Q^{-.0001} .$$
Consequently $\delta\gg U M Q^{-.0001}>Q^{1.249}$ and $P_3\ge\delta Y Q^{-.0001}>Q^{2.37}$, since $Y\gg X^{3/2}$. These violate (2) for either t case. The total remaining number is
$$ O(ANU Q^{-10^{-10}})\le Q^{1+9\epsilon-10^{-10}+o(1)}, $$
contradicting the lower bound. This finishes (1). In particular it is not enough just to discard subpower-probability exceptions in the rounding lemma when claiming this particular power bound.

[Internal audit](../r54-redteam/report.md) · [Exact word checks](words.py)
