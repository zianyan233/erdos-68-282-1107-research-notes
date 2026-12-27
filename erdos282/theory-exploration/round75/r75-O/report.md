SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R75-O | Peaks before short drops and arithmetic of the third inverse layer

Assume the [R74 menu](../../round74/r74-O/report.md), notation and hypotheses, $X\le A\le 2X$. Write the pair-count bound as $X^{9/8}(\log X)^{-w+o(1)}$. Two gains are available.

1. If A was reached by a rise, that rise must be **one**. Add $5/8$ to every R74 weight. In particular the resulting weights for two and three post-drop rises are $9/8$ and $41/32$.
2. Without assuming a preceding rise, for $r\ge4$ consecutive post-drop rises of three take
$$ w=\frac{21}{32}+\frac{245}{2048}+\sum_{j=4}^{r-1}2^{-j-1}. $$
One can add the gain in 1 to this as well. Fixed r only. The proof finds the exact cost of the third inverse layer for the simultaneous nonresidue test, not the optimal cost for the orbit.

## The peak

From R73, $b=AP-B\equiv A\bmod3$, $3\nmid A$, $P\equiv-1\bmod3$. On a preceding rise by e with choice L we have $b=((A-e)L-A)L$. For $e=3$ this requires $L^2-L=1\bmod3$, impossible. For $e=1$,
$$ (A-1)L^2-AL=AP-B . \tag{4} $$

The new line $A=B+3s=0\bmod p$ thus requires $L^2=B=-3s$ modulo p, excluding $p/2+O(\sqrt p)$ values of h there. It meets the previously tested lines $B=-3j$ at only $O_r(1)$ residues.

On the old line $B=0$ a further gain is possible. We already excluded $\chi(-s)=-1$. For $sP^2=-1$ and $P\ne0$ substitute $s=-1/P^2$ in (4). Multiplying its discriminant by $P^4$ gives
$$ 9+12P(P^2+3) . $$
We may forbid h if this and the expression with $-P$ are both nonsquares, since there are only the two possible roots of $sP^2=-1$. To count the new h, count nonzero parameters t in the role of P satisfying
$$
 \chi(-4-3t^2)=1,\qquad
 \chi(9+12t(t^2+3))=\chi(9-12t(t^2+3))=-1 .
$$
The first sign gives exactly two h since $t^2(2h+1)^2=-4-3t^2$. Each such h is counted for exactly two t, so the number of new exclusions equals the count of t. These three polynomials are squarefree and pairwise coprime over the rationals: the two cubics sum to 18, their critical points have $t^2=-1$ and are not roots, and $t^2=-4/3$ makes the cubics $9\pm20t$, nonzero. Thus outside finitely many primes the [Weil bound](https://people.cs.uchicago.edu/~laci/reu02/paley.pdf) as used in R74 gives $p/8+O(\sqrt p)$. This adds $1/8$ disjointly to the B line; the A line adds $1/2$. The rectangular sieve of R74 applies unchanged.

## An exact character dependency at depth three

Write $\chi$ for the character modulo a good prime. $T_2$ has $1,-1/2$ and, if $\chi(-7)=1$, two more roots $(1\pm\sqrt{-7})/4$. Under $F_3$, the first contributes two rational preimages $1,-1/3$, the second contributes two exactly when $\chi(-5)=1$. For the last two the discriminants are $-2\pm6\sqrt{-7}$, which are **both** squares exactly when $\chi(-1)=1$ since
$$ -2\pm6\sqrt{-7}=-(3\mp\sqrt{-7})^2 . $$
Thus outside finitely many primes
$$ |T_3|=2+2\,1_{\chi(-5)=1}+4\,1_{\chi(-7)=\chi(-1)=1}. $$
The signs of $-5,-7,-1$ are independent on the reduced classes by square-class independence and quadratic reciprocity. Averaging $2^{-|T_3|}$ gives $(1/4)(5/8)(3/4+1/64)=245/2048$ by [Mertens in progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf). In particular treating the two last discriminants as independent would be incorrect.

At any fixed depth j the two stems $1,-1/l$ survive, and these are the only preimages of 1 under $F_l$. The preimages of $-1/(l-1)$ have discriminant $-(l-1)(3l+1)$. If all those discriminants for $2\le l\le j$ are nonsquares, only the two stems remain. Their simultaneous sign test has density at least $2^{-(j-1)}$: all the integers are negative so no odd subproduct can be a rational square. Equivalently complex conjugation supplies that sign pattern, and the character image has at most $2^{j-1}$ elements. The resulting contribution to the sieve is at least $2^{-j-1}$. This replaces doubly exponential decay by a guaranteed geometric lower bound. It does not prove divergence of the total weight.

**Limit.** We count allowed height pairs in the stated short-drop branch. Neither a preceding rise nor a long forced run has been proved necessary on all infinite paths, and no density of visits is inferred.
