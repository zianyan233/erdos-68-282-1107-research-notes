SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R120-X | Closing the delayed-product synthesis branch

A candidate rescue of R118 was to use delayed products, so that the troublesome fractional correction in the scaled tail could be absorbed in an earlier root. The following rules out **all such products**, not just ones checked in a search. It does not address arbitrary orbits.

Use \(v_{j+2}=(v_j+1)v_{j+1}-1\) from integers \(v_0,v_1\ge2\). Choose any finite list \(a_0,\ldots,a_r\) of nonnegative integers with \(a_0>0\) and set \(n_i=\prod_{j=0}^r v_{i-j}^{a_j}\). As before all these choices on a sufficiently late tail are ordinary greedy since the log ratios tend to \(\phi=(1+\sqrt5)/2\). We show the proposed sum of inverse squares is irrational.

**Clearer.** Put \(e_d=0\) for \(d\le0\) and
\[
 e_d=\max_{0\le k<d}\sum_{\substack{0\le j\le k\\ j\equiv k\bmod4}}a_j,\qquad
 m_d=e_d-e_{d-4},\qquad M_i=\prod_{d\ge1} v_{i-d}^{m_d},
\]
where missing a entries are zero. The product is finite since \(e_d\) is eventually the largest residue-class total E. For \(j\ge1\), \(v_j\mid v_{j+4}\) polynomially: writing \(a=v_{j-1}+1,\ u=v_j,\ z=v_{j+2}\), the ratio is \(a(z+1)z-au-a+1\). Thus \(M_i\) clears every \(n_{i-t}\), \(t\ge1\), on any fixed tail starting after index r. Indeed assign demands \(a_j\) at distances \(t+j\) in increasing order to capacities \(m_d\) at weakly smaller distances of the same residue. The available cumulative capacity at distance D is \(e_D\), at least the demand in that residue through D by definition. The quotients are polynomials provided the earlier variables in the ratio formulas have been included.

**Near-integer rigidity.** If the sum of such a tail is rational, \(C_i=M_i^2\sum_{k\ge i}1/n_k^2\) has bounded denominator. With weights relative to \(v_i\), the root and clearer have weights w and l where
\[
 w=\sum a_j\phi^{-j},\qquad l=(1-\phi^{-4})\sum_{d\ge1}e_d\phi^{-d}
 \le (1-\phi^{-4})\phi w <\phi w.
\]
Here \(e_d\le\sum_{j<d}a_j\). Hence \(C_i=(M_i/n_i)^2+o(1)\).

Every fixed Laurent monomial in consecutive v's is, up to \(o(1)\), an integer polynomial in a sufficiently early pair of those or preceding variables. To see this, first express the monomial as a quotient of polynomials in an early pair \((x,y)\), each with top monomial of coefficient 1 for weights \(1,\phi\). Binomial expansion of the denominator about its top monomial to finite accuracy gives a finite sum of integral Laurent monomials of nonnegative weight up to \(o(1)\); all lower terms have strictly smaller weight, and only finitely many powers matter. Now go backwards one place, \((x,y)=(Y,(X+1)Y-1)\). A monomial \(x^a y^b\) yields terms
\(X^{b-j}Y^{a+b-k}\), \(0\le k\le j\), by expanding the power of \(1+1/X-1/(XY)\). Again retain only nonnegative weights, so the expansion is finite. When \(b<0\) any retained term with a negative exponent has its positive exponent strictly below a. When \(a<0<b\), j is at most b, so a surviving nonpolynomial term must have negative second exponent and positive first exponent at most b. Thus in at most two backward steps the positive exponent of every still nonpolynomial term strictly decreases. Ordinary polynomials stay polynomial under the substitutions. This proves the assertion, also after any further fixed backward shift.

Consequently \(C_i=P(v_{i-L},v_{i-L+1})\) eventually for one fixed integral polynomial P and large fixed L: a bounded-denominator sequence tending to zero is eventually zero. The exact four-step equation
\[
 C_{i+4}=(M_{i+4}/M_i)^2 C_i -
  \sum_{j=0}^3 (M_{i+4}/n_{i+j})^2
\]
then holds as a polynomial identity in that early pair. Indeed each quotient is polynomial by the matching and the four-step ratio, and a nonzero polynomial cannot vanish along the growing pair by the irrational limiting weight ratio.

**Contradiction at a real periodic orbit.** Evaluate this identity on the cycle \((-1,0,-1,-2)\) repeated. Every polynomial four-step ratio evaluates to 1, also at a zero factor by the explicit formula. Therefore the C terms cancel. Each residue class accounts for E factors of \(M_{i+4}\), counted with multiplicity, since the \(m_d\) telescope. Choose a shift \(0\le j<4\) for which \(n_{i+j}\) uses E factors of the zero residue. In its matching all those capacities are used, and no unmatched zero remains. Thus the corresponding quotient evaluates to a nonzero real number. A positive sum of squares cannot vanish.

For the original construction target the useful lesson is that a reset must evade this specialization, not merely incorporate more delayed products.

