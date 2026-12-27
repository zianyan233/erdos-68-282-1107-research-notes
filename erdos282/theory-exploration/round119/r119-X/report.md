SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R119-X | Bidirectional obstruction encountered in the construction search

I tried to use a two-coordinate multiplicative recurrence with growth ratio \(\phi\), to avoid the coefficient obstruction at doubling. Put \(T(x,y)=(y,xy)\). A rational identity \(F-cF\circ T=1/N^2\), with positive rational c and rational Laurent polynomial N, would give the desired type of telescope if the specialized roots \(c^{-i/2}|N(T^i(x,y))|\) were integers with ordinary greedy growth, the starting value rational and the remainder tending to zero.

The following explains why I stopped searching among balanced N, including inversion-symmetric products of traces with arbitrary real coefficients. Suppose the support of N contains the negative of every one of its exponent vectors and is not just the origin. Then the identity above is impossible for any \(c>0\).

On the real positive torus write \(z=(\exp v_1,\exp v_2)\). In log coordinates T has symmetric matrix \(A\) with eigenvalues \(\phi,-1/\phi\). Both eigenspaces have irrational slopes, so the leading monomial of any nonzero Laurent polynomial in the direction of either eigenvector or its negative is unique. For N its exponent along each such direction is strictly positive by balance. Along an orbit \(T^j z\) with both eigencomponents nonzero, \(1/N(T^j z)^2\) therefore decays doubly exponentially in both directions. Choose z off all countably many zeros or poles used below.

At the positive end F must tend to zero doubly exponentially or (only when \(c=1\)) a nonzero constant. Indeed its leading exponent is a linear form in the log coordinates from the difference of the leading exponent vectors of numerator and denominator. A positive rate is incompatible with the identity because the next rate is multiplied by \(\phi\); a zero rate gives a constant limit since irrational slope makes the exponent vectors equal. The negative end has two alternating directions. From \(F_j=cF_{j+1}+o(1)\) with \(F_j=F(T^j z)\), if either parity grows, both do; then \(F_j/F_{j+2}\to c^2\), impossible since the positive leading log growth rates differ by a factor \(\phi^2\). If either parity tends to zero so does the other; otherwise the limiting constants satisfy the same relations and require \(c=1\).

Thus for \(c\ne1\), summing the identity weighted by \(c^j\) over all integral j gives a strictly positive series equal to zero. For \(c=1\) it gives the difference of two constants depending only on the signs of the two eigencomponents. Now replace v by \(s v\), with v chosen so that all the countably many leading monomial comparisons for N along \(A^j v\) are strict. Let s tend to infinity off the countable exceptional sets for zeros and poles (use v generic for F as well). Every term tends to zero because the maximum exponent is positive; outside a fixed finite set of j the doubly exponential majorant is uniform for \(s\ge1\), since the normalized directions approach the three relevant eigenrays. This contradicts the same strictly positive constant.

No inference about the value of an arbitrary series without the proposed identity is warranted. A separate exact half-gap attempt in orbit.py uses \(t=z^2+1\) with z even and \(R=1/(t^2(t^2-1))\). The first two roots on the large branch are \(t^2\) and \((2t^3-t+1)/2\). The polynomial part of the third reciprocal root at infinity has rational coefficients but undershoots it; the proposed exact polynomial ceiling fails.

