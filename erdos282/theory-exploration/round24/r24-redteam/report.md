SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R24 | Internal mathematical red team

Same-session audit with separate finite implementations. Not an external review, a Lean check, or a verification of all prior imported arguments.

## Odd

* Checked the degree and twist dependence against Theorem 2.2 (2.6) linked in the [proof](../r24-O/report.md): take **one** archimedean place after integral clearing, and one log of the bound on logarithmic height. The phase and iterate are different objects. Replacing the varying degree by a fixed constant would be invalid.
* Rechecked monicity: for a row $A/B$ the next denominator is $a_j B^2$, not $a_j B$. Thus $A-BT$ itself is monic. Zero must be removed twice. The hyperelliptic hypothesis is satisfied by the remaining exact factor, not generally by the raw return polynomial.
* Reduced cycles may shorten. Cancelling a derivative minus one at a fixed residue fails in positive characteristic. The divided-difference proof retains that case. The resultant uses only a **proper** divisor $m$, so $2m\le n$; no claim for a full-degree discriminant is needed. The critical input is a separate deletion even at perfect base period.
* [Phase test](../r24-O/periods.py) checks 808 phase-prime pairs and 2,409 reflected first entries. [Polynomial audit](audit_o.py) constructs the integer exact factors of the auxiliary $T(T+1)$ through lag eight by long division. It detects 3 multiplier-one collisions and 2 others, and 133 odd valuations among 136 nonzero exact cases. The auxiliary test is not a sample of surviving low words.
* The early estimate cannot be advertised as covering general composite lags. The late estimate requires $i$ exponential in $n$; the two ranges do not join.

## Square

* Recomputed strict bounds $s>14h^3,n>97h^5$ for the last two halvings. The ceiling can fail to equal the ceiling of a rational approximant without a spacing argument; spacing here is at least $1/(2h)$. For $h=1$ the difference of squares can vanish and requires the separate branch.
* The first numerator is $q^2$, not $q$. At the next step the gcd is with $m^4$ after reduction, not just $m^2$. The split at $m^{1/91}$ gives a lower bound, not optimality. Checking a fixed window cannot locate the exit after an arbitrarily long run.
* [Exact replay](audit_x.py) uses only subtraction, exact fractions and integer square roots to choose all six roots. The initial test design $h=p^8,r=4p^7(p^{11}+1)$ actually gives $q=1$ because the valuation in the third root is four. Retained it as a control and added $r=4p^6(p^{11}+1)$, giving seven nonintegral exits. All 654 inputs passed including 16 unit-gap exits.
* [Graph](../r24-X/gaps.py) and independent undivided-equation enumeration agree on exclusion of four DD-free edges. Checked the need for a sixth unit state. There is no general reduction to square units modulo seven. No treatment of nonsquare odd centers outside the stated hypothesis is claimed.

[Ledger](../replay.json) includes three regression checks. All seven exit zero, stderr empty, second complete replay byte-identical. These finite checks are not proofs of the asymptotic statements.
