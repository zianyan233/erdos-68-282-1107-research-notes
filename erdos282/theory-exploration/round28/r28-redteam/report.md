SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R28 | Mathematical red team

Internal review and separate implementations, not independent external review or Lean.

## Odd

* **Counting bug in preliminary argument.** An arbitrary last positive switch after the last descent costs another growing offset. That would invalidate the bound. The corrected proof uses the first nine-equal run; a delay beyond 1,600 jumps pays at sixteen distinct internal centers. When a nonsquare pair is used, only the localized prefix or those bounded blocks are inspected.
* **Sign losses.** The original two shifted tests can both fail (for example $v=25,d=831$). We do not exclude that case. The proof counts joint losses logarithmically. Eight shifts with naive independent-sign costs would fall just short of the target: entry seven repeats entry one modulo squares. The equality of classes helps only at that center; densities from different centers are added using distinct offsets, never assumptions on correlations.
* **Finite certificates.** [Alternative traversal](cross.py) uses monic integral inverse roots rather than rational arithmetic. It enumerates dips by the square root rather than the ratio and finds 67 scaled pairs. The only failed extension is $(909,109,21)$; both its own triple and all 500 left extensions ending in $(909,109)$ fail. Independent threshold closures have sizes 2, 65, 2,121 and 2,123. The earlier graph input was also rerun. [Forward finite-field test](audit_turn.py) enumerates starting residues, not inverse branches; 24 nonsingular sign hits at the eighth shifted center, none admitting the path. These small primes do not verify the uniform analytic estimate.

## Square

* **Zero constant term.** The divisibility $L\mid a_{i+2} B^4$ alone gives no estimate when $h=c$. The candidate had used a small-loss condition to avoid the following D. The revised proof splits that case off via a quintic and imports the earlier DD obstruction only for consecutive D. For $j=h$ the cubic actually shares a linear factor, so a blanket nonzero resultant assertion would be false. [Exact stripping](../r28-X/polynomial.py) includes 159 cubic and 79 quintic collisions at the coefficient level. The latter are not asserted to be realizable orbits.
* **Divisor strength.** The stronger $d_{i+1}\mid B^2$ uses divisibility of both $L$ and $m^2$ by $d_{i+1}$. It does not follow by taking a square root of a bound on $L$. [Direct reduced trajectories](audit_x.py) check this relation, both polynomial identities, and the D cost, including 42 cubic collisions and 2,754 quintic rows. The 4,387 sampled DD cases are finite and do not violate a limsup theorem. The [initial sweep](../r28-X/split.py) separately checks 21,358 rows.

## Adjudication

Retain both paper implications. Neither handles the whole counterexample space. In particular the first-crossing result needs a charge for large upward jumps, and the square result does not rule out trajectories without rational gaps or with large reduced numerators. Finite replay tests check no asymptotic statement on their own.
