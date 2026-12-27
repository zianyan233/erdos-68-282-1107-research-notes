SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Round 25 | Internal red-team record

Same-session adversarial review, separate arithmetic implementations, no external referee or Lean validation. No claim to have found a survivor or proved either conjecture.

## Square

* **Correction to the working model.** An outgoing D means the reciprocal at its source is an integer, so the candidate's variable $q$ is exactly one. The preceding rational gap need not be an integer. Its rounding correction need not even be positive; [direct tests](audit_x.py) include 31 negative cases. The proof treats negative and zero corrections separately.
* Checked the index of the cost: D at $m=n_{i+1}$ gives a unit numerator at $i+2$, and $Z^2$ at $i+3$, not at $i+2$. Verified the factor 2 in $t^4\mid 2HZ$, and used $t^3$ only after multiplying by the integer $l$. The zero value of $K^2-L^2l^4$ cannot be discarded by a size argument: the separate divisibility by $t^3$ is needed. Cross-checked $225/2+10\cdot18=585/2$.
* The first direct scan had no D,O,D in its 30,912 truncated cases, so would be vacuous as a check of the key prices. Instead reversed the search: 1,016,240 even divisors above $(h+1)/2$, including 378 square cases with the first D relaxed, so tests of downstream arithmetic run on actual integer data. None of the 534,746 candidates with $H>2C$ give squares. [Proof §4](../r25-X/report.md) gives the exact hypotheses of the finite conclusion. This does not check every incoming/outgoing combination at once.
* The denominator and congruence inequalities are paper arguments. The density ceiling does not force any D to occur. The need for the incoming class condition remains open.

## Odd

* In the quotient at lag $p^k$ every shorter base period divides $p^{k-1}$. This is false for arbitrary composite increments, so the proof is restricted to prime powers. An old prime need not have valuation one but has trivial character. The lag prime is excluded by both local differences being nonzero; this uses a cycle of length greater than one. A fixed zero state is a counterexample to treating the trigger as automatic.
* A critical contribution can switch after entry; assuming it freezes at the first hit is false. [Separate checks](audit_o.py) found 12 unstable starts in 414 auxiliary critical tests. The proof leaves an extra step after reaching the displacement valuation and allows for the first entry. A critical prime of exact period $n$ hits only one of the $n$ progressions in this phase. Thus the cost is summed once, not $n$ times.
* Verified the 521 example directly with the rotated row list, an enumerated set of squares, and the short-cycle reduction of ten exponents. Rechecked the arithmetic progression of signs algebraically. The local scan includes fixed cycles in its denominator; no frequency claim about actual integer survivors follows.
* The mixed-sign estimate is conditional, and the terminal cutoff for the fixed mask is not uniform over seeds. Distinctness across slots refers to the same actual orbit.

[Replay](../replay.json): three regressions and four round scripts, exit zero and empty stderr; second run identical. During initial exploratory editing the cycle grouping in probe.py was accidentally placed after a dedented print (IndentationError, exit 1); the print was moved after the grouping before the successful runs.
