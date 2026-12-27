SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R26 | Internal mathematical red team

Same session, separate implementations. No external referee or Lean certification. The replay does not verify infinite quantifiers.

## Odd

1. **Prior-art correction.** The even-centre switch filter is already in [FOUR](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/updates/2026-12-20/synthesis-wave/FOUR.md); the positive square-class filter and triple graph are already in [R2 §6](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT_R2.md). The small weighted graph gives maxima 16 and 64 at 5 and 7, but even 11 admits positive cycles in the relaxation. A [second graph check](corridor_check.py) confirmed this. This is why the work moved to the actual position of the last change, not a new claim of existence of long ladders.
2. [Reduced graph](../r26-O/graph.py) and [dual potential](audit_o.py) agree for letters through 315. They cannot be extrapolated: the larger graph has a nonconstant cycle. Replayed the earlier full graph checker through 999, including its necessary fourth-letter split. It is the full certificate, not the restricted test, used in the proof.
3. The normalization in the exit test is by the **whole** repeated jump, not merely its squarefree part. [Forward elimination](exit_check.py) checks all 296 ratios in reverse direction from [the search](../r26-O/exit.py), using original triples to derive the input list. No initial denominator constraint is imposed, so absence in the image suffices. A witness prime may divide the unnormalized common factor; it is used for the splitting field only.
4. It would be invalid simply to assume good reduction of the degree-32 polynomial. For ratio $1/9$ in the new-to-old letter convention, the critical value at depth three already gives $F_1(F_2(F_3(1)))=-1/81$. The proof instead lifts residue Frobenius and acts on distinct roots; unit leading coefficient and integrality suffice even at the small witness.
5. The crossing is measured from the specified start, not from the last local maximum. Reviewed the charge of a crossing with a large rise to the **last** excess rise in its last $L$ edges. It covers at most the size of that rise plus $JL$ levels. The sieve has constants depending on fixed $m$; the growth bound uses separate CRT with a menu independent of $m$ after suppressing negative jumps. Neither gives full time density or a polynomial one-prime price.

## Square

1. Rechecked that $h$ is odd, $s$ is the denominator of $r/(2h)$ (not $r/h$ in the normalization of the ratio), and $(2u^2-s^2,s)=1$. Since $h\mid n^2$, the denominator $s^2$ of $n/h$ squares again. Verified the $J$ divisibility without cancelling $l$ modulo $J$.
2. The candidate equality case does not survive $t/l>8\sqrt h$; the nonzero multiple has positive sign. The $Z$ exponent in the final bound is five after cubing and applying $t^6\le4C^2Z^2$. The denominator price is at $i+3$, not the root carrying $H$.
3. The two sides of $C$ cannot both be treated as odd. Checked the odd primes separately, and retained the factor two on the $B$ side. [Local enumeration](../r26-X/packet.py) tested each type of modular lift and 12,653 first D inputs. [Independent test](audit_x.py) found 1,318 relaxed tuples meeting the congruence skeleton and checked the exit numerator by rational subtraction. They are **not** actual D,O,D examples.
4. The count is for gaps with an explicit size cutoff on $Z$; a sparse set of gaps may still contain every actual visit. An incoming class switch has not been ruled out.

[Ledger](../replay.json): ten executions including the two prior checks, zero exits, empty stderr and byte-identical second run. The only external workspace script is the earlier odd-repository graph certificate, hashed in the ledger.
