SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R34 internal mathematical review

**Odd.** The shortest powered-colour graph leaves branching in four cases. It cannot replace the old colour test as-is. The first refinement run exited 1 with KeyError (41,39): a terminal successor had no outgoing adjacency list. Treat it as having empty reachability. Count **every** non-reversing edge rather than just the first edge at a vertex. The certificate uses up to four symbols, retaining all allowed colours when the sum is zero at the available precision. [Independent scan](audit_o.py) uses the upstream words, enumerates every final length-plus-one window with brute digit lifts and tests recurrent vertices without first imposing any shorter-window colour restrictions. The final counts agree. No use is made of a smaller test modulus on the two-division words: an exploratory reduction to p squared still exhibited branching through length six.

The powered product may agree on distinct units; it is not invertible globally. The proof restores the lost digits only after knowing the stripped inputs coincide modulo p. A zero sum in the limit gives a fixed tail by reflection, not an angular value. These arguments constrain the hypothesized surviving words; no density assertion about prime values themselves follows.

**Square.** The large divisor of b case must recover n from a congruence with up to $X^{o(1)}\sqrt B$ roots and potentially many copies. Both charges are included. In the first large divisor case n divides j because the chosen divisor divides n. The linear rotation counts use separation from zero in addition to mutual separation. Fejér bounds are summed by the positive product of frequency, modulus and shift; there is no assumption of independence of different progressions. The product bound is uniform even when the selected residue depends on the modulus.

[Exact arithmetic sweep](../r34-X/scales.py) tests 55,200 inputs, including 6,977 with overlapping gcds and 22 second-step zeros. A separate [subtraction audit](audit_x.py) checks 13,420 cases (24 zeros), coprime partitions, both large-divisor centres, and three small numerical checks of the frequency regrouping. Small examples do not prove a discrepancy exponent. The upper bound on the number of starts does not exclude an exceptional infinite orbit or handle defects beyond the power cap.

**Reproduction.** Two executions of python3 -B round34/replay.py matched exactly. [Ledger](../replay.json): nine subprocesses with source digests, zero statuses and empty stderr. Internal review in this session, no Lean verification or external referee.
