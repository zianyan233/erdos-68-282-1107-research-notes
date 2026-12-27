SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R49-O | Dynamic cost before a low first loss, without a prime-density assumption

On a final climb in a bounded-ratio height strip with no 3 in the denominator, a level T divisible by a present p and satisfying $T=1\bmod3$, $T=2\bmod5$ for $p\ne5$ (replace 5 with 17 for p=5) forces an excess jump nearby by [R41](../../round41/r41-O/report.md). All denominator primes persist inside a strip whose top/bottom ratio is below 9/2. A new prime dividing a choice and not yet in the denominator enters it by the step law. Thus one can charge the **time of first introduction**, not just a selected initial band.

Try bounding the integral over first-crossing height of the truncated harmonic mass of currently present primes by the actual excess. Tile the remaining heights to a low loss by disjoint geometric strips, testing on each one the primes already seen by its start. For a strip of width G at height comparable to G, handle $p\le\sqrt G$ by CRT second moment and larger p by bounded multiplicity. For much shorter strips near the top, control overlaps by the logarithmic ratio of total height and G, or a more refined argument. Do not count the same exceptional jump repeatedly; its different crossed levels can pay only once each.

[Finite test](dynamic.py) checks both local forcing moduli and overlapping level sets. It does not certify the proposed dynamic bound.
