SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R24-O | Candidate: two uniform ranges for odd valuation witnesses

[Round 23](../../round23/r23-O/report.md) obtained exact prime-power return mass, not a large squarefree part. Work toward removing the moving-prime ambiguity. The fixed-degree hyperelliptic estimate in [R14-O §§3,7](../../round14/r14-closeout/revised_O.md) needs its *full* dependence on degree checked before varying the lag. No Lean verification.

1. At an early cut $i$ and lag $n$, evaluate $P_i(Y)-z_i$ at $Y=b_{i+l(n-1)}$. Degree fixed, coefficient height $O(1+2^i)$, no multiple root if $z_i$ is not a critical value (for large inputs guaranteed by the finite set). The logarithm of the log height of $Y$ is about $(i+ln)\log 2$. The hyperelliptic estimate should force squarefree log size at least a positive constant times $n$ when $2^i$ is sufficiently small compared with $n$. At prime lag remove primes dividing $D_{i,1}$ and $2b_i+a_{i+1}$ at log cost $O(2^i)$; then odd valuations give true first-entry primes. For general lag $n$, cost for all earlier periods is $O(2^i d^{n/P^-(n)})$, with $d=2^l$.
2. At very late cuts and lag $n$, evaluate the exact-period polynomial in the reflected input. Bound its integral primitive coefficient height, and remove primes of bad specialization via explicit resultant/discriminant bounds including collisions with proper periods and with the critical input. Determine the uniform range in $n$ relative to $\log i$, using the full explicit hyperelliptic theorem for varying degree. R14's fixed-menu notation alone does not license this step. Seek stronger coverage or a fundamental obstruction between these ranges.
