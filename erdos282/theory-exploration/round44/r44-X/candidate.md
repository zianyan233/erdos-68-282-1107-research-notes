SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R44-X / work in progress

Test an all-height necessary condition on a finite original word $(n_1,\ldots,n_m=N)$ with reduced denominator q. Let $W=\prod_{i<m}n_i$. At each p write $h=\max v_p(n_i)$, $f=v_p(q)$, $e=v_p(N)$. A lower bound on the number of maxima is $z=1$ for $2h=f$, otherwise 3 for inert primes, 2 for others. Thus $\prod p^{zh-e}\mid W$. [First exact test](budget.py): a plain short-word scan gave zero inert triples, so add actual greedy words satisfying the congruence modulo the prime square; these examples have q determined after choosing all roots. They do not supply a word at fixed q with N arbitrarily large.

Next audit the sharper 2-adic cost $z=4$ for $2h-f\ge2$ (and the refinement using mod 8). Compare all the forced preterminal mass with the exact identity
$$
 W/N^2=n_1^{-2}\prod_{i<m}(n_i^3/n_{i+1}^2).
$$
In particular isolate what pays for missing the earlier inert markers at the final root and what is paid for a higher maximum before that root. Look for actual restrictions independent of a prescribed upper bound on N, not just a restatement of the maximum-multiplicity rule. Recheck against [R22](../../round22/r22-X/report.md) and [R40](../../round40/r40-X/report.md) before accepting.
