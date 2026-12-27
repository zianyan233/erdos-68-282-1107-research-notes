SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R39-O | A budget for close primes at one height

After [R38](../../round38/r38-O/report.md), remove the limsup cancellation bound. Retain unboundedness and the eventual rise cap three, starting within that suffix. Suppose k distinct primes in $[X,2X]$ divide the denominator at height Y. For k at least two and X large, test
$$ Y\ \ge\ (X-O(1))(X^2/2)^{k-2}. $$
By [(G8)](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/R2_GROWTH.md) two such primes cannot survive when the height is below X. Track full erasures. Until a payment on p, its closest surviving partner s bounds the input by the previous height plus $3ps$. If r primes are erased together the output is below $2(Y+12X^2)/X^{2r}$. For a final simultaneous jump past two remaining primes use $g<a$ on its input instead. [Numerical stress test](bands.py) only tests idealized recurrences.

Stronger direction: track all prime powers across bands together. At exponent h on p put an edge to every larger tracked q at most $2p^h$. Then $3pq/g\le6$ even at a partial payment on p; ignore payments on isolated vertices. At the last event breaking all remaining edges keep one exceptional vertex to pay for the additive input allowance. Seek a single product budget for deleting powers to make the remaining vertices pairwise separated, rather than a distinct budget for each prime band.
