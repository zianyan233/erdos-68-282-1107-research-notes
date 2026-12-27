SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R47-O trial | One very small persistent band against one large one

Use the oriented demands of [R46](../../round46/r46-O/report.md) with primes
p in [X,2X], s in [Y,2Y], X at most Y. Target on net climbs with a and k persistent primes in the respective bands: at least a constant times $\alpha\sigma^2 ak$ charged levels in every width $\sigma XY$ window, where $\alpha=\min(1,k\log Y/Y)$ and $\alpha,\sigma\ge(\log Y)^{-1/100}$. Do not assume p persists to pY merely from first-power presence. A single p is of interest.

First attempt: inverse rotations, upper sieve excluding p for repeated full periods, sign sieve on the p progression. The main risk is charging O(log Y / log X) small primes at one endpoint y, which may be arbitrarily expensive. [Experiment](unbalanced.py) uses very high translated windows, measuring total incidence of multiply labelled small endpoints against an ordered-pair count. If a/X is small compared to k/Y and X small, discard these labels; otherwise apply the two-small-prime argument of R42 on this very window and compare the costs. Validate the changes to the interval endpoints in both arguments.
