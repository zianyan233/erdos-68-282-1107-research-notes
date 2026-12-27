SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

**Draft only; superseded by the report and red-team corrections.**

# Round 54 | Realizing the forced switch

The gap-five obstruction of [R53](../../round53/r53-O/report.md) requires not just 3 square at $A=T+2$ and $B=A+1$. Write the choice from $A-3$ as r and that from A as s. Then $((A-3)r-A)r=A s-B$, $s^2\equiv3\bmod B$, hence
$$ (4r^2-r)^2\equiv3\bmod B. $$
Immediately preceding the successful crossing of T, the input $A-3$ must have come from either $A-6$ or A: the only other candidates up to $A+1$ violate the rise cap, the lane or parity. Both transfers have cancellation one. If from $A-6$, writing z for that earlier denominator gives
$$3r^2\equiv1\bmod A,\quad z^2-3z-18r\equiv0\bmod A.$$
If from A the inverse quadratic loses its leading constraint, so do not impose this blindly. But in this case an *earlier* visit to A must be checked; the very first visit does have an incoming pair of rises by three. Can one force the extra quadratic for the last crossing, or otherwise obstruct returns by combining the first and last incoming choices? Try the simultaneous gap-eight test as well. Focus on the narrow zone $P\delta^2<4(P-1)Q$ with $P=\delta v+1-2e$ and Q prime, and determine whether the necessary conditions are really compatible.
