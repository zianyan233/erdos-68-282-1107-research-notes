SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R27-O | Growing terminal length, without huge Chebotarev constants

[R26](../../round26/r26-O/report.md) is for fixed terminal length and uses Chebotarev for the exit filter. [First calculation](rational.py) finds a much smaller obstruction. Start with the target $-(c/a)^2$, take inverse steps only at rational square discriminants, and place all rejected discriminants in one list. For each of the 296 possible nonconstant ratios the tree has died by depth five. Each list contains at most five nonsquares and **no odd subset** with product a square. Hence there should be a single arithmetic progression type simultaneously excluding all branches, with density at least $1/32$ for the union of eligible classes. Check denominators and repeated roots, then independently verify the character ranks.

Take $W$ levels and let $m$ grow as a power of $\log W$. Only the negative-turn tests have growing modulus, since the positive jumps are bounded. For a nonsquare negative $-uv$ with $u\le J(m+150)$ and $v\le J$, seek a uniform lower bound for the reciprocal sum of inert primes up to the sieve threshold. The upper bound for the signed sum, not a lower bound, is needed; try the Euler product slightly to the right of one, estimating the character series by the harmonic sum up to the modulus and a bounded tail. Avoid silently substituting a growing length into R26. Seek quantitative consequences for high climbs with excess, not just longer finite scans.
