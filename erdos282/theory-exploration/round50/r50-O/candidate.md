SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R50-O | Switching lanes in the high-payment alternative

R49 uses absence of 3. When 3 persists and rises are capped at 3, positive motion is mainly along +3. One persistent p forces repeated changes of residue lane, not just an occasional bad final jump. At a single switch v between long +3 runs, study every auxiliary prime l crossed on both runs, even if l divides neither change center. The exact uncancelled rule is $a d=b+a'$ and $b'=b d$. On a unit input height this is a quadratic map of b; at a height divisible by l it requires $b=-a'$ and allows the next b to be any unit. Restrict to primes smaller than the lengths of both runs so consecutive multiples cannot be avoided and b must be a unit before any later divisible height. A final divisible height needs a unit input regardless of how the word continues.

[Finite transfer](bridge.py) tests p regular steps on both sides of a switch. Audit the endpoint: the last steps after the final divisible height may not need to preserve units if the prime enters then, so either stop at the last divisible height or assume longer runs and check again. Find a uniform proof of how many offsets can survive and how it changes the cost of crossing a long p-obstruction. Do not deduce a deterministic density by multiplying marginal tests over primes without carrying the periods.
