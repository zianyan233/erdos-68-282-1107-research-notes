SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R105-O | Attempt to construct a returning ordinary progression with erasures

The proposed certificate is the [R103-O](../../round103/r103-O/report.md) ball mechanism, now allowing denominator acquisition and erasure at odd head primes. For an input ball $a\bmod h$ ($h$ a p-power) not containing zero, the fee test is
$$
 \gcd(g,p^\infty)=\min\bigl(\gcd(r,p^\infty),\gcd(h,a)^2\bigr)
$$
where the formal gcd denotes the full p-part. The output ball is determined modulo $h\gcd(h,2a+r)/p^{v_p(xg)}$ if this exceeds one; the fixed digit and parity tests are required separately. A cycle in the resulting maps of balls would give an actual infinite collection of denominators. The finite search did not find one.

[nonunit.cpp](nonunit.cpp) tested prechosen supports; e.g. **200 200000 500 7 1 3 5 7 11** returned no cycle after 105,385 states. [anchor.py](anchor.py) instead branches on the active prime support as the head list grows, with erasures at 3 and 5. Searching from the minimum head 2 through 29 at ceiling 100 and length 64, with 20,000-node stops per anchor, also produced no certificate. The state compression, depth cutoffs, support assumptions and search budgets serve only construction. These failures do not exclude any individual ordinary start. Repeating the same scans at larger caps is not a path to the requested decision.
