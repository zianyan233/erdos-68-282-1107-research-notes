SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R74-X | Counting possible choices without small future lifts

At a node started with entry scale q, history $qW$, remainder $R_*/q^2$, the next root is $n_q=\lceil q/\sqrt{R_*}\rceil$. Distinct directions have nonzero $q'n_q-q n_{q'}$ of magnitude below $\max(q,q')$, divisible by $\gcd(g_q,g_{q'})$ where $g_q=\gcd(qW,n_q)$. Thus large gcd's use nearly disjoint portions of W, **independent of both lifts**. Test an arity bound in terms of $\log g/\log n$ only using the universal $\log M\le(2+o(1))\log n$ after a sufficiently long ordinary prefix. Quantify branching even when the lower bound on reuse varies with time. Connect to actual terminal root counts and handle candidates with very little overlap separately.
