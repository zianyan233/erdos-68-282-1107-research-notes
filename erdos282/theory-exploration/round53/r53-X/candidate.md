SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R53-X | Test sums rather than products

Keep the [R52 coordinates](../../round52/r52-X/report.md) with positive raw P through index k+1. Try all
$$T(X)=\sum_{i=0}^k w_i C_iP_i/F_i(X)+b C_{k+1}P_{k+1}/Y_{k+1}(X),\qquad w_0=1.$$
At the actual integer point this is an arbitrary selected sum of reciprocal squares (integer weights), optionally retaining the true remainder. Put $D=Y_{k+1}$ and $f=D^2 T$. This even polynomial is integral, leading coefficient $a^2$, degree $2d=2\deg D-2$. The rescaling $a^{2d-2}f(X/a)$ is monic integral by evenness. For $b\ne0$ the simple roots of $Y_0$ have odd order in f. Otherwise any selected noninitial $F_i$ which is not a square polynomial has a root giving odd order, unless there is unexpected cancellation. Check also the exceptional exact-halving case, including non-unit weights. Need a root bound uniform in k. Do not infer the sum over a finite segment is nonsquare merely from multiplicative independence of states.
