SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R62-X | Can roots share only with their neighbors?

For a terminating word at a cut i let
$$ L_i=\operatorname{lcm}(q,n_j^2:j<i),\quad
 R_i=\operatorname{lcm}(n_j^2:j\ge i),\qquad
 w_i\mid \frac{(L_i,R_i)}{(L_i,R_i,n_i n_{i+1})}. $$
Here q is the original reduced denominator, and w uses the true state at the cut. Make [R61](../../round61/r61-X/report.md) discriminate distant transfers rather than simply binding all of $L_i$. In particular a prime shared only between the previous root and $n_i$ contributes to the bound at i but cannot do so at $i+1$. Test whether a sequence with no distant sharing can satisfy the actual growth inequalities. Retain prime powers, ties and the original denominator as a separate vertex.
