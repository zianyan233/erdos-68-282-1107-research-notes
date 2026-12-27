SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R79-X | Two-root inversion without a squarefree seed

For a two-term block with roots h,k and square-part roots t,b of the two state denominators at its ends, use $D=\operatorname{lcm}(t,b)$. With $h=g u,k=g v,(u,v)=1$ one has $uv\mid D$ and $g u v\mid D (u^2+v^2)$ by the exact denominator. Test removal of the squarefree assumption in [R78](../../round78/r78-X/report.md), keeping the cost at fixed t below linear in the original denominator cutoff even for t close to its maximum. Look for additional savings from the portion of t not present in b.
