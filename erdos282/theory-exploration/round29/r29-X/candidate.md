SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R29-X | Return after one intervening class

[R28](../../round28/r28-X/report.md) addresses adjacent class matches. Instead suppose $[R_i]=[R_{i+2}]$ and put $D=hH=nm\sqrt{R_{i+2}/R_i}\in\mathbb Q$. There is **no** need for $h$ rational. Then
$$ h^2(m^2+n^2)=D^2+n^4,\qquad
 U+iV=(D+i n^2)/(m+i n),\quad U^2+V^2=h^2. $$
In particular no prime $3\bmod 4$ has odd valuation in the intervening class ratio. More importantly
$$ U=(mD+n^3)/(m^2+n^2)>0,\qquad U\ll(h^{3/2}+h^2)/n $$
from $H<\sqrt{2m}$, $m\asymp n^2/h$. Under subpower numerators $D$ has small denominator since $D^2$ does. Thus the joint denominator must grow when $h$ is below the square-root scale. Its primitive part comes from split primes dividing the reduced two-root norm. Bound the shared part with $(n,m)$ as well; seek a lower bound on actual new factors with conflicting signs across repeated returns. Avoid assuming all shared factors have one Gaussian orientation. [First test](skip.py) constructs strict local rows by choosing $n,m,D$; these are not evidence of infinite recurrence.
