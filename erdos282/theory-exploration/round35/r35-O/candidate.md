SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R35-O | Last prime before a first loss, instead of the first composite

Return to the high branch. Read the [first-loss induction](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/R2_GROWTH.md) §1. Its bottleneck is the exceptional cofactor 3 after a prime choice. Try the **last prime choice** k before the first loss t, so every later choice through t must be composite. Test one more step of the mass argument. For $H=P^3$ and a segment with heights in $(\eta H,cH)$, assume no new pair improves c to $\rho c$. Then $d_k=p,\ d_{k+1}=u_1 r$ force $a_{k+1}<H/(\rho u_1)$, with $u_1=3$ if $5\eta\rho>1$. If the denominator retains 3 there, the cancellation is 3 since 9 would overshoot the floor. Then $d_{k+2}=u_2 s$ ought to require
$$
 u_2 < 1/(\rho^2 c\eta).
$$
The option $3\mid u_2$ consumes another drop (unless k+2=t, which has the large P cofactor). Determine whether the only remaining ratios form a proper subinterval and whether longer suffixes exclude it. The [initial relaxation](suffix.py) is conditional, not yet a proof. Check that the second prime exists outside the cofactor, and compare neighbouring large primes at a common horizon, not only the size of the choices.

Critical caveat: for $\eta<2/9$ the upstream persistence of 3 cannot simply be assumed at $c=1$. Treat the **first** erasure of 3 separately, e.g. restrict to a subsegment where 3 is present or show the step with cancellation 9 forces its own smaller ratio. Do not assert an improved cancellation exponent without closing the middle range as well.
