SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R115-O | Failed ordinary construction by a rising polynomial

Try to prescribe the exact heads (no cancellation)
$$
 x_j=4k j^2+j-k
$$
for some fixed positive k, seeking **one** positive denominator b whose true rows have these heads forever from a sufficiently large index. The motive is to replace the arithmetic climb, which must hit every old prime outside the step size, by one avoiding many primes while satisfying the square tests identically. A finite realization would not count.

Consecutive values obey
$$
 x_{j-1} x_{j+1}=x_j^2-8k x_j-1.
$$
They are coprime, alternate parity, eventually satisfy the growth bound, and have the required negative neighbor product a square modulo every odd head, also modulo eight for a head divisible by four and modulo four for all even heads.

**Rejected design.** At a prime $p\mid x_j$ not dividing $x_{j-2}$, the denominator equations at $j-1$ force $B_{j-1}^2=1\pmod p$ (use $B_j=-x_{j+1}$). But at the preceding row $B_{j-2}(B_{j-2}+x_{j-1})=B_{j-1}x_{j-2}$. Thus at least one of
$$
 x_{j-1}^2\pm4 x_{j-2}
$$
must be square modulo p. For $k=1,j=2\bmod17$, the three preceding and current heads modulo 17 are $16,4,0$ in chronological order, with next head 4. The two discriminants are 12 and 3, both nonsquares. No initial cutoff helps since the same obstruction recurs. [check.py](check.py) finds such an obstruction for each $1\le k\le20$ by direct row enumeration. This kills the proposed examples, not every polynomial or a general infinite run. No further parameter sweep is intended.
