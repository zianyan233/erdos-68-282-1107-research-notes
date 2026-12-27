SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R108-X | Rejected exact divisor transfer

Aim: an infinite rational orbit, not an optimization of a terminal cutoff. This transfer was not successful. For odd t take a factorization $t^2+2=ab$ with $0<a<b$. Put
$$s=(b-a)/2,\quad d=t+(a+b)/2,\quad h=td+1,\quad q=Lh,\quad n=Ld.$$
The exact identity is
$$\frac{t^2+1}{q^2}-\frac1{n^2}=\frac{s^2+1}{(qd)^2}.$$
An infinite chain with $(n-1)^2(t^2+1)<q^2$ at every step and initial root at least five would be a counterexample, since the residual is positive and maintains the same form. For the next step n is determined by the ordinary greedy rule and necessarily $L=q-nt=\gcd(q,n)$. This gives a direct test of whether the arithmetic rule can continue, not just whether the actual greedy orbit continues.

In verify.py, odd t below 1000, odd $1\le a<(t-1)/2$, $s>t$, $1\le L\le4a+4$ give 190118 usable first transfers. Only 325 admit a second transfer, with 324 returning to the initial auxiliary t and one below it. No growing-pattern candidate emerged. This does not rule out other seeds or the actual greedy trajectories. The test uses exact integers and rational identities. Reproduce with python3 -B verify.py.
