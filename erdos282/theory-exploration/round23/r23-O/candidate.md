SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R23-O working candidate: lacunary bad-prime monopolies vs a prime-power lifting obstruction

Use the ordinary orbit, $D_n,U_n,S,E$ of [R22](../../round22/r22-O/report.md) at one fixed cut, and $d=2^l$. The recurrence gives $\log D_n=c d^n+O(1)$ with $c>0$ (prove by summing normalized bounded errors and starting sufficiently late). For fixed $p\in S$, R22 §2 gives
$$\min(v_p(D_n),v_p(D_{n+h}))\le h v_p(E)+v_p(D_h).$$
If $v_p(D_n)\log p\ge d^n/n$ this can recur only at a lag $n+h$ with $h\ge n-O(\log n)$. Thus outside $O_S(\log T)$ exceptional lags up to $T$, the stripped displacement still has log size $(c+o(1))d^n$. Lower the threshold to $d^{\theta n}$ for any fixed $0<\theta<1$ to get an exponential error.

The product at all exact prime-power periods $n$ then has nearly the entire log size: the earlier levels contributing to $U_n$ cost at most $\sum_{j\mid n,j<n}\log D_j\ll n d^{n/P^-(n)}$. For all sufficiently large prime lags outside the lacunary exceptions this whole remaining product is from primes of base period $n$ by excluding the finite period-one obstruction. For composite $n$ higher levels of primes of smaller base period can jump, e.g. $x\mapsto x(x+1)$ from 2 modulo 11 and 121 has periods 3 and 15. If a positive fraction of the log mass is not carried by primes of exact base period $n$, some old prime must have enormous exponent (compare against the sum over proper divisors); analyze first lifting vs subsequent tame levels. Do not infer a bound on maximum valuation from just the gcd with earlier displacements.

Next: test whether the giant first-lifting alternative is compatible with genuine return, multiple cuts, and numerator growth. The auxiliary example above tests only the logical implication, not an ordinary infinite trajectory.
