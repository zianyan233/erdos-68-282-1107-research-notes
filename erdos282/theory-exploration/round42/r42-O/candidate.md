SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R42-O | Forcing excess even for sparse, very widely separated pairs

Combine [R41](../../round41/r41-O/report.md) with [R28](../../round28/r28-O/report.md). Consider any long climb of net gain G on the original fresh suffix, total excess $E=\sum(\Delta a-3)_+$, and primes dividing every reduced denominator in that segment. Take $m=\lfloor(\log G)^\rho\rfloor$ with $0<\rho<1/2$. For any two persistent primes $p,s>m$ with $ps\le G^{1-\epsilon}$ seek
$$ E\gg_{\rho,\epsilon} m G/(ps), $$
which gains a growing factor over periodically repeated pair barriers alone. No assumption that p and s are comparable. The [local trigger](phases.py) passed 24,480 landing tests.

Take levels X that are 0 modulo 3 with $p\mid X-j,\ s\mid X-k$ for $1\le j,k\le m-3$ and $j,k$ respectively 1,2 modulo 3. These levels cannot end in m equal rises by 1 or 3: the 1-run hits both, a 3-run with landing $X+r$ must avoid $r=0$ by coprimality and then hits one of them. There are $\gg m^2$ disjoint such CRT classes modulo $3ps$. On **each** class, try to reprove the R28 non-excess exception bound $o(G/(ps))$. The R27–28 sieve counts levels in progressions as well as intervals: omit 3,p,s from the sieving primes, every remaining offset cuts the same residue count by CRT, and choose the sieve cutoff relative to $G/(3ps)$, still a positive power of G. Check uniformity of all input constants and the precise distinction between discarded near-excess levels and sign-test failures. Sum classes before bounding the $O(m(1+E))$ near-excess levels globally. If necessary specialize to J=3 and prove a weaker elementary exponent using last-descent or positive switch weights.

Extension: for persistent primes in $(m,G^{1/5}]$ combine all events by a second moment of the union using CRT on up to four primes. With $W=\sum 1/p$, $V=\sum_{p<s}1/(ps)$, expect $1+E\gg G m V/(1+mW)^2$ (check shared-vertex terms). Can this be charged while the primes are still present, independently of later payments? Avoid attributing a cap on E to arbitrary surviving trajectories.
