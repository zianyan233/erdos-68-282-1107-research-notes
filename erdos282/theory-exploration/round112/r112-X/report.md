SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R112-X | Trying to close an infinite trace construction by regrouping

No solution. The point was to permit nonperiodic mixing of hidden telescopes, not to count finite trajectories. This attempt can be rejected without a height limit.

Fix integer \(T>2\); write \(T_m=\tau^m+\tau^{-m}\), \(\tau+\tau^{-1}=T,\ \tau>1\), \(C_m=1/(T_m-2)\), and \(D_m=1/(T_m+2)=C_m-4C_{2m}\). For a set S put
\[
 G_S(m)=\prod_{d\in S} B_d(T_m)^{-1},\qquad
 B_d(X)=\prod_{e\mid d}(T_e(X)-2)^{\mu(d/e)}
\]
where \(T_e(X)\) is the trace polynomial. Its weight is \(m\sum_{d\in S}\varphi(d)\). A term \(cG_S(m)\) with \(\log c=o(m)\) has implied root \(\tau^{\text{weight}/2+o(m)}\). The same applies to \(cC_m,cD_m\), both of weight m.

Try the following packets of terms; concatenate or interlace them, allowing an arbitrary positive common multiplier per packet with subexponential log-size. In each row the list on the left denotes terms \(cG_S(m)\) in the format c:S. The right gives the sum, as frequency j:coefficient of \(C_{jm}\).

* P: 4:{6}, 1:{1,6}. Frequencies 2:4, 3:9, 6:-36.
* Q: 4:{6}, 1:{2,3}, 16:{4,8}, 8:{1,2,3,4,6,8}. Frequencies 2:4, 3:9, 4:-8, 6:-40, 8:-24.
* R: 4:{6}, 1:{2,3}, 16:{3,4,6,12}, 8:{1,2,3,4,6,8,12}. Frequencies 2:4, 3:9, 4:-8, 6:-56, 8:8, 12:-8.

These identities follow by clearing \(T_{24}(X)-2\). Run python3 -B verify.py for exact polynomial verification and ordinary integer samples of all three. The exploratory packet.py and filter.py perform a nonexhaustive elimination of trace terms modulo the C frequencies, selecting positive sparse combinations before testing square classes. The rejection below uses only the listed packets.

The intended mechanism was pointwise cancellation of all sufficiently high C frequencies, leaving a finite rational sum. Allow also positive single C or D terms with the same scaling rule. No infinite ordinary greedy tail with parameters tending to infinity can work this way. Indeed, weights of consecutive late terms have ratio at least \(3/2-o(1)\). A packet of parameter m has positive frequency \(3m\), and a term of weight \(2m\). No negative occurrence of \(3m\) can coexist with that term at large m. For a D atom the weight required is \(3m/2\). For another packet of parameter h supplying negative \(jh=3m\), its terms include one of weight \(ah\) with \(4j<9a,\ a<j\), by inspection. Its ratio to \(2m\) lies strictly between \(2/3\) and \(3/2\) in a fixed finite set. This is impossible in either order.

Thus only C and D atoms can remain. Each high positive frequency must match the preceding D atom at exactly half the index. Since the beginnings are finite and there is at most one atom at each sufficiently high index, an infinite path requires an infinite D chain with indices \(r2^i\) and coefficients \(4^i c\). But \(T_{2j}+2=T_j^2\), and iterated doubling \(T_j\mapsto T_j^2-2\) keeps 2-adic valuations eventually at zero or one. This precludes integral roots on that chain.

This does not show an arbitrary rational sum has a pointwise-canceling trace representation. The restriction is on our proposed construction only.

