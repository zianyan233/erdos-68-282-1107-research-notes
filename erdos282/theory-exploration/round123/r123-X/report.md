SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R123-X | Attempt to use a rational telescope whose gaps are squares

The proposed exact counterexample used positive rational seeds
\[
 v_{j+1}=v_j Q_{j-1},\qquad Q_j=1+v_j.
\]
Then \(c/v_{i+1}-c/v_{i+2}=c/(Q_{i-1}Q_i)\) for a fixed positive rational c. If these gaps were reciprocal integer squares indefinitely, the tail would be an actual counterexample, not just a long prefix. Indeed on the growing positive branch the log ratios for v and the implied roots approach \(\phi=(1+\sqrt5)/2>3/2\), by the Fibonacci recurrence on the logs with bounded errors. The terms would be strictly greedy on a late enough tail and would sum to a rational. No terminal-height restriction is made.

**Why this fails even with rational c and rational seeds.** Assume \(n_i^2=Q_{i-1}Q_i/c\) is an integer square on an infinite tail. Then
\[
 Q_{i+1}=1+c n_i^2-Q_{i-1}.
\]
In particular the denominators of all Q are bounded. For each prime p, the parities of the p-orders of Q have period dividing two. If all late Q are p-integral, neither parity class can have all members divisible by p: use \(Q_{i+1}=1+(Q_i-1)Q_{i-1}\). Thus the p-order of c is even. Otherwise write \(s_j=\operatorname{ord}_p Q_j\). Consecutive negative orders are impossible: the recurrence would then keep adding negative orders in violation of bounded denominators. If \(s_j<0\) for arbitrarily large j, then \(s_{j-1},s_{j+1}\ge0\), and \(s_{j-1}\ge-s_j\) by applying the recurrence at j. Moreover \(s_{j-1}>0\) implies \(s_j=s_{j-2}\). Repeating backwards shows that on one parity class all sufficiently late orders are the same negative number \(-d\), and on the other they are at least d. The latter must equal d, since a value larger than d would force the next one of the same parity to be zero. Thus again the p-order of c is even. This proves \(c=h^2\) for a positive rational h.

Write \(L_i=h n_i\), so \(L_i^2=Q_i Q_{i-1}\). Then
\[
 Q_{i+2}=1+(Q_i-1)L_i^2,\qquad
 Q_i Q_{i+2}=
 [L_i(Q_i-1/2)]^2+Q_i-L_i^2/4.
\]
Both the bracket and the positive square root of the left side are rationals of bounded denominator: the latter is \(Q_i n_{i+2}/n_{i+1}\), and its square has bounded denominator. But the square root is strictly smaller than the bracket on a late tail, by \(O(L_i/Q_i)=o(1)\), since \(Q_{i-1}\to\infty\) and \(Q_i/Q_{i-1}\to\infty\). This is impossible on a fixed grid.

The issue for the original problem is not the number of steps. For an arbitrary positive rational trajectory one can put \(v_i=1/R_i,\ Q_i=v_{i+2}/v_{i+1},\ c_i=(Q_i-1)/v_i\), where \(R_i\) is the remainder before root i. Then \(n_{i+1}^2=Q_{i-1}Q_i/c_i\), and
\[
 Q_{i+1}=1+c_{i+1} n_{i+1}^2-(c_{i+1}/c_i)Q_{i-1}.
\]
The bounded grid in the argument above does not follow for this moving coefficient. In particular the rejection does not prove universal termination.

Run python3 -B verify.py for exact checks of the identities, including their indexing on a true rational orbit. The exclusion itself is the paper argument above.

