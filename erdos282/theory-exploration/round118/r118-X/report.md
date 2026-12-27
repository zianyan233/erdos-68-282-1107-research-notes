SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R118-X | Integer divisibility-orbit attempt

An attempted infinite counterexample used
\[
 v_{j+2}=(v_j+1)v_{j+1}-1,\qquad v_0,v_1\ge 2
\]
with positive integer data. These roots have log ratio tending to \(\phi=(1+\sqrt5)/2\): their logs satisfy the Fibonacci recurrence with bounded nonnegative errors, so subtracting \(\phi\) times the previous log gives a bounded sequence. Thus the infinite sum on any sufficiently late tail is strictly ordinary greedy. The four-step return \(v_j\mid v_{j+4}\) for \(j\ge1\) follows from the residues \(0,-1,-2,-1,0\) modulo \(v_j\). This meets the necessary size of the denominator of the prefix; just using the LCM growth does not exclude it.

However the sum cannot be rational, at any height. Suppose its denominator were q. Put
\[
 (p,x,y,z,w,u)=(v_{i-5},\ldots,v_i),\qquad M=xyzw.
\]
Then \(C=M^2\sum_{j\ge i}v_j^{-2}\) has denominator dividing \(q v_0^2\). Since \(v_{i+1}\asymp w u,\ u=(z+1)w-1\), we have
\[
 C=(M/u)^2+O((xy/w)^2),\quad
 M/u=xy-\frac{x}{x+1}+O(1/w)
\]
using \(z+1=(x+1)y\). Consequently
\[
 C=(xy-1)^2+2y-2p-2+\frac{2(p+1)}{x+1}
     +O(1/x^2+xy/w).
\]
Here \(y+1=(p+1)x\), and the error is \(o(p/x)\) by the log ratios, whereas \(p/x\to0\). This is strictly above an integer by a quantity tending to zero, impossible. The test checks the modular return and the exact scaled partial tail before passing to the limit.

This rules out only this exact construction, not the existence of another rational infinite orbit.

