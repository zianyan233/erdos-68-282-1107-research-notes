SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R124-X | Exact integer-power construction gate

To bypass the powers of 2 lost in trace halving, try \(x_i=q^{d^i}\) with q divisible by the required scale, and roots of the form \(c^{-i}u x_i^a P(x_i)\) with \(a\ge0\), \(P\mid x^L-1,\ d\mid L\). The hoped-for rational identity was \(F(x)-c^2 F(x^d)=\sum_j w_j/(x^{a_j}P_j(x))^2\), \(w_j>0\). If the roots were integers and the terms strictly in the true greedy cells, this would give an infinite rational orbit, provided F decays at infinity.

For synthesis we tried \(H(x)=(x^{L/d}-1)^2F(x)\) Laurent. Then the right side multiplied by \((x^L-1)^2\) must lie in the linear span of
\[
 x^i(1+x^{L/d}+\cdots+x^{(d-1)L/d})^2-c^2 x^{di}.
\]
For \(a_j\le 2L\), F decaying, one need only use \(-\lfloor4L/d\rfloor\le i<2L/d\), by comparing the lowest power when H has negative order. The scripts apply modular linear functionals zero on these columns, seeking pair/triple dependencies of the proposed right side terms. They are a construction filter, not a proof about all rational functions.

No candidate resulted. search.log was produced by python3 -B seek.py 3 36 1 3 2 1/2 1/3; triple.log by python3 -B triple.py 4 16 1 4 2 1/2. For validation python3 -B verify.py checks the column identities directly and recovers the known trace identity \(F=t^{2n}/(t^{2n}-1)^2,\ d=c=2,\ N=t^{-n}(t^{2n}+1)\). It needs negative a and therefore does not furnish integer roots by this proposed method. The next step is a different mechanism rather than larger cutoffs.

