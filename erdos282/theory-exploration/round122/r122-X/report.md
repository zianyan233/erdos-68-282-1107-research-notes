SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R122-X | Why an exact two-root polynomial reset was not iterated

A high-slack cancellation test for the original cells produced the following identity. Write \(s=3/2,\ X=t^2,\ t\) an odd positive multiple of 3. For sufficiently large t the first two actual roots from
\[
 R=\frac1{s^2 X(X-5/3)}
\]
are \(n=s(X-1/3)\) and \(m=st(X-11/9)\), both integers. Indeed the first unsquared gap tends to \(s/2<1\), and the next is positive and tends to zero by the exact identity
\[
 (R-n^{-2}-m^{-2})^{-1}
 =\left(\frac{81}{32}\right)^2 X(X-5/3)(X-1/3)^2(X-11/9)^2.
\]
For example the second gap is \(O(t^{-1})\), from a remaining value of order \(t^{-12}\) and \(m\asymp t^3\). The state does not return to the same form by a cubic polynomial substitution. In fact the substitution T would have its roots among \(0,\pm\sqrt{1/3},\pm\sqrt{11/9}\), each simple, and both simple roots of the displayed right side must lie over \(T^2=5/3\). The right side is even, so either \(T(-t)^2=T(t)^2\) or \(T(-t)^2+T(t)^2=5/3\) identically; the latter is impossible, and cubic degree forces oddness. Thus up to a scalar \(T=t(t^2-a)\), with a one of \(1/3,11/9\) and b the other. Comparing the next coefficient in \(X(X-a)^2-\mathrm{const}=(X-5/3)(X-b)^2\) requires \(a=b+5/6\), false.

The ordinary third root also interrupts the direct polynomial mechanism. The polynomial part of the reciprocal root is
\[
 Q=(1296X^3-3096X^2+1758X-115)/512 .
\]
It is nonintegral at odd t and the remaining term tends to zero, so on each fixed residue class it must be shifted upwards by \(\delta\) with \(512\delta\) odd. Then the leading coefficient squared for the fourth root would be \((81/32)^3/(2\delta)\), impossible for a rational polynomial by its odd 2-order. This does not rule out a different choice of orbit or continuation. The finite checks cover only the exact identity, cell conditions and congruence, not the infinite problem.

