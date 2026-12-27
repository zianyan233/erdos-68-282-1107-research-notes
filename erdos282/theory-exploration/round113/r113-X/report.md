SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R113-X | Discarding a Pythagorean reset

Attempted actual infinite orbit with all residuals squares. At a root n set \(H=R^{-1/2}=n(x^2-1)/(x^2+1)\) with rational \(x=r/s>1\) reduced. A reset using consecutive parameters \(x,x'\) would take an integer \(t>1\), \(x'=(xt-1)/|t-x|\), and \(n=c(t^2-1)\) for fixed positive rational c. This uses complementary factors \(t\pm1\) to try to create the next primitive triangle. Exact subtraction would require
\[
 H'=n(x^2-1)/(2x),\qquad (t')^2=(t^2+1)(x^2+1)/(2x)-2t+1 .
\]

These requirements and ordinary greedy cells cannot hold forever. Indeed \(0<n-H=2n/(x^2+1)<1\) implies \(x\gg t\), so \(x'\gg t'\gg t\sqrt x\), whence \(|t-x|\ll\sqrt{x}\), \(x\sim t,\ t'\asymp t^{3/2}\). The same bound at the next step gives \(x'/t'=1+O(t^{-3/4})\), hence \((t-x)^2=2x+O(t^{1/4})\).

Integrality of \(t'\) gives \(rs\mid t^2+1\), so \(s\ll\sqrt t\). With \(d=st-r\), the integer \((d^2+s^2)/r\) equals \(2s+O(t^{-1/4})\), hence is eventually \(2s\). Since \((d,s)=1\), this forces \(s=1\). Thus x and its successor are eventually integers, \(d^2=2x-1\), and \(d\mid xt-1\), so \(d\mid4(x^2-1)\), whence \(d\mid3\), impossible.

This restriction was only a construction device. Arbitrary rational remainders do not supply these parameters.

