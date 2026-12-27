SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R111-X | Why the scaled offset counterexample fails

The target remains the original universal termination question. A hoped-for exact infinite rational orbit fails an all-height integrality test. **Not a resolution**: the normalized offsets need not be stationary for a general rational orbit.

Write the remainder as \(A_i/P_i^2\), with integer transfer \(A'=A n^2-P^2,\ P'=Pn\). Try
\[
 A_i=d_{i-1}^2(U_i^2+C),\quad P_i=d_i(U_i N_i+1),\quad
 n_i=N_i d_i/d_{i-1},\quad d_{i+1}d_{i-1}=L d_i^2
\]
with fixed positive integers \(C,L\) and positive integral registers. This gives
\[
 V^2=C n^2-2Un-1-C,\qquad L(Vm+1)=(Un+1)n
\]
where \(U=U_i,n=N_i,V=U_{i+1},m=N_{i+1}\). A genuine infinite greedy trajectory would have \(m/n\to\infty\), since \(n_{i+1}/n_i=Lm/n\). Conversely, any infinite register trajectory with this growth would yield an infinite greedy tail: choose \(d_{-1}=d_0=1\); the growth below gives \(L^i N_i/U_i^2\to0\), so \(n_i-1<P_i/\sqrt{A_i}<n_i\) eventually.

Put \(s=\sqrt C\). Necessarily \(U\to\infty\) (a bounded subsequence would have \(V\sim sn\), bounded \(m/n\)). Also \(m/V\to\infty\) since \(V^2\le C n^2\), hence \(n/U\to\infty\) and \(V\sim sn,\ m\sim Un/(Ls)\). Thus \(U_{i+1}\sim U_{i-1}U_i/(Ls)\), and \(\log U_{i+1}/\log U_i\to\phi=(1+\sqrt5)/2\) by the logarithmic recurrence (subtract \(\phi\log U_i\); successive errors contract by \(1/\phi\) up to a bounded term).

Modulo \(V\) the transfer implies \(g n+H=H n+2LU+C+1=0\) for \(g=2U^2+C,H=(C+1)U-CL\). From \(D=(C+1)^2g-2((C+1)U+CL)H=C((C+1)^2+2CL^2)\) we have the integer register
\[
 k_i=(pU^2+qU+r-Dn)/V,\qquad
 p=4L(C+1),\ q=4CL^2-(C-1)(C+1)^2,\ r=CL(C+1)(C+3).
\]

For the expansions now write \((U_i,N_i)=(v,n),(U_{i-1},N_{i-1})=(u,m),(U_{i-2},N_{i-2})=(w,l)\) and \(t=w/l=w^{1-\phi+o(1)}\). Then
\[
 k_i=pv^2/(sn)-D/s+O(v^3/n^2+v/n),\quad
 v^2/n=LCv/u-2Ls+O(u/m+1/u),\quad
 v/u=sm/u-1/s+O(u/m).
\]
Here the middle formula uses \(n=(um^2+m-L)/(Lv)\). Combining with \(m/u=w/(L(C-2t))+O(1/l)\) gives
\[
 k_i=pCw/(C-2t)-3pL-D/s+O(w^{1-\phi+o(1)}),
 \qquad k_{i-2}=(pwt-D)/\sqrt{C-2t}+O(t).
\]
Set \(A=k_i-pw-2D/C+3pL,\ B=2k_{i-2}-D\), both integers. Taylor expansion yields
\[
 A-B/s=(2p/C^2)wt^2+O(wt^3+w^{1-\phi+o(1)}),\qquad
 A+B/s=(4p/C)wt+O(1).
\]
The first line tends to zero but is eventually positive, impossible for square \(C\). For nonsquare \(C\) multiply:
\[
 J_i=C A^2-B^2=(8p^2/C^2)w^5/l^3+o(1).
\]
To remove this last growing term, let \(b=U_{i-3},a=U_{i-4},f=U_{i-5}\). We have \(l=bw/(LC)(1+O(b/w))\), \(w=ab/(Ls)(1+O(a/b))\). Both relative errors save more than the growth exponent \(5-3\phi\) in \(w\). Thus
\[
 w^5/l^3=(LC)^3 w^2/b^3+o(1)=LC^2 a^2/b+o(1).
\]
Reusing the expansion for \(v/u\) and \(m/u\) gives \(b/a=f/(Ls)+2f^2/(LCa)-1/s+o(1)\), so \(a^2/b=Ls\,a/f-2L+o(1)\). Also \(k_{i-4}=pLs\,a/f-2pL-D/s+o(1)\). Hence the integer \(J_i-8pL k_{i-4}\) converges to the irrational \(8pLD/s\), impossible.

Checks: python3 -B verify.py checks the exact congruence on 453 integral transfers and the two asymptotic constants on seven high-precision real trajectories. The real trajectories are not integer examples. The preliminary explore.cpp tried variable bounded offsets with a nonexhaustive nearest-register rule (150 12 8); it found three short samples, none constituting an infinite construction. The obstruction above is independent of enumeration.

