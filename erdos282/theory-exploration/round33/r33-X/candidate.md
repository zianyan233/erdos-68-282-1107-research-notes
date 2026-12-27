SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R33-X | Power budgets rather than subpower caps

Retain the [R32 finite lookahead](../../round32/r32-X/report.md) with $a_i\le n_i^\eta$ for a small fixed positive exponent. Write $h=U/V$ and $n^2/h=W/T$ reduced. [First grid check](caps.py) confirms $a_0=V^2,\ a_1=T^2,\ T\mid U,\ \operatorname{den}(c)=VT/(T,2)$, so for fixed h the possible T cost a divisor factor, and fixed T allows $O(T)$ offsets, not $O(T^2)$. Negative offsets can occur on finite samples; retain them in regular inversion, and note $c=-h$ is impossible since $h_1^2$ would be negative.

For caps $a_0\le X^\alpha,a_1\le X^\beta,a_2\le X^\gamma$ the regular branch should cost $X^{1/2+\alpha+\beta/2+\gamma+o(1)}$. A D then regular branch needs the shifted numerator budget but h remains integral. The nontrivial issue is collision $h=c$: rederive the cubic/quintic contradiction with explicit coefficient bounds (prefer evaluation at the two linear roots to charging a generic resultant). Audit the additional cost when a collision is followed by DD, and use the local exit inequalities with the fixed positive exponent rather than invoking the old orbit-dependent conclusion. Aim at an actual saving for a uniform polynomial numerator cap and quantified lookahead.
