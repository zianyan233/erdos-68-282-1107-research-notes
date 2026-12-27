SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R71-O | Multiplicative averaging of actual loss heights

Under [R70](../../round70/r70-O/report.md), write $r_k=P_{k+1}/P_k^2$. Exact recursion gives
$$
 r_k=\frac{u_k^2 a_k}{u_{k+1}g_k a_{k+1}}(1+\epsilon_k),
 \qquad \sum|\epsilon_k|<\infty .
$$
Thus products on arbitrary intervals through a record H are between reciprocal polynomial powers of H. For each k, look ahead to the first loss of $P_k$ or $P_{k+1}$. Its input is at most the short crossing bound $h(P_k,P_{k+1})$. Track what the product constraint says about the actual cancellation and the normalized short barrier, not just $r_k$. Check whether one gets a positive density of isolated descents with controlled landing.
