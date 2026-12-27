SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R67-X | Charge a fixed two-return pair to the earlier denominator

[R66](../../round66/r66-X/report.md) rules out treating free common returns as an obstruction by themselves. Work instead at the **actual** state $A/B$ immediately before the final two roots $x=Dku<y=Dkv$, $(u,v)=1$. Assume the primes in D are inert and divide both final roots once. In particular this applies to the R63 primes whose only returns occur at these two positions. Then
$$ B=D^2 u^2 v^2\,k^2/(k^2,u^2+v^2),\qquad (Duv)^2\mid B . $$
Thus each of u and v must already occur in the square part of the prefix denominator budget $\mathrm{lcm}(q,n_1^2,\ldots,n_j^2)$. In particular the factors in v are **not** freely selectable in CRT. Explore recording how this debit is shared over disjoint pairs or longer terminal blocks; test that the same budget is not spent twice. For a continuation preceded by a fixed intermediate term with root z, study how much of u and v can be supplied solely by z.
