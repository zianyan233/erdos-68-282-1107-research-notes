SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R28-X | Remove the incoming class constraint

Use [R27](../../round27/r27-X/report.md) but assume only $h$ rational, not $g$. For $D=a_{i+1}$ put $L=D H^2$, $A=\operatorname{den}(4Dc)$ and $B=AD(h^2-c^2)$. Direct subtraction gives
$$ L= Dm^2-b_{i+1},\quad a_{i+2}=L/(L,m^4),\quad
 4AL=4ADcm+B,\quad L\mid a_{i+2} B^4. $$
[First test](split.py) includes all three exceptional continuations. Under subpower numerators and $c>0$, if $h\ne c$ this forces $h\ge n^{2/9-o(1)}$. If $c=0$, R27 §2 gives $e_i\ge h/n^{o(1)}$ without needing $\alpha$ for that inequality. Thus near-total cancellation forces subpower $h$ on D and the next edge has rational gap $h/2$. DD is excluded by R24. It remains to close the small-gap case $h=c$.

Here $m=n^2/h$, $H=n$, next offset $j=2n_{i+2}-2m^2/n+n$. Exclude $j=0$ by the D cost since $H$ is large. Otherwise the next squared gap $K$ satisfies
$$ 4h^2 K=4jn^3+h^2(n-j)^2 . $$
Its numerator must divide $(n^2-j^2)^4$ up to subpower multipliers. Evaluate this cubic at $\pm j$. If $j\ne h$ both values are nonzero of small height. If $j=h$, strip $n+h$ and use $4hK=(n+h)(4n^2-3nh+h^2)$; the quadratic is coprime over the rationals to $n^2-h^2$. Check the exact denominator bookkeeping and push the consequence to consecutive rational gaps or to explicit power thresholds. No proof by finite data.
