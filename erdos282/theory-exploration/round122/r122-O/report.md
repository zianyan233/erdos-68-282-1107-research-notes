SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R122-O | The exact first obstruction to the prefix proof of R113

Try to prove the [R113](../../round113/r113-O/report.md) criterion at $h=2/63$ by stripping ordinary greedy prefixes on both sides of $v\mapsto v+h$ until their tails agree. A single such proof on the whole required interval would solve the original problem. The first obstruction to this approach is explicit. **It is irrational**, so this does not refute the criterion on its actual domain. Rather, the missing argument must use the rational hypothesis.

For this calculation only, compare orbits of arbitrary reals below $1/3$. Say they merge if after possibly different finite numbers of greedy steps the residuals are equal. Include zero. Put $L_m=2/[m(m-2)]$. For any odd multiple $m\ge9$ of three define
$$
 Q=m(m-2),\quad j=(Q+3)/2,\quad M=Qj/3,\qquad
 L_m=1/j+1/M.
$$
Here j is the first greedy choice; M is again an odd multiple of three. Starting at $m_0=m$ set $m_{i+1}=M_i$ with these formulas at each index. Put
$$
 S_m=\sum_{i\ge0}L_{m_i}.
$$
Then $Q_{i+1}>Q_i^3$ (use $Q_i\ge63$), so $S_m<3/Q_0$. It is irrational: the prefix denominator through index $i-1$ is at most $\prod_{k<i}Q_k<Q_i^{1/2}$, but the remaining positive tail is below $3/Q_i$.

**The pair $v,v+1/m$ merges for every $0\le v<S_m$ and fails to merge at $S_m$.** Up to $L_m$ the single unit is automatic. For $v=L_m+w$, $0\le w\le S_M$, the two sides peel as
$$
 L_m+w\longmapsto 1/M+w,\qquad
 1/(m-2)+w\longmapsto w.
$$
Indeed $S_M<3/[M(M-2)]<1/[Q(j-2)]=L_j-1/M$, also less than $L_{m-2}$. The comparison therefore repeats in reverse order at M. Below the sum the process eventually lands inside an automatic interval. At the sum, the two actual infinite digit strings are
$$
 j_0,m_1-2,j_2,m_3-2,\ldots;\qquad m_0-2,j_1,m_2-2,j_3,\ldots
$$
and have no common label, since $m_i-2<j_i<m_{i+1}-2$. So their tails cannot agree.

Now $h=1/33+1/693$, and $S_{693}<L_{33}-1/693$. Thus the exact first nonmerger for h is $S_{693}$, far inside the needed interval $[0,L_{33})$. A finite strip-and-match cover on half-open prefix intervals cannot prove the rational claim either: its complement at this interior point would contain a rational, since all its interval endpoints are rational. No conclusion here rules out an argument distinguishing rational inputs or using infinitely many adaptive cases.

[check.py](check.py) verifies exact finite frontier prefixes and their merged tails at the boundary sums below the limit. The nonmerger and irrationality are proved above, not inferred by extrapolation.
