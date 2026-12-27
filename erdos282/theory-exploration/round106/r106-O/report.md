SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R106-O | Stopped parity determinant argument

For the original iteration **without reducing**, write $A_i,B_i$ for numerator and denominator, $n_i$ for the odd choice; $A_{i+1}=A_i n_i-B_i,\ B_{i+1}=B_i n_i$. The attempted contradiction was to force $A_i=0$ by comparing a vanishing determinant involving products of the even shifts $n_j-1,n_j+1$ against their powers of two. This approach in its natural form is circular. In three consecutive rows, divide each product column by its first entry and put $m=n_i,\ n=n_{i+1}$. The determinant
$$
\det\begin{pmatrix}
 1 & 1 & A_i\\
 m-1 & m+1 & A_{i+1}\\
 (m-1)(n-1)&(m+1)(n+1)&A_{i+2}
\end{pmatrix}=-2A_i
$$
follows identically from $A_{i+2}=(n+m)A_{i+1}-m^2 A_i$. The factor of two is already exact. More generally consecutive product rows at distinct odd shifts give precisely a signed Vandermonde once the initial entries are removed: the polynomial in the shift in row j has degree j with leading coefficient $(-1)^j$. There is no additional divisibility here from an ordinary infinite integer start. No claim about termination follows.
