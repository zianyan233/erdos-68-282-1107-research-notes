SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R27-X | Near-total cancellations without any prescribed halving word

Write $a_i/b_i$ for the reduced remainder, $n_i$ the root, $d_i=(b_i,n_i^2)$, $k_i=\mathrm{lcm}(b_i,n_i^2)/b_{i+1}$ and $e_i=d_i/k_i$. Test the actual near-total branch $a_i,e_i=n_i^{o(1)}$. There is no assumed D pattern and no bounded class rank. Since $b_{i+1}=b_i(n_i/d_i)^2 e_i$, the squarefree kernel of $b_i$ is bounded by the first denominator times all earlier $e_j$, hence subpower by geometric log growth. Thus even moving square classes have subpower height. This is not bounded rank.

Set $d_i=c_i z_i^2$ with $c_i$ squarefree. At primes where $v_p(d_i)$ is odd the incoming denominator order is strictly below the root-square order and cancellation vanishes, so $c_i\mid e_i$. Write $n_i=c_i z_i t_i$. Set $b_i=D_i U_i^2$ with $D_i$ squarefree; check $z_i\mid U_i$. Then
$$
 a_i c_i^2 t_i^2-D_i(U_i/z_i)^2=a_{i+1} c_i^2 z_i^2/e_i.
$$
In particular the next square coordinate is determined up to small twists by $(U_i/z_i)t_i$. Use the shared factors across two or more such equations, not just single approximate Pell bounds. Can one prove a power loss or force rapid class changes without assuming exact numerator one or that even one D occurs?

First exact test: [coordinates.py](coordinates.py). The initial exploratory test incorrectly included an extra factor $c_i^2$ on the left in the denominator update (AssertionError, exit 1). In fact $n_i/d_i=t_i/z_i$, so $b_{i+1}=D_i(U_i/z_i)^2 t_i^2 e_i$; the corrected test passes.
