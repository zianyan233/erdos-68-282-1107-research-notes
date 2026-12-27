SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R106-X | A failed all-height product-formula route

Target: exclude terminal words at arbitrarily large final height without extrapolating a cutoff. This attempt **cannot by itself resolve the problem**. The failure is structural.

Let $Y_i=1/n_i^2$, $x=\sum_iY_i=a/q$ reduced, $h_i=\log n_i$. At a prime p and each level $r>v_p(q)$ put $S_{p,r}=\{i:2v_p(n_i)\ge r\}$, keeping only nonempty sets. Each such set has at least two members. For integral polynomial P of total degree D let $\delta_S(P)$ denote its degree in the translating vector v when $Y\mapsto Y+v$ with $v$ supported on S and $\sum_i v_i=0$. Then $P(Y)\ne0$ implies
$$
 2\min_{\alpha\in\mathrm{supp}(P)}\sum_i\alpha_i h_i\le
 D\log q+\sum_{p,r}\delta_{S_{p,r}}(P)\log p+\log\|P\|_1.
$$
Indeed, successively remove the leading p-adic poles at the highest remaining level r by subtracting $p^{-r}v_r$ with $v_r$ integral, supported on $S_{p,r}$, of sum zero; the leading residues sum to zero and thus lift with sum zero. What remains has denominator valuation at most $v_p(q)$. In the polynomial expansion in these vectors, the total degree involving all levels at least r is bounded by $\delta_{S_{p,r}}(P)$ by nesting of the sets. Counting all levels and using D for the base denominator gives the asserted upper bound for the denominator. The archimedean size supplies the other side. This extends the obvious inequalities on the boundary of a subset of roots obtained from partial sums.

But every bound so derived has a nonsquare model, even with common LCM overlaps and arbitrarily large terminal height. In the polynomial ring $\mathbb Q[z]$ set
$$
 F_0=z,\qquad F_{i+1}=F_i(F_i+1),\qquad
 Y_i=1/(F_i+1)\ (0\le i<k),\qquad Y_k=1/F_k.
$$
Their sum is $1/z$, and the inverse terms have degrees $2^i$, including the last. The $F_i+1$ are pairwise coprime and each divides $F_k$; all canceled supports are edges from i to k. At infinity, $Y_i$ vanishes to order $2^i$. Therefore the foregoing polynomial inequality with degrees instead of logarithms holds **exactly** without the coefficient loss for every P nonzero on this model. In particular a strategy using positivity or a unique lightest monomial for nonvanishing cannot exclude all asymptotic profiles; no numerical search for such P is needed. Positive integer specializations at $z\ge25$ also obey strict ordinary greedy cells for the *real* roots $\sqrt{1/Y_i}$: at a nonterminal root the gap to $\sqrt{F_i}$ is strictly between zero and one.

This is not a counterexample: at the last step $F_{k-1}+1$ and $F_k$ cannot both be squares for positive integers since that would force consecutive positive squares. A successful argument must exploit actual square arithmetic or special input information not preserved in the nonsquare model.
