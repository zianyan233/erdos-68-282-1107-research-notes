SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R67-X | When the terminal primes occur matters

Use an actual terminating ordinary word starting at reduced $a/q$ with first root at least 5, indexed $n_0,\ldots,n_t=N$, $t\ge2$. This also applies after restarting at any ordinary suffix; use that suffix's own denominator. We give a position-sensitive upper bound complementary to the unweighted [R44](../../round44/r44-X/report.md) and the numerator estimates in [R51](../../round51/r51-X/report.md).

## 1. Exact terminal pair and the third term

Write $x=n_{t-1}=g u,\ y=N=g v,\ (u,v)=1$ and $z=n_{t-2}$. Then
$$ B=\operatorname{den}(x^{-2}+y^{-2})=(guv)^2/(g^2,u^2+v^2) . $$
Here $(uv,u^2+v^2)=1$. For a product D of primes $3\bmod4$ dividing g, each to order one in x and y, $(Duv)^2\mid B$. With $C=\operatorname{den}(z^{-2}+x^{-2}+y^{-2})$ one has
$$ (Duv/(Duv,z))^2\mid C,\qquad I(uv)^2\mid C $$
where I denotes the part on primes $3\bmod4$. The first follows from $B\mid\operatorname{lcm}(C,z^2)$; in fact any prime power of Duv not matched in full by z must be present squared in C. For the second, whenever such an inert prime divides uv, the x,y orders are unequal. Among z,x,y at most two terms have maximal order; their scaled unit squares cannot sum to zero modulo p. Hence C contains the square of the full maximum. The same argument need not protect D itself. See [pair test](cost.py) and [primitive test](inert.py).

## 2. A weighted inequality for all lengths

Write $\mathcal L=\operatorname{lcm}(n_0,\ldots,n_t)$ and
$$ w_i=2^{t-1-i}\ (i<t),\qquad w_t=0 . $$
For each $p\mid\mathcal L$ put $h_p=v_p(\mathcal L)$, $f_p=v_p(q)$ and list the indices $j_1(p)<\cdots<j_m(p)$ attaining $h_p$. The exact sum gives $q\mid\mathcal L^2$. Then
$$
 \boxed{\quad
 \mathcal L^2\prod_{p\mid\mathcal L}
 p^{\, f_p w_{j_1(p)}+2 h_p \sum_{r=2}^{m}w_{j_r(p)}}
 \ \le\ (4q)^{2^t}/4 .\quad} \tag{1}
$$
This counts earlier repeats more heavily than later ones, **without** requiring disjoint time windows or pairwise coprimality between different roots. The first occurrence need not be charged at a prime outside q.

Let $L_i=\operatorname{lcm}(q,n_0^2,\ldots,n_{i-1}^2)$, $d_i=(L_i,n_i^2)$, and let $q_i$ be the true reduced denominator at i. Then $q_i\mid L_i$, $n_i^2\le4q_i$, so
$$
 4L_{i+1}\le (4L_i)^2/(d_i L_i/q_i).
$$
At t the state is $1/N^2$, hence $L_t=\mathcal L^2$. Iteration gives (1) with the displayed prime product replaced by $\prod_{i<t}(d_i L_i/q_i)^{w_i}$. At $j_1$ the order of d is at least f, and on every subsequent maximum it is exactly $2h$. Distinct prime contributions multiply even at one index. Discarding the other factors proves (1).

## 3. Power savings from omissions in the last pair

Keep only primes $p\equiv3\bmod4$ with $2h_p>f_p$, and let J be the product of their **full** $p^{h_p}$. Write $J_1$ for the subproduct over those with unequal orders in x and y. Necessarily $m\ge3$: scale the identity by $p^{2h_p}$ and reduce modulo p. One or two nonzero squares cannot sum to zero. Therefore $j_2\le t-1$. For $p\mid J_1$, at most one of the last two indices is a maximum, so $j_2\le t-2$. Consequently
$$
 \boxed{\qquad 2 N J J_1\ \le\ (4q)^{2^{t-1}} .\qquad} \tag{2}
$$
More generally if at most one maximum is in the final k positions, then $j_2\le t-k$ and its weight is at least $2^{k-1}$. This is a debit for a **missed** maximum even if there were arbitrary other earlier occurrences. For squarefree q, J contains $I(N)$ and $J_1$ contains $I(v)$ and $I(u)$ with their full orders in uv. In general primes with $2h=f$ must not be counted this way. If $J J_1\ge N^\lambda$, (2) gives $N^{1/2^{t-1}}\le(4q)^{1/(1+\lambda)}$, uniformly in t.

For the [R63 primes](../../round63/r63-X/report.md) returned at exactly two later roots with no other later multiples of p, $f=1,h=1$ (higher order cannot cancel at just one or two maxima). The first, second and third maximum indices are 0 and the two return indices. In (1) each contributes the factor $p^{2^{t-1}+2w_{j_2}+2w_{j_3}}$. The two return indices can be shared by any number of primes. Higher-order returns can instead use (1) with their actual maxima; one cannot retain the index 0 maximum in that case.

**Boundary.** No lower bound $J J_1\ge N^{\lambda}$ with a fixed positive $\lambda$ has been proved for all terminal words. Even a better exponent on q would not bound t by itself. The [local shadows](../../round66/r66-X/report.md) are not counterexamples because (1) uses the true entry denominator.
