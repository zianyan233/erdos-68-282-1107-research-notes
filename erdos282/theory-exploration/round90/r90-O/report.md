SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R90-O | A critical displacement and an interval count for escaping paths

Consider a fresh odd greedy tail with heads $a_i>1$, odd fees $g_i$ and denominators $b_i$. Fix a prime p (possibly two), a finite set of primes S containing p, and an initial head A. Put
$$
 h_i=\log_p a_i,\quad q_i=v_p(a_i),\quad
 r_i=g_i a_{i+1}<2a_i,\qquad
 W_i=v_p(2b_i+r_i).
$$
For an integer m let $m^{(S)}$ denote its positive factor after stripping all primes in S.

**The hypotheses on the tail are:**

* $h_i\to\infty$ and $p\nmid g_i$;
* $\log_p(a_i^{(S)}g_i^{(S)})=o(h_i)$;
* there are fixed $\eta>0$ and an integer $L\ge1$ such that at each sufficiently late i some $j\in[i,i+L]$ has $q_j\ge\eta h_i$.

These allow changing head supports outside S. In particular no fixed list of head words is imposed.

**Results.** Under the fixed-dimensional Subspace Theorem input in §1:

1. On every such path, $W_i=o(h_i)$. A more local obstruction suffices: for every fixed $l\ge1$,
$$
                      \min(2W_i,q_{i+l})=o(h_i).                     \tag{1}
$$
Here (1) does not require the third hypothesis.
2. The set of initial **p-adic** units admitting any such path has Hausdorff dimension zero in the p-adic metric. This holds already for a relaxation requiring only the p-adic equations and the integer row data of §2.
3. With a common starting time for the tests, a fixed growth envelope $h_i\ge H_i\to\infty$, and a fixed stripping envelope $\log_p(a_i^{(S)}g_i^{(S)})\le\epsilon_i h_i$, $\epsilon_i\to0$, the number of possible residues of the initial denominator modulo $p^m$ is $p^{o(m)}$. Thus **every** interval of B integers contains at most $B^{o(1)}$ ordinary starting denominators for these paths, uniformly over the location of the interval.

The distinction between common and path-dependent envelopes matters. A Hausdorff-dimension-zero set alone gives no upper-density assertion for ordinary integers. None of the results excludes every individual positive integer.

## 1. External input and a small-sum lemma

We use the following precise form of the p-adic Subspace Theorem (Schlickewei). The project lists [Bilu, Astérisque 317, Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5) via [R13-O, external inputs](../../round13/r13-O/report.md). We invoke the **fixed finite dimension** formulation, not just its two-dimensional use there. The external input is named here so its scope can be audited; this report does not claim a new verification of that theorem.

For a fixed finite set of places including infinity and a fixed system of d independent rational linear forms in d variables at each place, nonzero integer vectors satisfying
$$
 \prod_{v}\prod_{j=1}^d |L_{j,v}(\mathbf z)|_v
                    <\|\mathbf z\|_\infty^{-\delta}
$$
for fixed $\delta>0$ lie in finitely many proper rational linear subspaces. Here $|p|_p=p^{-1}$; only coordinate forms and one sum replacing one coordinate are needed. If applied in primitive normalization, dividing out a common gcd only reduces the left product (the product of the gcd norms over these places is at least one) and enlarges the right bound.

**Lemma.** In a sequence of lists $z_1,\ldots,z_d$ of a fixed number of nonzero integers with parameter $h\to\infty$, assume
$$
       \log_p|z_j|=O(h),\qquad \log_p(|z_j|^{(S)})=o(h),
       \qquad v_p(z_1)=o(h).
$$
Assume **no zero subsum containing $z_1$**. Then $v_p(\sum z_j)=o(h)$.

Suppose the sum has order at least $\delta h$ infinitely often. Take a subsequence with every $v_p(z_j)/h$ converging. Discard the terms whose limits are positive. The retained sum is nonzero since it contains $z_1$; its p-order is still at least a fixed positive multiple of h, and **every retained term** has p-order $o(h)$.

Such a list is impossible by induction on its length. Length one is immediate. At p replace the first coordinate by the sum; use coordinates at all other places of S and infinity. The product in the theorem is the p-norm of the sum divided by that of the first term, times the product of all exterior factors. This is at most $p^{-c h}$ for some $c>0$. Thus it satisfies the theorem's strict inequality for a small fixed exponent, by the upper size bound. On an infinite subsequence there is a fixed nontrivial rational linear relation among the terms. Eliminate one term by this relation, clear fixed denominators, and omit zero coefficients. The resulting shorter list still has a nonzero sum of high p-order, and every term still has small p-order and small exterior factor. This contradicts induction. First discarding high-order terms is essential: an arbitrary elimination need not preserve the distinguished-term condition.

## 2. The critical displacement before division

In the relaxation require positive integer head and fee labels, $\gcd(a_i,r_i)=1$, $0<r_i<2a_i$, $p\nmid g_i$, and units $b_i\in\mathbb Z_p^\times$ satisfying
$$
                 a_i g_i b_{i+1}=b_i(b_i+r_i).                       \tag{2}
$$
A genuine trajectory with the hypotheses has these unit denominators. At two they are odd. At an odd p, once the denominator is a multiple of p it stays so by unit fees and the actual integer digit equation. This is incompatible with any future p-head, which the third hypothesis ensures. For (1) alone we require the unit condition explicitly.

Fix $l\ge1$, let $k=i+l$, and define integers
$$
 \begin{split}
 U_1&=-r_i^2,\qquad V_1=4a_i g_i,\\
 U_{t+1}&=U_t(U_t+r_{i+t}V_t),\qquad
 V_{t+1}=a_{i+t}g_{i+t} V_t^2,\\
 N&=U_l+r_k V_l .
 \end{split}                                                         \tag{3}
$$
These are the critical orbit from $-r_i/2$ with denominators left **uncancelled**. Replacing $U_1$ by $U_1+(2b_i+r_i)^2$ gives the actual scaled orbit by (2), with the same V's, and the resulting N is $V_l(b_k+r_k)$. Its order is at least $q_k$, since $b_k$ is a unit. The change in N is a multiple of the added square over $\mathbb Z_p$. Hence
$$
                         v_p(N)\ \ge\ \min(2W_i,q_k).                 \tag{4}
$$
No loss for intervening divisions has been subtracted.

If the minimum in (4) is a positive fraction of $h_i$ on a subsequence, then $r_i$ is a unit at odd p and has exact order one at two, by the unit condition on $b_i$. Expand (3) as a sum of integer monomials, retaining all terms. The unique extreme term
$$
                            (-r_i^2)^{2^{l-1}}
$$
has bounded p-order. Every other term is a multiple of $a_i$, whereas this one is coprime to $a_i>1$. No subsum containing it can vanish.

The number of monomials depends only on l. All have size $p^{O_l(h_i)}$ and exterior factors $p^{o(h_i)}$ by the hypotheses, since $a_{i+t}<2^t a_i$ throughout this fixed window. The lemma gives $v_p(N)=o(h_i)$, contradicting (4). This proves (1). If $q_i>0$ then $W_i=0$ since $r_i$ is a p-unit and (2) forces $b_i=-r_i\bmod p$. Combining this with the fixed finite list of lags in the third hypothesis proves $W_i=o(h_i)$. All these little-oh estimates are uniform under the common envelopes: a sequence of violations with positions tending to infinity, even on different paths, gives exactly the same Subspace Theorem contradiction with fixed dimension and fixed places.

## 3. A cost in inverse digits

Take an output ball of depth d (one class modulo $p^d$). On a fixed row the admissible unit inputs in this ball's inverse with $W_i\le w$ are covered by at most two balls of depth
$$
                         \max(0,d+q_i-\lfloor w\rfloor).              \tag{5}
$$
Indeed fix one such input u. Every other input v satisfies
$$
             (u-v)(u+v+r_i)=0\bmod p^{d+q_i}.
$$
The two factors sum to $2u+r_i$, so one of their orders is at most w. This puts v within one of the two claimed balls, centered at u or $-u-r_i$. Without any derivative bound one still gets two balls of depth $\lceil(d+q_i)/2\rceil$. In particular the inverse image of a dimension-zero set under any fixed finite prefix has dimension zero: pull each covering ball back at the cost of at most two choices per row and a depth divided by at most two per row.

For the tail after a fixed cutoff, reindex at zero. Write $T_n=\sum_{i<n}h_i$. Suppose there the third hypothesis holds and $h_i\ge R_0$ with $R_0\ge4L$. For each i below $n-L$ assign the cost $\eta h_i$ to a witnessing index j. At most $L+1$ assignments hit one j. Since $h_i\le h_0+i$, for $n\ge h_0$ the last L heights sum to at most $L(h_0+n)\le T_n/2$. Hence
$$
                     \sum_{i<n}q_i\ge c T_n,\quad
                     c=\frac{\eta}{2(L+1)} .
$$
If $W_i\le c h_i/2$ throughout the tail, iterating (5) backwards from depth zero gives at most $2^n$ balls of depth at least $cT_n/2$ for a fixed word of n rows. One may assume $0<\eta\le1$ by reducing it if needed.

## 4. Counting all paths together

At a head of log size h, if both $g_i$ and $a_{i+1}$ have exterior factor at most $p^{\epsilon h}$, the number of labels $(g_i,a_{i+1})$ is at most
$$
                     p^{2\epsilon h}\big(C_S(1+h)\big)^{2|S|}.       \tag{6}
$$
This uses $g_i,a_{i+1}<2a_i$, choosing exterior integers and then the S-exponents. The stripping bound at time $i+1$ controls the next head even if the fee at that time is unrelated; $h_{i+1}\le h_i+1$ suffices. Thus the logarithm of the branching bound is $o(h)$ on sufficiently high tails with the prescribed small stripping bounds.

**Hausdorff dimension.** Fix any $s>0$. Pass to tail classes where the derivative and cost conditions of §3 hold and (6) is bounded by $p^{s c h/4}$ at every row. This costs just a sufficiently large lower bound on h and sufficiently small exterior-factor tolerance depending on s. Make the lower bound large enough for $2p^{-s c h/4}\le1/2$ as well. There are countably many possible initial cutoffs and finite label prefixes. For one such tail, the sum of the s-powers of the diameters in the n-row cover is at most
$$
       \sum_{\text{words}}\ 2^n p^{-s c T_n/2}\le 2^{-n}
$$
for all sufficiently large n: expand one level at a time and apply (6) at the current head. The mesh tends uniformly to zero. To pull this conclusion back through varying prefix lengths, one must account for the exponent lost in (5). For any desired initial exponent $s_0>0$, one may instead keep the derivative and cost cutoff fixed first. Split into countably many possible finite prefixes through that cutoff. **After** it, (5) with the fixed bound $W_i\le c h_i/2$ is used. For each fixed prefix of length k, use $s<s_0/2^k$ in the tail estimate; further finitely many rows needed to reach its branching threshold cost only a bounded *additive* depth loss by (5) with known $W_i$ bounds. Split by those additional finite prefixes as needed. This gives dimension zero at the initial cut. Equivalently, a fixed finite polynomial prefix is locally bi-Lipschitz away from finitely many critical points, but the explicit ball calculation already suffices.

**Counting residues.** Under common envelopes fix once and for all a cutoff k so that the derivative and cost conditions in §3 hold for every admissible path thereafter. There are finitely many prefixes of that length for a fixed initial head, by the row bounds. In each suffix tree stop a branch when $T_n$ first reaches $D m$, where D is any fixed constant greater than $2^{k+1}/c$. Then uniformly at these leaves
$$
                 n=o(m),\qquad T_n=Dm+o(m).
$$
Indeed the common lower envelope tends to infinity, so the average h tends to infinity uniformly. Before the last step the sum is below $D m$, and the final h is at most $h_0+n$. Bounded n cannot reach arbitrarily high m for a fixed starting head.

The number of leaves is $p^{o(m)}$. For any $\epsilon>0$ the branching bound is at most $p^{\epsilon h}$ after a fixed additional cutoff, uniformly by the envelopes. Assign mass one to the root and divide equally at each branching in the pruned tree of possible prefixes. Each leaf receives mass at least a fixed constant times $p^{-\epsilon T_n}$, proving the claim by letting $\epsilon$ tend to zero with D fixed in the estimate. Each fixed word costs at most $2^{n+k}=p^{o(m)}$ balls and the depth after returning through the initial k rows is at least $cT_n/2^{k+1}>m$. Taking $m=\lceil\log_p B\rceil$ gives the interval assertion.

## 5. Where this applies

A concrete application is to escaping three-prime mixed odd heads, under square fees as in [R88-O §2](../../round88/r88-O/report.md). Every two consecutive flanked even heads include a pure power of two. If eventually $a_{i+1}\ge a_i^\theta$ for some fixed $0<\theta\le1$, each index is within at most three rows of a future pure head of two-order at least $\theta^3 h_i$ (take $p=2$). The stripping hypothesis then suffices; it is automatic for unit fees. More generally if $\lim\log(a_i)/i$ exists and is positive, the ratios of successive log sizes tend to one and $g_i<2a_i/a_{i+1}$ gives $\log g_i=o(\log a_i)$, even with arbitrary primes in the square fees.

The four-prime construction of [R91-O](../../round91/r91-O/report.md), with its optional quarter-share choice, satisfies the dyadic cost condition as well. There $W_i\le1$ directly since each even head is divisible by eight. Thus §§3–4 apply to that family **without** the external theorem.

There is no conclusion here for general paths with no recurrent high-order prime in bounded windows, or severe drops preventing this comparison. In particular small-dimensional p-adic sets can contain ordinary integers. The declared external input is used only for the nonuniform critical orders in §§1–2.

[audit.py](audit.py) checks exact critical displacement divisibility at multiple lags on actual integer trajectories, the unique extreme term modulo the initial head, and the two-ball bound in finite rings. These checks are not a test of the Subspace Theorem.

