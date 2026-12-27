SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R80-O addendum | A moving cap and an estimate at the actual first loss

Use an unbounded infinite fresh odd greedy suffix, eventual rise cap three, notation of [the main report](report.md). The exact cap in that report can be weakened. All logarithms are natural. These statements are still conditional restrictions on the original problem.

1. If $\limsup_{a_i\to\infty}g_i^{3/2}/a_i\le9/2$, then $r_k\ge1/3-o(1)$ at **all** late indices, and $m_k\ge 3a_t/2-O(1)$ for the actual first loss t of the pair at k.
2. Put $\Gamma=\limsup_{a_i\to\infty}(\log\log a_i)(g_i^{3/2}/a_i-9/2)$. For $\Gamma<+\infty$ we have
$$
 m_k\ \ge\ \frac32 a_t+\left(\frac{a_t}{32}\right)^{1/5}-O(1).       \tag{A}
$$
For example if eventually at large heights $g_i^{3/2}\le(9/2)a_i+L a_i^{1/5}$ for a fixed $L\ge0$, then
$$
 m_k\ \ge\ H/3+(1/2-L/3)(2H/9)^{1/5}-O(1).
$$
The same lower bounds apply to the reflected barrier and each failed gap in the main report. The latter error can depend on the gap.
3. If $\Gamma<(9/2)\log2$, all three drop restrictions $5,471,2439$ in the main report hold, including the signed h restrictions. We do **not** claim the exact integer inequality (3) unchanged.

## 1. Starting without the endpoint floor

Use [R71](../../round71/r71-O/report.md) with a fixed finite global D, which is available by $g_i<a_i$ at bounded heights and the assumed limsup elsewhere. Its first loss has $a_t\ge H/D$, $H=P_k^3$, and $D_k^*=g_t^{3/2}/a_t\le9/2+o(1)$ uniformly. In particular $a_t\ge(2/9-o(1))H$. Let $l=f(k)$ be the last prime index before t and $m=m_k$ the actual maximum from cut $k+2$ to the input t. We have $m\le r_k H$. If $r_k<1/3-\epsilon$ for any fixed $\epsilon>0$, the exceptional case $u_{l+1}=g_{l+1}=3$ in R71 cannot occur at sufficiently late k: it forces
$$
 a_{l+1}>\frac32 a_{l+2}\ge\frac32 a_t-O(\log H)
$$
by the composite net gain bound of R71 §2. Hence $r_{f(k)}\le0.95 r_k$ by R71 (1) because $\mu_k\le9/10$. This argument applies again at $f(k)$ and every descendant, contradicting $r_i\ge1/D$. This proves the uniform $1/3-o(1)$ without summability of the positive excesses.

Set $a=a_t$. If $m>3a/2+a^{1/5}$ both height bounds are immediate. Otherwise $a\gg H$ and all the strict leading comparisons of main §1 apply with scale a. In detail, $B=a_{l+1}$ and $E=a_{l+2}$ are at least $a-O(\log H)$. A cofactor $v=u_{l+1}\ge5$ implies $A=a_l>(5/3-o(1))B$, impossible. For $v=3$, cancellation one requires $A\le 2m/9+O(P_k)$ by the same last-erasure and 3-trigger argument, contradicting $B\le A+3$; cancellation at least 5 is also impossible by $E<2B/5$ in that case. Hence $v=g_{l+1}=3$. We get $A,B=3a/2+O(a^{1/5})$ and all heights from $l+2$ through t are $a+O(a^{1/5})$, with unit cancellation before t on that interval. The same two bounded cofactors as in main §1 supply the shifted barrier: the estimate uses only the lower bound $r_i\ge1/3-o(1)$. Therefore
$$
 E,\ D'=a_{l+3}\ \ge\ a-O(1),\qquad m\ge B>3E/2.
$$
This finishes assertion 1.

## 2. The loss error in the orientation

For finite upper bound on $\Gamma$ take any positive $C_*>\Gamma$. Since $H/D\le a_t\le H(k+2)^{O(1)}$ and $\log P_k=\Theta(2^k)$, $\log\log a_t=k\log 2+O(1)$. By assertion 1, the common floor for $m_k/H$, $r_k$ and $T/H$ at any failed gap of main §2 is at least
$$
 \frac{1-\epsilon_k}{3},\qquad
 0\le\epsilon_k\le\frac{2C_*}{9k\log2}+O(k^{-2}).                    \tag{B}
$$
Indeed $g_t^{3/2}\ge H$ and the denominator in the bound for $a_t/H$ is at most $9/2+C_*/(k\log2+O(1))$. The $O(1)$ additive losses in the unnormalized heights are absorbed. The gap proof uses a finite D only, including for the smaller persistent prime.

Temporarily let $A,B$ be the two local heights at indices $k,k+1$ when the choices there are $P,vQ$, and $U=g_{k+1}a_{k+2}$. For $v=3$ and $B/A\to1$ the parameter $\eta=(1-\epsilon_k)B/A$ exceeds $1/2$. Repeat the interval argument in main §3 exactly with this $\eta$ and (B). With $d=A-B$ (not yet assumed positive), $\delta_k=B\epsilon_k$ and $f=(eU+3B)/P\ne0$, the result is
$$
 c|f|\ \le\ (d+\delta_k)\frac UA+o(1),\qquad c=4\ \text{or}\ 14.          \tag{C}
$$
In fact the remaining error is $O(A/P)$ since $B/A\to1$. No multiplication of the $\delta_k$ error by A for integer rounding is allowed. By $B\le3k+O(1)$ one has $\delta_k\le2C_*/(3\log2)+o(1)$.

## 3. The height gain

Return to the four local heights $A,B,E,D'$ at l in §1. Use (C) at **l**. Here $U=3E$, $f=3F$ in the notation of main §5. Since $d=A-B\ge-3$, $E<2B/3$ and $\delta_l=O(1)$, we get $6|F|\le d+O(1)$. Indeed for $d\ge0$ use $B/A\le1$, and for $-3\le d<0$ the extra factor $B/A=1+O(1/A)$ multiplies a bounded quantity.

Choose a fixed positive integer J so that $d_*=d+J\ge|d|$, $d_*\ge1$ and $6|F|\le d_*$. The nonzero multiple (5) of main §5 is unchanged: its proof needs the actual identities, parity and $3\nmid E$, not positivity of d. Put $W=m-3a/2+J+K_0$ with $K_0$ large and fixed. Then $d_*+s/2\le W$, $|r|\le2W/3$, where $s=2B-3E>0$, $r=D'-E$. For the bound only, use $|2d+s-2F|\le2d_*+s+2|F|$. Exactly the envelope of main §5 with $x=d_*/W$ gives $a-O(1)\le E\le32W^5$, proving (A). If the absolute excess is at most $L a_i^{1/5}$, set $a_*=2H/9$. At t one has $a\ge a_*-(2L/9)a_*^{1/5}$ directly, considering $a\le a_*$ and $a>a_*$ separately. Substitute in (A).

## 4. When 3 is absent the local error is smaller

Let $R_k$ denote the running maximum through index $k+1$. Take the first sufficiently late dominant prime exceeding $(2D R_k)^{1/3}$. Call it p. By R69 its predecessor has size at most that cutoff, so $p\le R_k^{2/3+o(1)}$, and its index is $O(\log\log R_k)=o(k)$. It has persisted since its introduction, since a loss costs $g^{3/2}\ge p^3>D R_k$. If 3 is absent at index k, restart after the last erasure of 3 since p entered, or just after p entered if no such erasure occurred. The restart height is at most $2R_k/9+O(\log\log R_k)$. A further gain of more than $O(p)$ would trigger 3 by the forced crossing, leaving it present at k. Thus
$$
 3\nmid b_k\quad\Longrightarrow\quad a_k\le (2/9+o(1))R_k\le (2/3+o(1))k.
$$
For $v=3$ and $g_{k+1}=1$, the choice $3Q$ makes $3\nmid b_k$ necessary. Hence in this case $\delta_k\le4 C_* /(27\log2)+o(1)$.

## 5. Recovering the exact local exclusions

Choose $C_*<(9/2)\log2$ still above $\Gamma$ and positive. Now $\delta_k$ is bounded strictly below 3, and strictly below $2/3$ when $g_{k+1}=1$ and $v=3$. To exclude $d\le3$ at late prime-to-composite entries, suppose first A stays bounded along a subsequence. Then $vB\le3A$ eventually by $r_k\ge1/3-o(1)$ and discreteness. All cases of main §3 work unchanged along that subsequence since the orientation errors there are $o(1)$ even after multiplication by bounded A. Otherwise pass to $A\to\infty$ and $-3\le d\le3$. Then $v=3$ by the same ratio bound. If $g_{k+1}>1$, then $3\mid f$ so (C) gives $12\le (d+\delta_k)U/A+o(1)$, impossible since $U<2B$ and $B/A\to1$. If $g_{k+1}=1$ then $U\le B+3$, and $4\le(d+\delta_k)U/A+o(1)$ is impossible as well.

Finally take $5\le d\le A^{1/4}/3$ followed by two rises, $A\to\infty$. Again $v=3$, the rises have cancellation one, and $U=B+j<A$ for $j=1$ or 3. Thus $c|f|\le d+\delta_k+o(1)<d+1$, hence $c|f|\le d$ by integrality. This is stronger than the bound on f used in R73 §2. The signed divisibility, two-rise equality and residue argument there therefore give the same $h$ and $Z=Y$. In each finite row of main §4 we have $q|f|>d$ strictly (equality would require $|h|\mid h^2+h+1$ with $|h|>1$). A failed gap would give (C) with q replacing c using the same start, impossible by rounding. The graph and all the peak tests are unchanged.

This does not handle arbitrary rates of approach to $9/2$ for the menu, a limsup above $9/2$, or general survival. The computations in the main report need no extra classes for this extension.
