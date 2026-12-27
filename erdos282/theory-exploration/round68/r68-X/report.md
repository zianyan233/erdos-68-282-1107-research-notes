SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R68-X | A finite test at the overlap ceiling

Let $R_i$ be the positive rational remainder just before ordinary square choice $n_i$. Consider any block of m strict steps with a further root $n_m$ (possibly terminal). Fix an integer clearing seed D with $D^2 R_0$ integral, and use the actual
$$ M_i=\operatorname{lcm}(D,n_0,\dots,n_{i-1}),\quad V_i=M_i^2 R_i,\quad X_i=\log n_i,\qquad
 r_i=\log\gcd(n_i,M_i)/X_i. $$
The seed may include history before the block. We take $X_0\ge10^{18}$ to simplify constants. Earlier ordinary starts can discard an initial bounded number of steps to reach this threshold if the orbit lasts that long. Statements below count the retained block and include its entrance cost.

**Main elementary statement.** Define
$$ B=\frac m2-\sum_{i<m}r_i+b_0+\sum_{i<m}(\log2)/X_i,\qquad b_i=\log M_i/X_i-1 . $$
Then $B\ge0$. At most
$$ 1+12\cdot10^6 B \tag{1} $$
starts $0\le i\le m-3$ have all three $R_i,R_{i+1},R_{i+2}$ in the same rational square class. In particular high average log-overlap approaching $1/2$ with negligible entrance cost forces **at least half the edges to change class**, up to $o(m)$. The proof uses only the next three steps, not the $O(\log n_i)$ lookahead in [R13](../../round13/r13-X/report.md). This shorter test needs near-minimal growth as well as light lifts.

## 1. Two bounds, one exact deficit identity

The choice rule gives $M_i\ge n_i$ since $M_i/\sqrt{V_i}\in(n_i-1,n_i]$. We have
$$ M_{i+1}=M_i n_i^{1-r_i},\qquad
 \log M_m\le\log M_0\prod_{i<m}(2-r_i)\le\log M_0(2-\bar r)^m . $$
Here $\bar r$ is the average. Thus positive average overlap improves the growth base in the upper bound for $X_m$, in contrast to only changing a prefactor. Since $n_{i+1}>n_i^{3/2}/2$, put $e_i=X_{i+1}/X_i-3/2+(\log2)/X_i\ge0$. Substitution gives
$$
 B=b_m+\sum_{i<m}\big(e_i+(X_{i+1}/X_i-1)b_{i+1}\big)
 \ge\sum_{i<m}(e_i+.49 b_{i+1}) . \tag{2}
$$
In particular $\sum(\log2)/X_i<3/X_0$. Use any $\tau$ between $10^{-16}$ and $10^{-6}$. Call a start good if the four b's and three e's beginning there are at most $\tau$. Apart from the first start at most $12B/\tau$ starts fail, counting each exceptional b at most four times and each e at most three. The M here is a square-clearing scale, not the history LCM of squares in [R67](../../round67/r67-X/report.md); the two have different initializations for nonsquare denominators.

## 2. Local norm with an odd sign

Relabel a good start as 0. Put $g_i=(M_i,n_i)$, $s_i=M_i/g_i$, $t_i=n_i/g_i$. Then
$$
 M_{i+1}=M_i t_i=n_i s_i,\quad
 V_{i+1}=t_i^2 V_i-s_i^2,\quad
 u_i=(t_i\sqrt{V_i}+s_i)^2/V_{i+1}>1 .
$$
The following bounds hold for $0\le i\le2$ (the V bound also at 3):
$$
 \log V_i\le3\tau X_i,\quad
 |\log s_i-X_i/2|\le4\tau X_i,\quad
 |\log u_i-X_i|\le20\tau X_i. \tag{3}
$$
Indeed $M_i/(n_i-1)>\sqrt{V_i}$, and $\log s_i=(1+b_{i+1})X_{i+1}-X_i$. For u use $s_i< t_i\sqrt{V_i}=\sqrt{s_i^2+V_{i+1}}<2s_i$ by the first two estimates. None of $V_0,V_1,V_2$ is square: else the two factors $t_i\sqrt{V_i}\pm s_i$ are positive integers and their product exceeds $2s_i$, contradicting (3).

Suppose those three classes agree, so all three u's lie in the same real quadratic field and conjugation inverts them. For $h=0,1$ put respectively $(l,k)=(9,4),(3,2)$, and let $J_h=(t_h,s_2)$. Consider
$$
 A=V_{h+1}^l V_3^k(u_h^l+u_2^k).
$$
This is a nonzero algebraic integer divisible by $J_h$. Indeed $V_{h+1}(u_h+1)$ is divisible by $t_h$ and $V_3(u_2-1)$ by $s_2$ in the algebraic integers by direct expansion. Raise the cleared congruences to powers and use **odd l**, so the two constant terms cancel. No inverse modulo a possibly nonunit V is taken. Its norm gives
$$
 2\log J_h\le 2l\log V_{h+1}+2k\log V_3+\log4+|l\log u_h-k\log u_2| .
$$
By (3) and $|X_{i+1}/X_i-1.5|\le\tau$ we obtain $\log J_h\le1000\tau X_0$: indeed each $X_i\le4X_0$ through 3 and $|lX_h-kX_2|\le16\tau X_0$. This is a direct finite version of the sign mechanism in [R15](../../round15/r15-X/report.md), without a multiplicative dependence theorem.

But $s_2\mid M_0 t_0 t_1$ implies $s_2\le M_0 J_0J_1$. Its log is at least $(1/2-4\tau)(1.5-\tau)^2 X_0>1.12 X_0$; the right side has log at most $(1+2001\tau)X_0$. This contradiction gives (1) at $\tau=10^{-6}$.

## 3. Optional consequence using the earlier pair theorem

This paragraph imports the **paper argument** of [R18 §§2–4](../../round18/r18-X/report.md), not a fresh verification of its quantitative subspace theorem input. If d distinct square classes occur in the block, then
$$
 m-2\le 1+12\cdot10^{16}B+2 C d(d-1),\qquad C=10^{4000000}. \tag{4}
$$
Use $\tau=10^{-16}$. Every good start has a changing edge at i or $i+1$, with both end classes nonidentity by §2. Either is a qualifying start of R18: its three V's obey (3) and all its used steps exist. Here R18 §§2–4 only use the first two strict steps and size of the third lift; their finite-set argument uses growth between rows but no continuation beyond the last such lift. Thus each ordered pair contributes at most C rows, each serving at most two good starts. This gives (4). For blocks with $b_0=o(m)$ and $\bar r=1/2-o(1)$, it implies $d\gg\sqrt m$ and square-class rank at least $\tfrac12\log_2 m-O(1)$ even without a pointwise assumption on every lift. The large constant is not a practical finite cutoff.

**Limits.** The inequality does not force average overlap near $1/2$, a small entrance cost in arbitrary shifted blocks, or bounded rank. It does not close the original termination question.
