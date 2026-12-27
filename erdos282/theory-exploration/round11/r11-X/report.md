SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R11-X · Global compatibility of square-greedy lifts

## 1. Executive summary

**[OPEN] Original problem.** I neither construct an infinite rational square-greedy orbit nor prove universal termination. In particular the existence of an infinite ordinary word with fixed $D$ and $\limsup\Phi_i<1$ remains undecided. This question, not a finite consistency problem, is equivalent to finding a counterexample to the square variant of Erdős 282.

**[PROVED — PAPER] Internal results.**

* Two roots suffice **on every ordinary word**, for product or LCM history, if one tests a ceiling in the incoming residue class instead of just the size of a symmetric distance. No third root, unknown numerator or lower bound $t_i>1$ is needed. Keeping a distance-only test has a distinct tail threshold.
* With the LCM, one can instead test just the current open cell using at most **two past terms per prime**. One leader suffices except possibly at explicitly recognizable cuts, separated eventually by at least three positions. I give the exact integer discrepancy left at those cuts. This is a statement about equality of lifts, stronger than testing their square classes separately.
* A block of at most four subtractions obstructs sustained dyadic growth of the true lifted integers. It gives a real two-root nonresonance bound on any such partition. In particular a family attaining the exceptional spacing three is irrational, even without a diagonal choice against candidate seeds. More generally, under $n_{i+1}=\kappa n_i^{3/2}(1+O(n_i^{-\epsilon}))$ with $1/\sqrt2<\kappa<1$, bounded gaps between those exceptional cuts force $\kappa^{-2d}$ integral for every recurring gap $d$ on a rational orbit.
* The archived global count already allows arbitrary length and reaches $Q^{9/4+o(1)}$ with density zero. The R10-X count has a different exponent tradeoff, not a longer range. I obtain no unrestricted last-height bound.

Labels apply through the corresponding proofs. “Internal” compares with the specified reports, not the entire literature. The block lemma below is an independent elementary statement, not a solution of the literature question. No projected marker constraints are used.

## 2. Setting and reduction · [PROVED — PAPER]

The inputs are rational in
$\mathcal I=[0,\pi^2/6-1)\cup[1,\pi^2/6)$.
At a positive remainder subtract the reciprocal square of the least unused affordable positive root. Zero persists. In the upper window first remove 1; previously unaffordable roots stay unaffordable. In the lower window using every root from 2 would overspend. A last skipped $m\ge2$ would leave less than $m^{-2}$ but require at least $\int_{m+1}^{\infty}t^{-2}dt=1/(m+1)$, impossible. Thus on an infinite orbit one may restart after a sufficiently late skip with ordinary roots $n_0\ge8$. Indeed, writing $r_i$ for the incoming remainder, the ordinary rule gives on positive continuation
$$
 n_i^{-2}<r_i<(n_i-1)^{-2},\qquad
 0<r_{i+1}=r_i-n_i^{-2}<\Delta(n_i),\quad
 \Delta(n)=(n-1)^{-2}-n^{-2}<\min(n^{-2},4n^{-3})
 \quad(n\ge4).
$$
So the ordinary rule persists, the roots diverge, and $r_i=\sum_{j\ge i}n_j^{-2}$. Conversely a series with these strict cells really is an infinite ordinary greedy expansion. Its total $x=r_0<1/49$ lies in the lower window. Rationality is unchanged by any finite prefix. A terminating last cell, unlike these cells, includes its left endpoint.

Put $P_i=\prod_{j<i}n_j$, $s_i=\sum_{j<i} n_j^{-2}$, $L_i=\log n_i$. The inequalities
$$
 L_{i+1}-\log4\ge\tfrac32(L_i-\log4),\qquad
 i=O(\log L_i),\qquad P_i\ll 2^i n_i^2                                      \tag{1}
$$
follow by iteration and, for the last one, by multiplying
$n_j^3/n_{j+1}^2<n_j^3\Delta(n_j)=2(1+O(1/n_j))$ for $j<i$.
The product on the left is $n_0^2 P_i/n_i^2$ and $\sum 1/n_j<\infty$.
In particular $C^i=n_i^{o(1)}$ for any fixed $C>0$.

## 3. Direction A · Exact carries rather than independent approximations

### A1. Product test and the plateau-safe version · [PROVED — PAPER]

Use either row, with a fixed positive integer $D$:

|History scale $F_i$|Ratio $m_i=F_{i+1}/F_i$|Subtracted integer $c_i=F_{i+1}/n_i^2$|
|---|---|---|
|$W_i=D P_i^2$|$n_i^2$|$W_i$|
|$W'_i=M_i^2$, $M_i=\operatorname{lcm}(D,n_0,\ldots,n_{i-1})$|$t_i^2$, $t_i=n_i/\gcd(n_i,M_i)$|$(M_i/\gcd(M_i,n_i))^2$|

Both scales clear $s_i$, divide their successors, tend to infinity and satisfy $F_i\le D^2 P_i^2$. Write
$$
 Z_i^{(a)}=F_i\sum_{j=i}^{i+a-1}n_j^{-2},\quad
 b_i^{(a)}=F_i r_{i+a},\quad v_i=F_i r_i-U_i .
$$
For any integer choices $U_i$,
$$
 h_i=U_{i+1}-m_iU_i+c_i=m_i v_i-v_{i+1},\qquad
 \frac{h_i}{F_{i+1}}=
 \left(s_{i+1}+\frac{U_{i+1}}{F_{i+1}}\right)
 -\left(s_i+\frac{U_i}{F_i}\right).                                      \tag{2}
$$
Thus $h_i$ measures a change of the **starting value**. If $v_i$ is bounded, eventual $h_i=0$ is equivalent to eventual $v_i=0$: for $j>i$ in a zero run, $v_j=F_jv_i/F_i$. This uses unbounded cumulative growth, not strict growth at each step. At $t_i=1$, $v_{i+1}=v_i-h_i$.

By (1),
$$
 b_i^{(2)}\le n_i^{-1/2+o(1)},\qquad
 m_i b_i^{(3)}\le n_i^{-3/4+o(1)}.                                    \tag{3}
$$
The exponents are $4-2(3/2)^2$ and $6-2(3/2)^3$, respectively. Let $U_i=\lfloor Z_i^{(3)}+1/2\rfloor$. For either scale,
$$
 \limsup m_i\operatorname{dist}(Z_i^{(3)},\mathbb Z)<1
 \quad\Longleftrightarrow\quad F_Nx\in\mathbb Z\ \text{for some }N.         \tag{4}
$$
Indeed on the left $m_i|v_i|\le1-\epsilon$ eventually for some $\epsilon>0$. The $m_i$ are unbounded on every tail, since otherwise $F_i$ grows at most exponentially in $i$, whereas $F_i\ge n_{i-1}^2$. At arbitrarily late indices $j$ we have $|v_j|<\epsilon$. Backwards, $|h_{j-1}|<1$, hence $h_{j-1}=0$ and $|v_{j-1}|\le |v_j|$. Repeat to any fixed late cut. Now use (2). Conversely a cleared total gives integer true lifts thereafter and (3) gives limit zero. A rational of denominator $q$ never cleared stays at distance at least $1/q$ before truncation.

In the product row the statistic is exactly $\Phi_i=n_i^2\operatorname{dist}(W_i\sum_{j=i}^{i+2}n_j^{-2},\mathbb Z)$. For bounded $\Phi_i$, $v_{i+1}=o(1)$, so $\Phi_i=|h_i|+o(1)$ by (2)–(3). This recovers the R10-X integral finite limsup. I do **not** infer this last approximation just from bounded $t_i^2\operatorname{dist}$ at a plateau. Taking existential $D$ in either row gives rationality, and §2 gives the equivalence with the original counterexample question. For fixed $D$ the rows need not clear the same denominators.

### A2. A universal two-root test with no small-tail-ratio hypothesis · [PROVED — PAPER]

Set $Z_i=Z_i^{(2)}$, $b_i=b_i^{(2)}$, $U_i=\lceil Z_i\rceil$, $e_i=U_i-Z_i\in[0,1)$. The ceiling of an integer is itself. Then
$$
 \boxed{\quad \exists N:\ F_Nx\in\mathbb Z
 \quad\Longleftrightarrow\quad
 U_i\equiv-c_{i-1}\pmod {m_{i-1}}\quad\text{for every sufficiently large }i.\quad}       \tag{5}
$$
The right side at cut $i$ uses the history and $n_i,n_{i+1}$ alone, not the value of another decoded lift. For the product it reads $U_i\equiv-W_{i-1}\pmod{n_{i-1}^2}$. For the LCM it is vacuous on arrival from a plateau.

**Proof.** If cleared, $0<b_i<1$ eventually, so $U_i=F_i r_i$ and (2) gives the congruence. Conversely the congruences say $m_i\mid h_i$. Overlap of the windows gives the signed identity
$$
 h_i=F_{i+1}/n_{i+2}^2-m_i e_i+e_{i+1}>-m_i.                            \tag{6}
$$
Thus all late $h_i\ge0$. Since $v_i=b_i-e_i$ is bounded, telescoping (2) gives
$v_i=\sum_{j\ge i}h_jF_i/F_{j+1}\ge0$ there. Consequently
$0\le h_i\le m_i v_i\le m_i b_i<m_i$ eventually, so every late $h_i=0$. This proves (5), including $m_i=1$. Symmetric rounding does not supply this one-sided argument. The proof uses only scale divisibility, prefix clearing, $F_i\to\infty$ and vanishing two-term truncation error; it also works for other positive series with those properties and integral $c_i$.

**[OPEN]** The two directions are now explicit: find one infinite strict-cell word obeying (5) eventually for one fixed scale, or force infinitely many failures on each word for each $D$. Choosing a new $D$ with the horizon does neither.

### A3. An obstruction across variable blocks of true lifts · [PROVED — PAPER]

Use the LCM row. Let $i_0<i_1<\cdots$ have gaps in $\{1,2,3,4\}$. If $x$ is rational of reduced denominator $q$, then for positive coprime integers $d,m$ with **$d>1$ or $m$ even**,
$$
 \boxed{\displaystyle
 \limsup_{k\to\infty}|d Z_{i_{k+1}}-m Z_{i_k}|\ \ge\ 1/q .}            \tag{7}
$$
Here $D$ is arbitrary. If $M_i^2$ eventually clears $x$, replace $1/q$ by 1. These are absolute, not relative, gaps. There is also a variable-ratio version: the same conclusion for bounded positive integer coefficients $d_k,m_k$ if
$\sum_{k<K}(v_2(m_k)-v_2(d_k))\to+\infty$.

**Proof.** Take $V_i=q M_i^2r_i\in\mathbb Z_{>0}$, using 1 instead of $q$ throughout on the cleared tail when applicable. For $i<j$ in one block put $R=M_j/M_i$, $L=\operatorname{lcm}(n_i,\ldots,n_{j-1})$. Then
$$
 R^2V_i-V_j=q(M_j/L)^2 S,\qquad S=\sum_{i\le a<j}(L/n_a)^2 .            \tag{8}
$$
At least one summand base is odd. For at most four squares, the number of odd bases is 1, 2, 3 or 4. Odd counts give odd sum, two give 2 modulo 4, four give 4 modulo 8. Hence $v_2(S)\le2$. This is an exact comparison of two lifted endpoints, not just a divisibility of the last denominator.

One cannot have $v_2(V_{i_k})\to\infty$. Otherwise (8) forces $v_2(M_j/L)\to\infty$. For all late blocks $v_2(M_j)>v_2(L)$, hence $v_2(M_j)=v_2(M_i)$ by the LCM update. The order stabilizes and bounds $v_2(M_j/L)$, a contradiction. More generally, at a prime $p$ this proof works whenever the primitive block norms have bounded $p$-order. For one term this holds at all primes; for at most two at $p\equiv3\bmod4$ a zero of the primitive norm would give a square root of $-1$, impossible by raising to $(p-1)/2$.

If the limsup in (7) were smaller, (3) would give $|d V_j-m V_i|<1$ eventually. Thus equality holds with zero on the right. For $d>1$, iteration would force every power of $d$ to divide a fixed positive $V_i$. For $d=1$ and even $m$ this forces the excluded divergence of the dyadic orders. The variable case follows by adding orders. This proves the obstruction without a ceiling-growth model. In particular it forbids an eventual exact doubling pattern even with arbitrary LCM plateaus and changing square classes.

**Boundary of the norm argument.** Five terms allow $v_2(S)$ arbitrarily large even in greedy words. For $s\ge3$ take an odd $z$ with $z^2\equiv-7\bmod 2^s$; start at 1 modulo 8 and toggle $2^{k-1}$ at precision $2^k$ to lift one bit. Take roots congruent respectively to $2z^{-1},2,2,2,1$ modulo $2^{s+1}$, using an odd inverse modulo $2^s$. Choose the first at least 8 and each subsequent root at least the previous square. The suffix after $n$ is at most $1/(n^4-1)<\Delta(n)$, so the finite sum is greedy. Here $L=2l$ with $l$ odd, and $S/l^2\equiv z^2+3+4\equiv0\bmod 2^s$ in odd-denominator arithmetic. This defeats the uniform norm bound, not necessarily (7) for longer blocks.

## 4. Direction B · What LCM normalization saves

### B1. Heights and exact thresholds for distance tests · [PROVED — PAPER]

Write $g_i=\gcd(M_i,n_i)$. Then
$$
 M_i=D P_i/\prod_{j<i}g_j,\qquad W'_i/W_i=D/(\prod_{j<i}g_j)^2 .
$$
The LCM starts **larger** for $D>1$. The exact saving comes from repeated layers, including seed overlap, not from primality alone. For example, at a prime not dividing $D$ the exponents in $W'_i,W_i$ are twice the maximum and twice the sum. The smaller scale reduces the discarded tail but can lose clearance at fixed $D$. A prime occurring to order one twice and nowhere higher supplies fourth order to the product and only second order to the LCM. For rationality with existential $D$ this difference is harmless.

For any of the following weights $a_i$, the error when replacing the true tail by two terms in the scaled distance is bounded by $a_i b_i$, and the latter is the **exact scaled distance** eventually on a cleared orbit. Indeed $0<b_i<1/2$ eventually. In the table $a_ib_i=(1+o(1))R_i^2$ since $n_{i+2}^2 r_{i+2}\to1$.

|Scale|Weight $a_i$|$R_i$|
|---|---|---|
|Product|$n_i^2=m_i$|$\sqrt D\,P_i n_i/n_{i+2}$|
|LCM, old weight|$n_i^2$|$M_i n_i/n_{i+2}$|
|LCM, intrinsic weight|$t_i^2=m_i$|$M_{i+1}/n_{i+2}$|

Thus vanishing scaled truncation is **equivalent** to $R_i\to0$; a limsup strictly below 1 is equivalent for the truncation to $\limsup R_i<1$. For $R_i\to0$ the symmetric two-root test $\limsup a_i\operatorname{dist}(Z_i,\mathbb Z)<1$ is equivalent to clearance: use the backward argument of A1 with $m_i\le a_i$. More generally if $\limsup a_i b_i=c<1/2$, the symmetric test with threshold $1-c$ is equivalent, by the triangle inequality and the same argument. No claim of necessity of $R_i\to0$ for all possible decoders is intended.

There is a sharper **one-sided** result. For intrinsic $a_i=m_i$, if $m_i b_i<1$ eventually, then
$$
 \exists N:\ F_Nx\in\mathbb Z
 \quad\Longleftrightarrow\quad m_i e_i<1\quad\text{eventually}.           \tag{9}
$$
Indeed (6) gives $h_i>-1$, hence $h_i\ge0$; the telescoping argument now gives $h_i\le m_i b_i<1$. Conversely $e_i=b_i$ after clearance. On cleared words the tail condition is also necessary for this particular strict inequality. In the LCM case it is exactly
$$
                  M_{i+1}< n_{i+2}\quad\text{eventually},                \tag{10}
$$
with no uniform margin required. This follows from the two strict cell edges and integrality of $M_{i+1}$. For the old LCM weight the same result holds with $M_i n_i<n_{i+2}$: the stronger weight dominates $m_i$ in the sufficiency argument. For nonsquare $F_{i+1}$, $F_{i+1}\le(n_{i+2}-1)^2$ suffices and $F_{i+1}\ge n_{i+2}^2$ fails; the intervening strip requires comparison with $1/r_{i+2}$, not just $n_{i+2}^2$. See B4. Outside these regimes use (5), not a distance inference whose error exceeds its threshold.

**Size of the regimes.** If $L_{i+1}/L_i\to g>1$, then $\log P_i/L_i\to1/(g-1)$ by backwards geometric summation (the tail is dominated using (1)). For the product, $g>(1+\sqrt5)/2$ suffices for vanishing and $g<(1+\sqrt5)/2$ forces divergence of the scaled truncation, by comparing $1+1/(g-1)$ with $g^2$. At equality the actual ratios decide. For the intrinsic LCM use $\log M_{i+1}/L_{i+1}$ versus $L_{i+2}/L_{i+1}$; a uniform positive gap in the latter's favor suffices. For clarity, a plateau is $t_i=1$, exactly $n_i\mid M_i$. A plateau at $i$ automatically has $M_{i+1}=M_i\le n_i^{2+o(1)}\ll n_{i+2}$ eventually. There are **no three successive late plateaus**: that would give $M_i\ge n_{i+2}$. In fact for two, both $n_i,n_{i+1}\mid M_i$ imply $\gcd(n_i,n_{i+1})\ge n_i n_{i+1}/M_i\ge n_i^{1/2-o(1)}$. No exclusion of two is used.

**A genuine boundary example.** Let $n_i=2^{a_i}$, $a_0=4$, $a_{i+1}=\lceil3a_i/2\rceil$. The word is ordinary since $1/(n_{i+1}-1)^2<\Delta(n_i)$ for $n_i\ge16$ (use $n_{i+1}\ge n_i^{3/2}$ and $\Delta(n)>2/n^3$), then take limits of finite tails. With $D=1$, $M_i=n_{i-1}$ for $i\ge1$. The product scaled truncation diverges but both LCM versions vanish. Nevertheless $M_i^2r_i\to0$ through positive values, impossible for a rational of fixed denominator. Here
$t_i^2\operatorname{dist}(Z_i,\mathbb Z)=1+n_i^2/n_{i+1}^2\to1$ eventually, and the three-root intrinsic statistic also tends to 1. Thus the strict limsup threshold cannot be relaxed to $\le1$. Saving height is not itself a rationality certificate.

### B2. A one-root decoder from ranked historical orders · [PROVED — PAPER]

At each prime take the largest, second and third orders of the past roots, each floored from below by $v_p(D)$ (pad missing orders with zero). Their products of prime powers are $M_i,H_i,J_i$ respectively. Thus $J_i\mid H_i\mid M_i$, all are nondecreasing in divisibility, and
$$
 H_{i+1}=\operatorname{lcm}(H_i,\gcd(M_i,n_i)),\quad
 J_{i+1}=\operatorname{lcm}(J_i,\gcd(H_i,n_i))\mid H_i .
$$
Define
$$
 E_i=M_i/H_i,\qquad K_i=D^2 P_i/(M_i H_i).
$$
Here $E_i$ is exactly the R10-X A1 exposure with competitor $D$ (take $D=B_0$ for the original notation). The formula for $K_i$ removes the two highest orders from the multiset containing **two** copies of $D$ and all past roots. Hence it is a positive integer increasing in divisibility. In particular
$$
 H_i^2 E_i K_i=D^2 P_i,\qquad t_i\mid E_{i+1},\qquad
 H_i^2\Delta(n_i)\ll_D 2^i/n_i=o(1).                                   \tag{11}
$$

**Exact coupling.** For $G=H_i$ or $J_i$, the translated current cell $I_i=s_i+(n_i^{-2},(n_i-1)^{-2})$ meets $G^{-2}\mathbb Z$ exactly when there is an integer $U$ with
$$
 M_i^2/n_i^2<U<M_i^2/(n_i-1)^2,\qquad
 U\equiv-\sum_{j<i}(M_i/n_j)^2\pmod{(M_i/G)^2}.                           \tag{12}
$$
This is multiplication by $M_i^2$. Modulo each prime power in (12), terms of root order at most $v_p(G)$ vanish. Thus only one leader per prime is needed for $H$, at most two for $J$; all powers, not just the primes, matter. The scale itself still uses the whole history. By (11) either test has at most one lift eventually. A direct implementation takes the first grid point **strictly above** the lower endpoint and compares with the upper endpoint.

If $x$ has denominator dividing $D^2$, its true $U_i=M_i^2r_i$ passes both. At an exposed prime with highest order $e$ and runner-up $f<e$, $U_i$ is the negative of a unit square modulo $p^{2(e-f)}$. For $r_i=A_i/B_i$ reduced we get $v_p(B_i)=2e$, in particular $E_i^2\mid B_i$. Write $A_i=S a^2$, $B_i=T b^2$ with $S,T$ squarefree, $C_i=ST$. Since $B_i\mid M_i^2$, $Tb\mid M_i$ and
$$
 U_i=C_i\big(a M_i/(Tb)\big)^2,\qquad A_i T\le U_i .
$$
Dividing the exposed residue by the squared unit and combining by CRT yields $-C_i\equiv\square\bmod E_i^2$ with a unit witness, also at 2. Conversely a square class alone does not specify the particular negative square in (12), much less its real lift.

**Adaptive test.** In applying (12) at $i\ge1$, also clip the translated cell to the preceding one:
$$
 x_i=s_i+U/M_i^2<s_i+\Delta(n_{i-1}).                                    \tag{13}
$$
The preceding lower edge is automatic. This guard costs no future root; the whole current cell need not fit just because the true tail does. Let
$$
 \rho_i=H_i^2\Delta(n_{i-1}),\quad
 \eta_i=1-\{H_i^2s_i\}\in(0,1],\qquad
 \text{crowded arrival: }\ \rho_i>1+\eta_i .
$$
Here $\{\cdot\}$ denotes fractional part. The offset is available from the same one-leader residue in (12), since $H_i^2s_i=\sum_{j<i}(M_i/n_j)^2/E_i^2$. The grid points of the **preceding** cell in units of $H_i^{-2}$ relative to $s_i$ are exactly $\eta_i+l<\rho_i$, $l=0,1,\ldots$. Thus crowding means at least two points, not just a large upper bound for their number. If $E_i=1$, the threshold is exactly 2.

Use $G_i=H_i$ unless crowded, $G_i=J_i$ if crowded, and $G_0=H_0$. Then
$$
 \boxed{\quad x\in\mathbb Q
 \quad\Longleftrightarrow\quad
 \exists D\ge1:\ \text{(12)–(13) with }G_i\text{ pass at every sufficiently late cut}.\quad}       \tag{14}
$$
For fixed $D$, passing is equivalent to $G_i^2x$ being integral at every sufficiently late cut, not just to eventual $M_i^2$-clearance.

**Proof.** Let $x_i$ be the grid point supplied at cut $i$. Both $x_{i-1}$ and $x_i$ lie in $(s_i,s_i+\Delta(n_{i-1}))$ by (13) and the previous cell. On a noncrowded arrival both are on the $H_i^{-2}$ grid because $G_{i-1}\mid H_i$. There is at most one such point. On a crowded arrival both are on the $H_{i-1}^{-2}$ grid because $J_i\mid H_{i-1}$. Now (11) at $i-1$ gives uniqueness eventually. Hence all late points coincide. They converge to $x$ by shrinking cell width. The converse at fixed $D$ uses $x_i=x$, and a rational $x$ may take $D$ equal to its denominator. This proves (14).

**If only one leader is retained.** Suppose the clipped $H_i$ tests pass eventually. With their unique points $y_i$, write
$$
 k_i=H_i^2(y_i-y_{i-1})\in\mathbb Z,\qquad
 h_{i-1}=E_i^2 k_i,\qquad
 |k_i|\le\lceil\rho_i-\eta_i\rceil-1 .                                  \tag{15}
$$
Indeed both points are in the grid list just computed and (2) applies with $U_i=M_i^2(y_i-s_i)$. In particular all changes occur at crowded arrivals. For any sufficiently late $b$,
$x=y_b+\sum_{i>b}k_i/H_i^2$, absolutely by the preceding cell widths. Infinitely many changes force irrationality: if $x$ had denominator $q$, any $y_i\ne x$ would be at least $1/(qH_i^2)$ away, impossible eventually by (11). Conversely eventual constancy gives rationality. Thus the exact integer left by the one-leader approximation is identified, not assigned freely.

### B3. A structural dichotomy and the frequency of exceptions · [PROVED — PAPER]

For each fixed $D$ and each infinite ordinary real word, either there are finitely many crowded arrivals, or there are infinitely many, eventually spaced at least three apart, at which
$$
 E_i K_i\ll_D 2^i,\quad t_{i-1}\le E_i,\qquad
 n_{i-1}^{3/2}/2 < H_i\le M_i\ll_D 2^i n_{i-1}^{3/2}.                    \tag{16}
$$
For a rational with denominator dividing $D^2$ also
$$
 n_i\le M_i,\qquad A_i T_i\le U_i\ll_D 4^i
 \quad\text{at those arrivals}.                                       \tag{17}
$$
In the first branch (14) uses just one leader per prime eventually. The second requires near pairing of *all layers*, not just low exposed mass: $K_i$ charges every layer beyond the first two occurrences. This distinguishes histories that a bound on $E_i$ alone does not specify. It is an exhaustive distinction, not an assertion that either branch contains a rational example.

**Proof.** Crowding implies $H_i^2>1/\Delta(n_{i-1})>n_{i-1}^3/4$. By (1), $D^2P_i\ll_D 2^i n_{i-1}^3$; apply (11) and $M_i H_i\le D^2P_i$. Integrality and $1\le U_i<M_i^2\Delta(n_{i-1})$ give (17) and $n_i-1<M_i$.

For crowded $a<b$ the last root satisfies
$$
 n_{b-1}\ \mid\ E_a E_b K_b\prod_{a\le j<b-1} n_j.                       \tag{18}
$$
To see this, count slots $(p,l)$, one for each occurrence of a factor divisible by $p^l$, counting $D$ twice. A slot of the last root occurring on an intervening root is paid there. Otherwise, if it had zero, one, or at least two earlier occurrences at $a$, charge it respectively to $E_b,E_a,K_b$. At each prime the paid slot count is bounded by the order in the displayed product. If $b=a+1$ the right side is at most exponential in $b$, impossible by (1). If $b=a+2$, it is at most exponential times $n_a$, whereas $n_{a+1}/n_a>\sqrt{n_a}/2$. This proves the separation. In particular the exceptional upper density is at most $1/3$. Section B5 attains it on real words.

### B4. A plateau with a wrong historical lift · [EXACT COMPUTATION]

Take $D=21$, roots $13,34,221,3509$, and
$$
 x_*=\frac1{147},\qquad y_*=\frac{20932}{3076983}.
$$
The first three roots are greedy for both points; the fourth is 3509 for $y_*$. The finite comparisons and the following equalities use rational arithmetic:

|Cut $i$|$M_i$|$H_i$|$J_i$|$E_i$|One-leader point|$M_i^2(y_i-s_i)$|
|---|---:|---:|---:|---:|---|---:|
|2|9282|21|21|442|$x_*$|1767|
|3|9282|4641|21|2|$y_*$|7|

Here $t_2=1$, $c_2=42^2$, $\rho_3=194481/48400>2$. The earlier point predicts $1767-1764=3$, not 7. The jump is $4=E_3^2$, with $k_3=1$; $J_3=21$ rejects the later point and there is no other point on that coarser grid. In contrast the two-root ceiling at cut 2 gives **1771**, not 1767.

**[PROVED — PAPER]** These are real cells: append $3509^2,3509^4,\ldots$ after the displayed four roots. The entire contribution from 3509 on is at most $1/(3509^2-1)$, which fits all earlier strict upper endpoints; subsequent cells follow by the same bound. This refutes automatic adjacent equality from two individual one-leader passes. It does not decide whether eventual one-leader passes alone force rationality.

**[EXACT COMPUTATION]** The same $x_*$ gives the nonsquare strip example in B1. For **product** $D=147$ its fourth root is 5359 and
$$
 r_3=1/28718508,\qquad
 5358^2< W_2=147\cdot13^2\cdot34^2=28718508<5359^2,\qquad W_2r_3=1 .
$$
Thus the scaled omitted tail at $i=1$ equals 1, despite $5359>\sqrt{W_2}$. No infinite rational continuation of either displayed rational is being assumed.

### B5. The spacing bound is attained; exclusion of tuned paired returns · [PROVED — PAPER]

**Theorem.** Fix $D$ and consider genuine infinite words with $E_j K_j$ bounded at every sufficiently late boundary $j=j_0+3k$. No restriction on prime residue classes is needed. Suppose for some fixed $2^{-1/2}<\kappa<1$ and $\epsilon>0$, at every late step, including between triples,
$$
 n_{i+1}=\kappa n_i^{3/2}(1+O(n_i^{-\epsilon})).                         \tag{19}
$$
Then the sum is irrational. Moreover such ordinary words exist for every such $\kappa$, and their late boundaries are crowded. The boundedness here is stronger than (16); the theorem does not cover all recurrent crowded arrivals.

**Why the triples are forced.** Since $K_i$ increases in divisibility, it stabilizes. Each fixed prime occurs in only finitely many roots, since after two occurrences every further one increases its order in $K$. Let $C$ bound $E_j K_j$ at the stated boundaries. Discard a finite prefix ending at a boundary so that no prime $\le C$ or dividing $D$ occurs again. At each subsequent boundary, every layer of a larger prime outside $D$ that has appeared has multiplicity exactly two: multiplicity one contributes to $E_j$, multiplicity at least three to $K_j$. Thus a prime carried on a new triple must be absent from the entire earlier history, and occur on exactly two roots of this triple to equal order. Grouping by the pair gives
$$
 (n_j,n_{j+1},n_{j+2})=(ab,ac,bc)
$$
with $a,b,c$ pairwise coprime and coprime across triples. Conversely such a fresh tail leaves $E_j,K_j$ constant at its boundaries.

**Proof of exclusion.** At triple boundaries $M_j^2=D^2 P_j E_j/K_j$ is now a fixed multiple of $P_j$. Set $Y_j=M_j^2/n_j^2$. Multiplying the three ratios $n_i^3/n_{i+1}^2$ gives
$$
 Y_{j+3}/Y_j=\lambda(1+O(n_j^{-\epsilon})),\qquad \lambda=\kappa^{-6}\in(1,8).
$$
Thus $Y_j$ grows at most exponentially in $j$ and tends to infinity. Also $\rho_j=H_j^2\Delta(n_{j-1})\sim2\kappa^2Y_j/E_j^2$ at the arrivals, giving crowding and hence sharpness by B3.

If $x$ has denominator $q$, put $V_j=q M_j^2r_j$ as in A3. The cell edges give $V_j=qY_j(1+O(1/n_j))$. With $\delta=\min(1,\epsilon)$,
$V_{j+3}-\lambda V_j=O(V_j n_j^{-\delta})$.
Consequently the integer $V_jV_{j+6}-V_{j+3}^2$ tends to zero by (1) and the exponential bound. All late ratios are therefore equal to their limit $\lambda$. Iteration forces $\lambda$ to be an integer, and A3 excludes even values.

For $m=\lambda\in\{3,5,7\}$ put $R=abc$. Equation (8) becomes
$$
                  (R^2-m)V_j=q M_j^2(a^2+b^2+c^2).
$$
All late $a,b,c$ are units at 2 and 5. If $m=5$, $v_5(V_j)$ tends to infinity, while $v_5(M_j)$ stabilizes. The sum of three nonzero squares modulo 5 is a sum of three signs, never zero. The two sides thus have incompatible orders. For $m=3,7$ the order of $R^2-m$ at 2 is one and $(R^2-m)/2\equiv(1-m)/2\bmod4$. The right side has order $v_2(q)+2v_2(M_j)$, constant, since the sum is odd. Thus $v_2(V_j)=v_2(q)+2v_2(M_j)-1$ (impossible if negative). Removing the powers of 2 and reducing modulo 4 fixes the odd part of $V_j$ in a single residue class: the left coefficient is $(1-m)/2\bmod4$, the right side three times the odd part of $q$ modulo 4. But $V_{j+3}=m V_j$ changes that unit class. This proves the exclusion.

**Existence of the real words.** Take $D=1$, $j_0=0$. For a large target $T$ for the first root, take $a,b,c$ just above
$$
 \kappa^{-3/4}T^{1/8},\qquad
 \kappa^{3/4}T^{7/8},\qquad
 \kappa^{7/4}T^{11/8},
$$
respectively, in intervals of length $T^{1/16}$, each $1\bmod16$ and coprime to the product $B$ of factors already selected. Start a new triple with $T=\kappa n_{j+2}^{3/2}$. These choices give relative errors $O(T^{-1/16})$ in the factors, hence (19) with, for instance, $\epsilon=1/50$, since the largest root here is of order $T^{9/4}$. The targets grow as constant multiples of $T^{27/8}$, so $B\le T^{O(1)}$ by backwards geometric summation, including choices inside the current triple. Inclusion-exclusion on the odd primes dividing $B$ gives at least
$$
 \frac{T^{1/16}}{16}\prod_{p\mid B}(1-1/p)-O(2^{\omega(B)})
$$
choices at each selection. Since $\omega(B)=O(\log T/\log\log T)$ by the factorial lower bound on a product of distinct primes, this is positive for large $T$ (bound the product below by $2^{-\omega(B)}$). Finally $(n_{i+1}-1)^{-2}<\Delta(n_i)$ uniformly from a large start by $\kappa^{-2}<2$. Backwards induction on partial sums followed by a limit gives strict cells, using this strict bound at the next root. This completes the construction. It is not asserted to pass (12) at all cuts.

### B6. Bounded gaps without bounded exposure · [PROVED — PAPER]

There is a weaker exclusion on a larger class. Assume (19), and suppose the crowded arrivals for some fixed $D$ are infinite with eventually bounded gaps. **If the total is rational**, put $\alpha=\kappa^{-2}\in(1,2)$. For every recurring gap $d$ one must have
$$
                              \alpha^d\in\mathbb Z.                       \tag{20}
$$
In particular two coprime recurring gaps are impossible: Bézout gives rational $\alpha$, and a rational with an integral positive power is integral. For eventual gap three this leaves only $\alpha^3\in\{2,3,4,5,6,7\}$ before using B5's additional boundedness. Unlike B5, this statement uses the full exponential allowance in (16). It also applies to any sequence of cuts with bounded gaps and $E_i K_i\le C^i$ for some fixed $C$.

**Proof.** At these cuts use the intermediate scale $P_i$, not its square. With $q$ the denominator of the total define
$$
 T(i)=qP_i r_i=\frac{K_i}{D^2 E_i}\,V_i,\qquad V_i=qM_i^2r_i\in\mathbb Z_{>0}.
$$
By (1) and the cell edges, $T(i)\ll q2^i$; its reduced denominator divides $D^2 E_i$. Thus both numerator and denominator are at most exponential in $i$ at the selected cuts. For consecutive selected indices $i<j$, $d=j-i\le B$, the same telescoping as in B5 gives
$$
 T(j)/T(i)=\alpha^d(1+O(n_i^{-\delta})),\qquad \delta=\min(1,\epsilon).
$$
Let $L=\operatorname{lcm}(1,\ldots,B)$. The rational $(T(j)/T(i))^{L/d}$ differs from $\alpha^L$ by $O(n_i^{-\delta})$. Its denominator and that of the next such rational are at most $\exp(O_B(i))$ with fixed word parameters. Distinct values would be separated by at least $\exp(-O_B(i))$, contradicting (1). Hence all these powers are eventually equal to their limit. Positivity gives $T(j)=\alpha^d T(i)$ exactly for every late link, and $\alpha^L$ is rational.

Suppose $p$ divides the reduced denominator of $\alpha^L$. The orders of $T(i)$ then decrease strictly at every late link, by taking orders after raising its ratio to $L/d$. Eventually both orders are negative. Put $b=v_p(P_i)$, $u=v_p(P_j/P_i)$, and $e=\max_{i\le a<j}v_p(n_a)$. From the exact historical subtraction
$$
 T(j)=(P_j/P_i)T(i)-qP_j\sum_{i\le a<j} n_a^{-2},
$$
the second term must have the new, negative order, since the first has order at least $v_p(T(i))$. Its order is at least $v_p(q)+b+u-2e$. Hence $2e>b+u$, so $e>b$ since $u\ge e$. Thus the order of $P_i$ more than doubles on each link once positive. After two further links the two new maxima are higher than this link's maximum. The earlier maximum's whole order $e$ is then charged to $K$ at the resulting cut by the two-largest-orders description. This contradicts $\log K_i=O(i)$ because the index grows at most linearly in the number of links. Therefore $\alpha^L$ is integral. Each late $\alpha^d$ is rational with an integral positive power, proving (20).

**[OPEN]** The argument does not establish either bounded gaps or the uniform accuracy in (19) from rationality. Also (20) does not rule out an integral rate absorbed by repeatedly occurring prime powers. This is a restriction on compatible historical lifts, not an extra growth assumption in (5) or (14).

## 5. Direction C · Counting audit and the height barrier

### C1. Apples-to-apples comparison · [PROVED — PAPER]

Archive base: `$HOME/.gemini/antigravity/scratch/math-sprint-20261215/sync-erdos282-square-greedy-notes/updates/`. Below, **19** means `2026-12-19/main-r1-r3/` and **20** means `2026-12-20/synthesis-wave/` under that base. The main comparisons are **19** `R2_GLOBAL.md` and `STATUS_R2.md`, and the revised [R10-X §§C1–C3](../../round10/r10-X/report.md), checked against [R10-RT-X](../../round10/r10-redteam/report_X.md). The revision to R10 B5 is not a change to its counting theorem.

Use $N$ for the last **root**, not its square; $N=\infty$ on nontermination and $N=0$ for zero or an empty suffix after removing 1. Giving the singleton input 1 last root 1 instead changes none of these cutoffs. Put $Y=Q$ and $\beta=x$ **in the comparison only**, so that $X=Y^\beta=Q^x$; $q$ is the individual reduced denominator. The population in any fixed nondegenerate interval here is of order $Q^2$: the raw count is its length times $Q^2/2+O(Q)$, and deleting common factors costs at most a fraction $\sum_{k\ge2}k^{-2}<1$ of the main term plus $O(Q\log Q)$, by counting pairs divisible by $k$.

|Source and population|Entry height and final root|Bound for distinct reduced inputs|Length and applicability|
|---|---|---|---|
|R2 global (1), both full windows $\mathcal I$|All $q\le Q$; each fixed $0<x<9/4$, $N\le Q^x$|$\le Q^{2-\delta+o(1)}$, $\delta=\min(1/100,(9/4-x)/3)$; e.g. $1.99+o(1)$ in the exponent through $x=2.22$|All lengths; the cap implies a short ordinary suffix, not a fixed length. Restriction to any smaller interval is valid.|
|R2 global (5), same population|$q\le Q$, $N\le Q^{9/4+h}$ uniformly for $0\le h\le1/100$|$\ll Q^2(h+e_Q)$, $e_Q=(\log\log\log Q)/\log\log Q$|All lengths. Zero density at equality and for **every** moving $9/4+o(1)$; no fixed power saving at the endpoint from this estimate, no zero-density assertion for fixed positive $h$.|
|R10-X (20), any fixed positive-length $I\subset(0,1/49)$|All $q\le Y$; each fixed $0<\beta<3/2$, $N\le X=Y^\beta$|$\le Y^{1+2\beta/3+o(1)}$; saving $1-2\beta/3$|All lengths, ordinary from the start. No saving from this formula at $3/2$. The auxiliary weighted bound has no entry cap, **still** $N\le X$.|
|R11-X (5), (7), (14)|One actual infinite ordinary word at a time; existential fixed $D$ for rationality, any fixed $D$ in (7)|Exact compatibility and a nonresonance exclusion; **no new counting exponent**|No finite horizon or last-root cap for these infinite-word statements. They do not count the union of all terminating inputs.|

On the common small interval the R10 saving exceeds **the displayed R2 (1) saving** for $0<\beta<297/200$, equals it at $297/200$, and is smaller thereafter. This comparison is not to the best envelope of all archived bounds. In particular **19** `GLOBAL.md` also states saving $(2-x)/2$ for $0<x<2$, larger than $1-2x/3$ on the common range. R10's distinctive part here is its shifted weighted estimate, not a new global height record.

### C2. Proof audit of the two main bounds · [PROVED — PAPER]

The following derivations reconstruct the compared estimates, not new claims of authorship. All subpower errors below concern fixed polynomial height ranges.

**R10.** Let $f(q)=\prod p^{\lfloor v_p(q)/2\rfloor}$. For a rational shift $r$ of denominator $S\le X^K$ with fixed $K$, the sum of $1/f(\operatorname{den}(r+l^{-2}+N^{-2}))$ over $l<N\le X$ is $X^{o(1)}$ as an upper bound. In fact write $l=da,N=db$, $(a,b)=1$. The pair denominator is $(dab)^2/c$ with $c=\gcd(d^2,a^2+b^2)$ since the norm is prime to $ab$. Its floor square part is $abh$, $h=d/\prod p^{\lceil v_p(c)/2\rceil}$. Outside $S$ these denominator orders survive the shift. Removing the primes of $S$ from variables by a superscript $\circ$, the weight is therefore at most $1/(a^\circ b^\circ h^\circ)$. For fixed $a,b$ specify $c$ as a divisor of their norm; $h$ then recovers $d$. This costs at most
$$
 \max_{v\le2X^2}\tau(v)\left(\sum_{u\le X}1/u^\circ\right)^3=X^{o(1)} .
$$
Indeed for fixed $\epsilon>0$ the count of $S$-supported integers up to $X$ is at most $X^\epsilon(1-2^{-\epsilon})^{-\omega(S)}$ by summing inverse $\epsilon$ powers. The remaining harmonic sum costs $1+\log X$. The elementary divisor bound follows from $j+1\le p^{\epsilon j}$ for all large primes and a fixed constant per smaller prime; let $\epsilon$ decrease.

By (1) the root $j$ places before $N$ is at most $4X^{(2/3)^j}$. Leaving the last two free gives at most $X^{4/3+o(1)}$ prefixes since $\sum_{j\ge2}(2/3)^j=4/3$ and there are $O(\log\log X)$ lengths. Shift denominators divide the squared prefix product and are $\le X^{8/3+o(1)}$. Apply the pair estimate once per prefix; singletons contribute a harmonic sum. Thus the total weight even without an entry cap is $\le X^{4/3+o(1)}$. For $q\le Y$, splitting at $f(q)=Z$ costs $ZX^{4/3+o(1)}+O(Y^2/Z)$, the latter by summing multiples of squares $d^2$ for $d>Z$. Take $Z=Y^{1-2\beta/3}$. This proves the R10 row and explains its endpoint.

**R2 fixed range: reduction.** Remove the optional 1 and the initial part before the first skipped-root jump to some $n\ge5$ with $n-1$ unused. If there is no such jump remove the entire word. The removed part consists of choices among the bounded roots and a consecutive range through its maximum $K$ (all of $4,\ldots,K$ when $K\ge4$). The suffix is ordinary; backwards growth as in (1) gives length $O(1+\log\log Q)$ and product $Q^{O(1)}$ for $N\le Q^3$. Here growth starts at least at 5, with $L-\log4>0$. For large $K$, primes in $(K/2,K]$ occur once in the removed part, so must divide either $q$ or the suffix product by unique least valuation. Their log sum is $\gg K$, whence $K=O(\log Q)$ including the empty-suffix case.

For completeness, $\theta(t)=\sum_{p\le t}\log p\le t\log4+O(\log^2(2t))$ by bounding the product of primes in successive halving intervals using $\binom{2m}{m}\le4^m$ (rounding adds $O(\log t)$ per interval). Conversely $\binom{2m}{m}\ge4^m/(2m+1)$. Primes in $(2m/3,m]$ do not contribute for large $m$; prime powers beyond first powers cost $O(\sqrt m\log m)$ because each floor difference in a factorial valuation is at most one. Subtracting $\theta(2m/3)$ gives $\theta(2m)-\theta(m)\gg m$, enough with $m=\lfloor K/2\rfloor$. Also $\pi(t)\ll t/\log t$ follows by separating primes below $\sqrt t$.

Use reverse suffix indices $0,1,2,\ldots$ and let $a,b,c$ be the base-$Q$ logs of its last, penultimate and third-last roots, padding absent entries by size one and contribution zero. Here $W$ is the product before those three **within the suffix**, and $P=\log_Q W$. Work in dyadic boxes, allowing $O(e_Q)$ errors in all exponents. Backwards growth gives
$$
 b\le2a/3+o(1),\quad c\le 2b/3+o(1),\quad P\le2c+o(1).
$$
The growth errors are $O((1+\log\log Q)/\log Q)$. Divisors, integers up to polynomial height supported on primes of a fixed polynomial-size integer together with primes $\le O(\log Q)$, and splits of a specified product among the earlier roots each cost $Q^{O(e_Q)}$. Indeed the support has $O(\log Q/\log\log Q)$ members by the factorial and prime bounds; distribute $O(\log Q)$ total exponents by stars and bars for the support claim. For splitting, primes $\le\sqrt{\log Q}$ cost $O(\sqrt{\log Q}(\log\log Q)^2)$ bits by exponent lists. The remaining $O(\log Q/\log\log Q)$ occurrences each have $O(\log\log Q)$ positions. Choices of lengths, initial parts and the finitely many boxes below fit the same error.

**R2 spacing and recovery.** We show the saving $\delta$ with error $O(e_Q)$ whenever $0<\delta\le1/100$, $c\le1-\delta$ and $a+b\le4-18\delta$, allowing the growth errors. Call primes $\le\max(2,K)$ small. Discard $q<Q^{1-\delta}$, $f(q)>Q^\delta$, or small-prime part of $q$ exceeding $Q^\delta$. The cost is $\le Q^{2-\delta+O(e_Q)}$ by respectively counting denominators, summing square multiples, or summing multiples of the possible small parts using the common $K$ bound.

For each earlier word the remaining sum lies in an interval of length $O(Q^{-2c})$. Rational points with denominators divisible by $h$ have spacing at least $h/Q^2$ by cross multiplication. Thus there are $O(1+Q^{2-2c}/h)$ possibilities. There are at most $Q^{P+O(e_Q)}$ earlier words. Discard $P<2c-\delta$ by $h=1$, then $(q,W)>Q^\delta$ by disclosing $h=(q,W)$ as a divisor of $W$. The additive 1 is affordable because $P\le2-2\delta+o(1)$. Discard also small-prime part of $W$ above $Q^\delta$ or its part on repeated primes above $Q^{2\delta}$. Each saves $\delta$ on the earlier-word count before spacing: disclose the small part, or count powerful numbers of size $\asymp H$ by $O(\sqrt H)$ using $u^2v^3$ and summing $v^{-3/2}$. All discards cost the same allowed bound.

Measure prime weights in base-$Q$ logs. The simple primes of $q$ outside $W$ and the small primes have weight $R\ge1-6\delta$ since the repeated-prime part divides $f(q)^3$. The simple primes of $W$ outside $q$ and small primes have weight $T\ge P-4\delta$. Each prime of $T$ must recur among the last three, and each of $R$ must occur at least twice there: a unique maximum root order forces an even positive denominator order. Let $W_j$ denote the weight of $T$ present at late root $j$, $S_j$ the weight exclusive to that late root among the three, and $D_2,D_3$ the weights present at exactly two or three. Then for $A=a+b+c$,
$$
 \sum W_j=T+D_2+2D_3,\quad \sum S_j=T-D_2-D_3,\quad
 A\ge2R+T+D_2+2D_3.
$$

Disclose $f(q)$ at cost $\delta$, the earlier word at cost $P$, and choose one pivot among the three, of log size $v_j$. Disclose the divisors of $W$ corresponding to $W_j,S_j$, with products $L,M$ respectively. Each prime of $M$ has exponent exactly one at the pivot by the unique maximum test. Write that root $My=Lz$. If $M^2$ times the earlier sum is $Z/B$ with $(B,M)=1$, cancellation at $M$ requires $B+Zy^2\equiv0\bmod M^2$. Here $Z$ must be a unit when feasible and $L/M$ is a unit. At each odd prime a unit square has at most two roots modulo its power (factor the difference of squares); CRT costs $Q^{O(e_Q)}$. The pivot therefore costs $(v_j-W_j-2S_j)_+$ in the exponent. An absent pivot costs zero.

The remaining pair costs subpower. Disclose their parts $u,v$ supported on the now known primes of the other roots, small primes and $f(q)$. Every outside prime has denominator order at most 1; if present in either missing root it must have identical maximum exponent $e$ in both missing roots, so these are $Fu,Fv$. At $p^e\parallel F$ one needs $p^{2e-1}\mid u^2+v^2$, hence $F\mid u^2+v^2$, giving only divisor cost. A single missing root has no outside prime. The whole word determines the input without separately specifying $q$.

With $u_j=v_j-W_j-2S_j$ the accounting is
$$
 3P+\sum u_j
 \le A+D_2+12\delta
 \le 2A-P-2+28\delta
 \le 2(a+b)-2+29\delta
 \le 6-7\delta .
$$
Use the cheapest pivot and $P\le2-2\delta+o(1)$ to get $P+\delta+\max(0,\min u_j)\le2-\delta+o(1)$ before the subpower costs. For $N\le Q^x$, $a+b\le5x/3+o(1)$ and $c\le4x/9+o(1)$ give the table's $\delta$. At $x=9/4$ the $1$ in spacing could consume the whole exponent 2; the fixed-range estimate alone gives no endpoint saving.

**R2 moving endpoint.** Let $W(m)$ count all prefixes ending at a suffix root $m$ over all depths. At the first skip there are $O(m)$ possible removed parts. Otherwise the preceding suffix root $k$ satisfies $m^{-2}<\Delta(k)\le 2/(k-1)^3$. Thus
$$
 W(m)\le C_0m+\sum_{k<A(m)}W(k),\qquad A(m)=\lceil(2m^2)^{1/3}\rceil+1,
 \qquad W(m)\ll m^2/(4+\log m).
$$
For the last bound set $f(t)=t^2/(4+\log t)$, $B(t)=t^3/(3(3+\log t))$ for $t\ge1$. Then $f$ increases and $B'\ge f$, so $\sum_{1\le k<A}f(k)\le B(A)$. Since $B(A)\le(2m^2+O(m^{4/3}))/(2\log m+9)$, we have $m+B(A)\le f(m)$ eventually. Induct with a large constant absorbing the finite initial segment. Each prefix cylinder has length $\le\Delta(m)$; spacing and $m\le Q^{2/3}$ absorb the additive 1. Hence the count hitting any suffix root in $[Q^u,Q^v]$, $1/3\le u\le v\le2/3$, is
$$
 \ll Q^2\sum_{Q^u\le m\le Q^v}\frac1{m(4+\log m)}
 \ll Q^2(v-u+1/\log Q).
$$

Take $\delta=C e_Q$ with large fixed $C$, and $0\le h\le1/100$. For $N\le Q^{9/4+h}$, $a+b\le4-18\delta$ eventually. Discard $c\le1-\delta$ by the preceding proof. Otherwise there are $O(Q^{2\delta})$ points per earlier word. With $v$ the log of the fifth root from the end (zero if absent),
$P\le 2/3+8h/27+3v+o(1)$ by backwards growth. For $v<4/9-h-2\delta$ this costs at most $Q^{2-4\delta+O(e_Q)}$ after spacing. Otherwise
$4/9-h-2\delta\le v\le4/9+16h/81+O(1/\log Q)$.
The cylinder bound applies and costs $O(Q^2(h+e_Q))$. The previous errors are absorbed by the choice of $C$. This proves the endpoint row, including moving exponents from below by monotonicity.

### C3. Other archived scopes and the stop decision

**[PROVED — PAPER] Scope comparison.** These are the unconditional statements reported in the named notes, not new proofs or independent audits of their full arguments. Write $I_*=[1/20,1/12]$, disjoint from the R10 interval.

* **19** `REPORT_20261219_R2.md`, `R2_INERT.md`: for each fixed $C$ and every sufficiently large prime $\ell\equiv3\bmod4$, uniformly over eligible $m$ with $q=\ell m\le\ell^C$, $\ell\nmid m$, a power saving against $q$ for $N\le\ell^{641/250}$ in both windows; a **positive proportion** of reduced inputs in $I_*$ exceed $\ell^{301/100}$ or run forever. Both the small-stop and positive-proportion cutoffs are in $\ell$, not necessarily $q$.
* **19** `R2_TILING.md`, `R2_SPLIT.md`, `R2_LAST_MULTIPLE.md` and **20** `BURN_COUNT.md`: for each fixed $x<27/8$, $x>0$, all but $O_x(Q^{1-\delta_x})$ denominators in $[Q,2Q]$ have at least $c_x\varphi(q)$ reduced survivors past $q^x$ in $I_*$. For almost all inert primes the positive-proportion range $x<729/173$ was extended to $x<24057/5600$ with the same type of exception and at least $c_x q$ survivors. These are strict cutoffs, not full-population zero-density claims. Forcing earlier prime factors to recur after the last denominator multiple does not cap their waiting time.
* **19** `R3_CASCADE.md` and **20** `FIRST_CUT.md`, `STATUS_BURN.md`: recurrence chains in one word need not count distinct numerators. At the first remainder below $1/q$ in $I_*$, even with unrestricted continuation, the count at fixed $q$ with denominator part outside $S$ at most $Y$ is $\le q^{1/2+o(1)}Y^{1/4}$ for $1\le Y\le q^2$, for each prescribed prime set $S=S(q)$ fixed before counting numerators $p$ (or a union of $q^{o(1)}$ such counting classes), where each $S$ contains 2 and the primes of $q$ and has uniformly admissible size $o(\log q)$. This is a cut, not the terminal height.
* **20** `COUNTING.md`, `SHARING.md`: finite stops in $I_*$ at **any** last height with outside-$S$ root product at most $q^c$ cost at most $q^{833c/2500+o(1)}$ numerators, improving the $c/3$ coefficient. Here $c\ge0$ is fixed and one takes a union over at most $q^{o(1)}$ prescribed sets containing 2 and all primes of $q$, of maximum size $o(\log\log(\log q))$. Savings for $c<2500/833$ do not sum over unbounded outside cost.
* **20** `STATUS_FINAL5.md`, `BURN_FIBER.md`: the bounded terminal-record count is not an input count. For at least two terms let $H$ be the LCM of the minimal square clearer of $q$ and all roots before the final pair, $D_2$ the product of solitary inert maximum powers outside $q$ there. The distinct-input bound $Y^{2+o(1)}$ over all denominators in $I_*$ assumes $H/D_2\le Y$, not $q\le Y$. Fibers need not be singletons. This $H$ is unrelated to the runner-up in B2.

**[OPEN] STOP.** For fixed entry height the estimates growing with $X$, the outside product or the terminal quotient give no uniform control of the union as those budgets tend to infinity. A positive fraction surviving each fixed range, with changing populations or constants, need not contain one infinite rational orbit. No counting extrapolation or new finite shooting search is used here.


## 6. External scope and priority

The [Formal Conjectures statement and definition](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/282.lean#L29-L107) were checked for the unused-denominator rule, both intervals and the designation of `erdos_282.variants.sq` as a research question. The square variant is distinct from the odd-denominator main declaration. Existence of some representation by distinct squares would not show that the prescribed choices terminate. No theorem about termination is imported from that source.

**[OPEN] Priority.** No exhaustive priority search, independent refereeing or formal proof certification is claimed. A1 uses the product criterion of R10-X A2; B2 retains the actual residue behind R10-X A1. A2's ceiling proof, the short-block implication of (8), the ranked-cell criterion and the exclusions in B5–B6 are results proved here, not claims of external first discovery. The series argument in A2 transfers with its stated scale hypotheses; the norm bound in A3 transfers to blocks of positive reciprocal squares. The exponent budgets and forced triples depend on the square-greedy setting. None establishes a general termination theory.

## 7. Seven-point rigor ledger

|Result|1. Logical strength|2. Domain|3. Infinite quantifier|4. Evidence|5. Remaining gap|6. Bearing on original problem|7. Priority|
|---|---|---|---|---|---|---|---|
|A1|[PROVED — PAPER] equivalence|Product or LCM, fixed $D$|Strict limsup|Backward propagation and cumulative growth|No passing rational word found|Exact target after restart|Product inherited; LCM priority unverified|
|A2, B1|[PROVED — PAPER] equivalence; restricted distance versions|All ordinary words for (5); stated tail regimes for distances|Every late cut, same scale|Ceiling sign and integral residues; exact boundary examples|Symmetric rounding outside the stated regimes not inferred|Removes third root, not history|External priority unverified|
|A3|[PROVED — PAPER] necessary bound|Any rational total, any partition with gaps 1–4|Limsup and dyadic drift|Primitive norm and stabilization|Five-term norm counterexample; unrestricted ratios remain|Excludes sustained lift growth of the specified kind|Independent implication; no external priority claim|
|B2–B4|[PROVED — PAPER] equivalence and dichotomy; [EXACT COMPUTATION] mismatch|Ranked prime powers at fixed $D$|Eventual equality, late spacing at least three|Clipped overlap and slot counting|Infinitely many first-rank changes not ruled out by individual tests|Specifies where a supplementary lift is needed in this proof|Exposure inherited; comparison internal|
|B5|[PROVED — PAPER] irrationality and real attainment|Bounded $E_jK_j$ every third cut and (19)|Whole infinite family|Forced factorization, determinant, orders at 2 and 5, construction|No such regularity forced generally|Excludes tuned, densely paired histories|External priority unverified|
|B6|[PROVED — PAPER] necessary arithmetic condition|Bounded gaps, exponential layer allowance and (19)|Every recurring gap|Intermediate rational heights and order doubling|Integral powers or sparse returns survive|Excludes e.g. coprime recurring gaps in this regime|External priority unverified|
|C|[PROVED — PAPER] historical bounds, not an improvement|Full windows versus fixed small interval|All lengths with last-root cutoff; separate restricted all-height counts|C2 rederives principal rows; C3 audits scope only|No uniform unrestricted union|Survival to a cap is not nontermination|Attributed to archives and R10-X|

## 8. Round 12 decisions and reproduction

* **GO — [OPEN]** For the construction direction, seek a closed induction on strict cells for (5) with **one** scale. For the exclusion direction, try to force failures of the actual signed residue, including in the noncrowded branch; low exposure is not a necessary recurring event.
* **GO — [OPEN]** At recurring crowded cuts use (15), (17) and the exact identity for $T(j)$ in B6. A useful next result would replace (19) by an error bound derived from the true lifts, or handle gaps too long for comparison of consecutive rational heights. The unresolved distinction is between subpower and bounded paired-layer cost.
* **STOP** work on the four satisfied projections in isolation, on treating $t_i=1$ as strict expansion, and on counting unless the new estimate controls unbounded last height without the existing side budgets or proves an exact infinite compatibility result.

**[EXACT COMPUTATION]** From the laboratory root, with assertions enabled:

~~~sh
python3 -B theory-exploration/round11/r11-X/verify_r11_x.py
~~~

Observed exit status **0**, final line `[EXACT COMPUTATION] R11-X PASS`. The verifier uses integers and `Fraction` only for arithmetic. It checked 4,352 positive rational cuts, 1,110 nontrivial full-modulus CRT witnesses (squarefree extraction limited to 28-bit inputs), 5,047 decoded scale/windows and 11,904 short-block identities. It checks the two B4 witnesses, 22 five-square precisions, 320 odd-rate residue controls, 3,424 intermediate links with 168 strictly falling negative orders, and ten nested-power windows. The paired-triple sample uses integer floors for the targets, $D=2^{160}$ and nine roots, with crowded arrivals 3, 6, 9. This finite choice brings the threshold forward; the infinite construction uses $D=1$. Independent forward and backward enumerations agree on 16 capped stops among 629 reduced seeds in $(0,1/49)$ at $X=Y=320$. These checks establish finite arithmetic only, not the asymptotic estimates, infinite constructions, or the original conjecture.


## Revision history (post-R11-RT-X)

Clarified the archive statements: R2_INERT fixes $C$ before taking large $\ell$ and measures both cutoffs in $\ell$; FIRST_CUT prescribes the admissible set or family before counting numerators.
