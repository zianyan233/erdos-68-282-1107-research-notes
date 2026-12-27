<!--
SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
-->

# Task 050 · R9-A | Upper pressure at nine

## 1. Results and scope

[PROVED — PAPER] **Theorem I (finite-shell and log-slope bounds; integer inputs in §3).** For the admissible symmetric rational family at $q=9$ the following are upper bounds, not proposed values of the minima. The second row includes $A=5$.

| parameters | $k_*\le k_{\rm reg}\le$ | $k_{\rm loc}\le$ | upper factor for $A_9(n)$ and root counts divided by $\beta_9^n$ |
|---|---:|---:|---:|
| all admissible $A$ | 15 | 15 | $O(1.326^n)$ |
| $A\equiv5\bmod 9^5$ | 12 | 12 | $O(1.109^n)$ |

In particular $s_9\le\dim_H F_9(y)\le s_9+\log_9 L$ for **every** $y$, with $L$ the last-column base. The set with excess at least $\delta>0$ has dimension at most $1-p'\delta$ with $p'=5/2,4$ respectively (empty for a negative bound). The new smoothing indices use a terminal shell on **nonempty histories**, a parity split at six digits, and the Fourier energy of *logarithms of slope ratios*, not a longer iteration of the second-jet bound. No improvement to 15 is claimed for arbitrary asymmetric branches.

[OPEN] **Three different questions remain.** No strict excess at a root is proved or excluded; $k_*=9$ is open. Neither finiteness test in R8-A (15) is settled at nine; $k_{\rm reg}=9$ is open. The uniform tenth moment in (16) is not proved bounded or unbounded; $k_{\rm loc}=10$ is open. The lower obstructions are still 9, 9, 10. Theorem IV gives $\Theta_8<2^{1/25}$ as a sufficient condition for $(k_*,k_{\rm reg},k_{\rm loc})=(9,9,10)$; necessity is not established. Theorems II–IV below locate a possible excess in a single recurrent fiber and in actual local trees, and exclude nearly synchronized paths as its source. They do **not** identify a tangent fiber with an original root.

[PROVED — PAPER] Conventions and inputs. The seven tiers are [LEAN VERIFIED], [PROVED — PAPER], [PROOF CANDIDATE], [EXACT COMPUTATION], [CONDITIONAL], [CONJECTURE], [OPEN]; labels apply until changed. There is no formal verification claim. Internal inputs: [R8-A](../../round8/r8-A/report.md) §§2,4,6 and its audit [R8-RT-A](../../round8/r8-redteam/report_A.md), in particular M1; the two-block comparison of [R7-A](../../round7/r7-A/report.md) §§5,7 is detailed where used. Work in the unit conjugate of R8-A, $A=9a$, $u=9/(2A)=9d$,
$$
 b_s(x)=ux+s\sqrt{1+u^2x^2},\qquad s=\pm1.
$$
The square condition on $1-a$ gives $9-A\equiv1\bmod3$, hence $A\equiv2\bmod3$. The target is divided by the fixed unit $C$ of R8-A; zero is unchanged. Words are outermost first unless discussing the program's past array. Use the fair law $\nu$, $U_W=[W]/u^{|W|}$ with $[f]=f-f(0)$, update $U:W=[U\circ W]/u^{|W|}$, $\beta_k=2^k/9$, $s_k=\log_9\beta_k$. In the max code metric, levels correspond to radii $9^{-n}$. All compatible words lift for $k\ge8$ by the sign count modulo 9.

## 2. Terminal shells, not initial moments

[PROVED — PAPER] For the proof of I allow any integral restricted output $U$ reducing coefficientwise to an affine unit map mod 9. This is stable under updates by integral Taylor expansion. Put
$$
 E_j(U,n)=\sum_{h\bmod 9^n}|\widehat{U_*\nu}_n(h)|^j,\quad
 S_j(U,n)=E_j(U,n)-E_j(U,n-1),\qquad H_j(n)=\sup_U E_j(U,n).
$$
Use the ordinary additive characters modulo $9^n$; $S_j$ is the sum over $9\nmid h$, including $3\mid h$ at this conductor. Take $E_j(U,0)=1$. For even $j=2r$, inversion gives $9^n$ times the probability of an $r$-versus-$r$ match. For arbitrary signed outputs, not necessarily equal, the normalized count at any target is at most $H_j(n)$ by inversion and Hölder.

**Window compression.** Fix $D\ge3$. After at least $D-2$ letters the $D$-shell depends only on the last $D-2$ signs up to simultaneous reflection. Indeed let the last word be $V$, $l=D-2$, and the older output $J$. The centered update is
$$
 J'(V(0))U_V(x)+\sum_{i\ge2}a_i u^{l(i-1)}U_V(x)^i,\qquad 9\mid a_i .
$$
The quadratic remainder is constant on the code set modulo $9^D$ since $U_V(x)^2\equiv1\bmod9$ there; higher terms vanish. Unit dilation and translation preserve the shell. For the sign-reversed word one has $U_{-V}(x)=-U_V(-x)$; input symmetry gives the same absolute spectrum. Thus we need only $2^{D-3}$ tests per parameter.

**Shell renewal.** For even $j=2r$ and $\lambda>1$, suppose all these terminal tests give $S_j\le B$. For $n\ge 2D-2$,
$$
 H_j(n)\le H_j(n-1)+B H_j(n-D),\qquad
 B\le(\lambda-1)\lambda^{D-1}\ \Longrightarrow\ H_j(n)\ll\lambda^n. \tag{1}
$$
Indeed subtract at a fixed output before taking the supremum. Expose $n-D$ letters in the signed match. Both probabilities have the same prefix indicator with factor $9^{n-D}$. Suffix inversion cancels exactly the frequencies divisible by 9; the remaining product sum is bounded by $B$ by Hölder, even with the actual carry phase. The prefix costs at most $H_j(n-D)$. Induction proves (1). The root can have much larger shells than the windows. It is not used as a stationary substitute. For odd nine, applying Cauchy–Schwarz to the eighth and tenth powers and then Hölder across coordinates gives the last column of I from the rates below.

## 3. The exact finite certificates

### 3.1. Why finitely many parameters suffice

[PROVED — PAPER] For a fixed past and future signs $s_1,s_2,\ldots$ expand the atom $Z=U_V(X)$ in the formal variable $u$. The square-root series is integral at 3 by coefficient recursion, and dividing the centered past by $u^{|V|}$ is integral as a formal series by the branch divided differences. Its first jet is $U_V(x)=x+u(hx+\sigma x^2/2)+O(u^2)$, where $\sigma$ is the innermost past sign (by one substitution, adding the old derivative correction to $h$). Also
$X=s_1+u s_2+u^2(s_3+s_1/2)+O(u^3)$.
For a difference $\Delta$ of two sums of $r\le7$ atoms, a match mod $9^2$ forces exactly equal first sign counts and then equal second counts: each plus-count difference has modulus at most $r<9$. Hence
$$
 \Delta Z/2=u^2(D_2+uD_3+u^2D_4+\cdots),\qquad
 D_2=\Delta(s_3+\sigma s_1s_2)/2.                                  \tag{2}
$$
Here $\Delta$ sums over the lanes with signs of the two groups; all $D_i$ are integral and independent of $A$. All pure functions of $s_1$ cancel, as do the linear $s_2$ terms. At $D=8$, changing $A$ by $9^5\mathbb Z_3$ changes $u$ by $9^6\mathbb Z_3$, so both the mod-$9^8$ and mod-$9^7$ tests are unchanged after dividing by $2u^2$.

**Six-digit parity split.** Mark each $r$-tuple by the parity of its third-column plus count. For a match even just mod $9^5$, $9\mid D_2$. Also $|D_2|\le2r<18$ and $\Delta(s_1s_2)/2$ is even by expanding $s_i=2b_i-1$ and using the equal margins. Equal marks thus force $D_2=0$, and then $9\mid D_3$. Changing $A$ by $81\mathbb Z_3$ changes $u$ by $9^3\mathbb Z_3$, so the bracket of (2) changes by a multiple of $9^4$. This argument works starting from a match at either parameter. Both equal-mark tests are invariant. At $r\le4$ there are no unequal-mark matches even mod $9^5$ since $2r<9$.

For $r>4$ do **not** discard unequal marks from a positive count. Split the $r$-fold sum law into its two unnormalized parts. On the exact shell use $|a+b|^2\le2(|a|^2+|b|^2)$ on their transforms. Thus twice the tagged shell is an upper bound, while for $r\le4$ the tagged shell is exact. This allows just $27\cdot8$ six-digit tests. It is essential that both terms of a shell difference use the same tagging, not a one-sided estimate of the full moment.

### 3.2. Numbers and arithmetic

[EXACT COMPUTATION] The entries in the third column are ceilings after multiplication by $10^6$, maximized including any parity cost. Each divided by $10^6$ is strictly below $(\lambda-1)\lambda^{D-1}$. All terminating decimals in the rate columns are exact rationals.

| $D$ | $j$ | shell enclosure | $\lambda_j$ |
|---:|---:|---:|---:|
|6|6|20782351|1.884|
|6|8|2338827|1.415|
|6|10|703480|1.241|
|6|12|130482|1.087|
|6|14|28120|1.025|
|8|6|26176126|1.690|
|8|8|712112|1.200|
|8|10|26295|1.023|

[PROVED — PAPER] Implementation details for reproduction. The script Newton-lifts the root congruent to 1, evaluates with $|V|$ guard digits, subtracts one common atom and divides by $9^{|V|}$ instead of $u^{|V|}$ (a unit change). Bit zero of the atom index controls the outermost future sign; the past is applied innermost first. For $M=9^D$ let $c$ count ordered $r$-fold sums. The exact numerator over $2^{2rD}$ is
$$
 M\sum c^2-(M/9)\sum(\text{sum of nine lifts of }c)^2 .
$$
In the tagged calculation the modulus is $2M$ by CRT; lifts spaced $2M/9$ retain parity. The factor in the formula stays $M$, not $2M$.

At eight digits the program instead stores the two initial plus counts separately. Four groups of atoms have centers $a_{ij}$, $i,j=0,1$. Subtract $a_{00}+i(a_{10}-a_{00})+j(a_{01}-a_{00})$ in each group, including the resulting rectangle correction in group 11. Divide the remainder by 81. At fixed first two counts the subtracted **sum** is constant; different counts cannot match at either precision. The convolution therefore uses cyclic length $9^{D-2}$ with no collisions lost. In both methods multiplication by a sparse atom vector uses shifts and additions of packed integers, folding once after each step. At step $r$ the following bound requires $r\le8$, so the plus count in $\{0,\ldots,r\}$ is unique modulo 9. The maximal digit is at most $\binom r{\lfloor r/2\rfloor}^D$: once earlier columns are fixed a residue determines the next plus count, since all slopes are the same mod 9. The unfolded coefficients are no larger than the folded ones. The script checks the 32-bit bound (64 bits for the separate nine-lane witness, where even total mass fits). No transform rounding is used.

## 4. Cross-scale amplification: apply (1) again inside the slope collision

[PROVED — PAPER] Continue the proof of I. Take even $k,b$, here $(16,6)$ or $(12,8)$. Write
$$
 n=N+m,\qquad N=(3b-1)m+i,\quad 0\le i<3b .
$$
We prove the exact-shell bound
$$
 \sup_U S_k(U,n)\ll H_{k-2}(N)
            (\lambda_b/9)^m H_{k/2}(m)^2 .                         \tag{3}
$$
The point is that the slope saving is $\lambda_b/9$ **per full suffix digit**. There is no digit-by-digit worst conditional cosine cost. Also the very first guard can be dropped; this matters at 15.

### 4.1. Nonstationary slope law

Expose in one prefix $i$ extra letters followed by
$$
 L_1 V_1\ G_2 L_2 V_2\ \cdots\ G_b L_b V_b,
$$
all named blocks of length $m$. Freeze the extra letters, $G$'s and $V$'s. The hidden $L$'s are independent. The updated output mod $9^m$ has the form $cY$, with $c=(U\circ W)'(0)/u^N$, $W$ the full prefix and $Y=[V_b]/V_b'(0)$ fixed under the conditioning. This is Taylor expansion through the final $m$ letters. Write $\rho$ for the conditional law of $c\bmod9^m$.

Compare two independent hidden draws, with the same frozen letters. The slope quotient is a product of $b$ ratios $R_j(V_j(0))$ modulo $9^m$. Indeed each $V_j$ derivative cancels because its input is fixed mod $9^m$ by the next guard or is zero. Each block to its left up to the preceding $V$ is evaluated on $V_j(0)$ to the required precision. The first block includes $U$ and the extras; it does not need a guard on its left. Now fix the hidden draws and freeze the guards and extras **but average the $V_j$ independently**.

If two hidden words have common inner suffix of length $h<m$, their ratio as a function of the argument $x$ satisfies
$$
 R(x)/R(0)=1+9^{h+1}D(x),\qquad D(0)=0,\quad D(x)\equiv ax\bmod9
 \quad(3\nmid a)                                                       \tag{4}
$$
coefficientwise. To see this, cancel the suffix derivative. At the unequal signs the two normalized branch derivatives are $1\pm ux\bmod 9^2$; any older normalized derivative evaluated at that branch is constant mod $9^2$ since it is constant mod 9 and the branch varies by a multiple of 9. Dividing by the constant term, the quotient is $1\pm2ux\bmod9^2$. Substituting the common suffix, centering and dividing by its contraction preserves the unit linear reduction of the correction, proving (4). The operations are on restricted series; the inverses used have unit constant and all nonconstant coefficients divisible by 9.

Set $r_j=\min(m,h_j+1)$, with $h_j=m$ for identical words. For $r_j<m$ take
$$
 D_j^*(x)=9^{-r_j}\log(R_j(x)/R_j(0)).
$$
This is again an allowed output: after the first term the coefficients of the log expansion have valuation at least $2r_j(l-1)-v_3(l)\ge2$ for term $l\ge2$, tending to infinity. On $1+9\mathbb Z_3$ the log converts products to sums and preserves congruence to 1 (by the convergent formal identity and the first-term valuation). If the product of constants is not 1 mod 9 the match is impossible. Otherwise the remaining test is one sum at a fixed target mod $9^m$, with independent terms $9^{r_j}D_j^*(X_j)$; the zero terms for $r_j=m$ need no output. Replacing $V_j(0)$ by $X_j\sim\nu$ costs nothing at this precision.

By inversion and $b$-fold Hölder its probability is at most
$$
 9^{-m}\prod_{j=1}^b\big(9^{r_j}H_b(m-r_j)\big)^{1/b}
 \ll(\lambda_b/9)^m(9/\lambda_b)^{\sum r_j/b}.
$$
The factor $9^{r_j}$ counts frequency lifts; this handles unequal delays without losing the large-delay cases. Each delay has probability at most $2^{1-r_j}$ and the delays are independent. Since $(9/\lambda_b)^{1/b}<2$, summing geometric series proves
$$
 \mathbb E_{\rm frozen}\sum_c\rho(c)^2\ll(\lambda_b/9)^m .              \tag{5}
$$
In particular this is not mixing at fixed resolution extrapolated to a growing resolution.

### 4.2. Return to the actual matching tree

As in (1), subtract the two depths before maximizing. Keep the prefix match and invert the exact suffix shell. The frequency is $hd^N$; multiplication by the fixed unit $d^N=(u/9)^N$ permutes $\{h:9\nmid h\}$ bijectively and preserves $\sum_{9\nmid h} f(h)^2$. The product of absolute suffix coefficients is at most the average, over distinct pairs, of the products of the two $k/2$ powers, by AM–GM. Fix the selected two prefixes. The remaining $k-2$ satisfy the prefix match with probability at most $9^{-N}H_{k-2}(N)$, including for an unbalanced sign pattern. Only **after** paying this cost do the two selected prefixes average independently.

For either selected prefix the function
$f(h)=\mathbb E_W|\widehat{Y_*\nu}_m(hc)|^{k/2}$ on $9\nmid h$ has squared counting norm $\ll(\lambda_b/9)^m H_{k/2}(m)^2$. Indeed with the frozen data fixed each point mass in the spectrum spreads under $\rho$ with squared norm at most $3\sum\rho^2$ (the stabilizer has size 1 or 3). Use the triangle inequality with total spectral weight at most $H_{k/2}(m)$, then Jensen and (5). Cauchy–Schwarz for the pair proves (3). In particular no independent new target digits have been chosen anywhere.

[EXACT COMPUTATION] With the two respective rows of rates, the following are upper bounds rounded up in millionths:
$$
 \rho_{16}=\lambda_6\lambda_8^2\lambda_{14}^{17}/9
 \le 637760/10^6,\quad
 \rho_{16}\lambda_{14}^{18}\le994688/10^6,\quad
 \rho_{12}=\lambda_8\lambda_6^2\lambda_{10}^{23}/9
 \le642469/10^6 .
$$

[PROVED — PAPER] Equation (3) gives $S_{16}(U,n)\ll\rho_{16}^{n/18}$ throughout the family and $S_{12}(U,n)\ll\rho_{12}^{n/24}$ on the indicated class (absorb bounded remainders). Interpolate **shells** by $S_{15}\le(S_{14}S_{16})^{1/2}$ and use $S_{14}\le H_{14}\ll\lambda_{14}^n$. The middle strict inequality above is what permits 15. Hölder gives absolute product summability and a uniform upper density for all tuples at the stated arities, also with extra coordinates. R8-A §4.3 supplies the lower descendant counts at these arities. Full lifting and a cylinder limit of uniform distributions on longer solutions now give local Ahlfors bounds: the mass of every occupied depth-$l$ cylinder is comparable to $\beta_k^{-l}$ by the count ratio. This also gives whole-fiber bounds.

For the exceptional set, let $J=15$ or $12$. At nine the product spectrum on each finite quotient has bounded counting $\ell^{J/9}$ norm by Hölder. Finite Hausdorff–Young (interpolate the triangle inequality and Parseval) gives bounded normalized $L^{J/(J-9)}$ norm of the density $N_n/\beta_9^n$. A target of excess $\delta$ must eventually have density at least $9^{(\delta-\epsilon)n}$ by the level covers. Count residues by this norm, take the countable union over starting depths and let $\epsilon\downarrow0$. This proves I.

**Assessment I.** (1) New vs R8: compressed terminal shell, carry parity, log-slope energy feedback and 15/12 in place of 24. (2) Unconditional with reproducible integer inequalities. (3) All admissible $A$ at nine; the stronger congruence class is also infinite. (4) Improves the upper-bound problem, not the three exact minima. (5) Uses pressure on the derivative comparisons themselves, with enough margin to take an odd arity. (6) Unit conjugacy transfers counts and dimensions to the original rational fibers; this is not an asymmetric 15 certificate. (7) External priority unverified.

## 5. Recurrent pressure and one target

[PROVED — PAPER] **Theorem II (attainment and local realization).** Write $\mathcal R$ for the R8-A simultaneous recurrent closure at the given arity. For $k=8,9,10$ let
$$
 \Theta_k=\inf_{m\ge1} A_k(m)^{1/m},\qquad d_k=s_k+\log_9\Theta_k .
$$
Then
$$
 \max_{\mathbf U\in\mathcal R,t}\dim_H F_{\mathbf U}(t)=d_k,
 \qquad \dim_A F_k(y)\le d_k .                                      \tag{6}
$$
Here $\dim_A$ denotes Assouad dimension, measured by the worst number of subballs of relative depth $m$ inside an occupied ball. Equality on the right holds for Haar-a.e. $y$ at nine and ten, and for the **one fixed root target zero** at eight and ten. Moreover
$$
 A_{2r}(m)=\max_{U\ {\rm recurrent}} E_{2r}(U,m)\quad(r=4,5),
 \qquad A_{10}(m)\le A_9(m)\le\sqrt{A_8(m)A_{10}(m)}.                \tag{7}
$$
At even arity the maximum on the left of (6) can be attained on a reflected tuple at residual zero. At nine the maximizing recurrent tuple and target need not be the root.

**Proof.** The even upper side of (7) follows by Hölder. Any one recurrent output can be repeated $r$ times with $r$ reflected copies, by sign reversal of the approximating words; the input law is symmetric. At zero this gives exactly the moment. The first inequality at nine averages a ninefold density against the tenth variable, and the second follows by Cauchy–Schwarz and Hölder. In fact all $A_k$ decrease with arity by conditioning. R8-A §6 gives submultiplicativity, hence the limit defining $\Theta_k$ exists. Any fixed block length $l$ costs at most $A_k(l)$ after the first $l$ digits, because the normalized histories then agree with recurrent ones at that precision. This is uniform over starting actual histories. The same argument works for any allowed outputs with slope $1\bmod9$ using the window representation and independent slope prescription. Taking the infimum proves both upper bounds in (6), even for the local counting exponent.

Set $a_n=A_k(n)/\Theta_k^n\ge1$, including $a_0=1$. There exist $n_i\to\infty$ and $C<\infty$ with $a_{n_i-j}\le C a_{n_i}$ for every $0\le j\le n_i$: use records if unbounded, otherwise the global bound. Choose maximizing recurrent states and targets at $n_i$, reflected at even arity. Give equal mass to their matched words of depth $n_i$, extended arbitrarily in the fiber. Every cylinder of depth $j\le n_i$ has mass at most
$$
 \frac{\beta_k^{n_i-j} A_k(n_i-j)}{\beta_k^{n_i} A_k(n_i)}
 \le C\,9^{-jd_k}.
$$
Take a common compact subsequence of maps, targets and measures. Compatibility through each fixed depth is clopen, so the limit measure is on **one** exact infinite fiber, and the ball bound passes to it. This proves attainment without switching targets along branches.

For even $k$ every finite moment maximum is visible in $F_k(0)$ itself: take a word $W$ approximating the recurrent output to precision $m$ and the prefix $(W^r,(-W)^r)$, with exponents denoting repeated lanes. Its centers cancel, and the number of relative depth-$m$ balls is $\beta_k^m A_k(m)$. This proves the asserted Assouad lower bound. For nine and ten the almost-sure realization follows from the trials in §6 below.

**A local versus global check.** At one and two levels $A_9(1)=126/\beta_9$ and $A_9(2)=(126/\beta_9)^2$. The upper bound is the maximal compatible column count (the wrapped class has only two choices). With all lanes identical, all first columns having four pluses have identical center and a common next sign-count requirement which one can set to four. The all-identical incoming tuple can be taken recurrent by repeating any recurrent one-lane history. This is a genuine two-level maximum. Its naive exponential repetition is impossible even locally at unbounded lengths, by I. More generally (6) gives a single infinite recurrent target for the **actual** pressure, not for a bound obtained by relaxing it. The realization at an actual root in (6) concerns relative scales. Multiplying successes seen far down one branch gives no lower bound for the Hausdorff dimension from the top.

**Assessment II.** (1) R8 had a sufficient pressure test, not the attaining fiber and typical Assouad identity. (2) Unconditional; the typical-target proof is completed next. (3) Every admissible parameter. (4) Resolves attainability on the compact family, not the original all-target dimension question. (5) One coherent target and Frostman measure replace sequences of independently optimized counts. (6) Transfers exactly to the indicated local exponents, not automatically to root Hausdorff dimension. (7) External priority unverified.

## 6. Mixing at growing precision and an exact logarithmic-gauge test

[PROVED — PAPER] **Theorem III.** Put $g_\alpha(r)=r^{s_k}(1+\log_9(1/r))^\alpha$ near zero. For $k=9,10$,
$$
 \Theta_k=1\quad\Longleftrightarrow\quad
 \text{for every }\alpha>0,\quad
 \inf_y\mathcal H^{g_\alpha}(F_k(y))>0.                            \tag{8}
$$
If $\Theta_k>1$ then for Haar-a.e. $y$ the measure is zero for every
$$
 0\le\alpha<\frac{\log\Theta_k}{\log(9\cdot18^k/\Theta_k)}.           \tag{9}
$$
The implication to zero uses a growing-precision rotation bound: at precision $m$ a fair prefix of length $O(m)$ suffices to randomize the slope with exponentially small **relative** error even with a prescribed final $m$-window. This is an unconditioned prefix statement, not a mixing assertion given a sum constraint.

### 6.1. Uniform angular estimate

Use $G_m=(1+9\mathbb Z_3)\bmod 9^m$. Start at any normalized history $U$ in the R8 closure. For a prefix $W$ the slope is $(U\circ W)'(0)/u^{|W|}$. We prove that after $\lceil C_0m\rceil$ fair letters followed by **any prescribed** $m$ letters, each slope probability is
$$
 |G_m|^{-1}(1+O(e^{-c m})).                                         \tag{10}
$$
It suffices to treat large $m$. For a nontrivial character $\chi$ of $G_m$ let $j\in[2,m]$ be its smallest block conductor. Under log it is $z\mapsto e^{2\pi i a z/9^j}$ on $9\mathbb Z_3$ with $9\nmid a$. Use a cell with hidden word $L$ and frozen independent word $V$, both of length $l\ge j$, and arbitrary incoming normalized history $J$. Consider
$$
 f(V)=\mathbb E_L\,\chi\big((J\circ L)'(V(0))/u^l\big).
$$
In $\mathbb E_V |f(V)|^2$ compare two hidden words. A common suffix of length $h$ costs at most $2^{-h}$. When $h+1<j$, (4) converts this character, up to a constant of modulus one, into an additive shell of $(D^*)_*\nu$ at depth $j-h-1$. R8-A §3 / R7-A §7 gives $O(\tau^{j-h-1})$ for some $\tau<1$ uniformly on the allowed affine-reduction series; see also §7 below. Longer suffixes together cost at most $2^{1-j}$. Thus $\mathbb E_V|f(V)|\le C_1\tau_1^j$ for some $\tau_1<1$ after Cauchy–Schwarz, uniformly in $l\ge j$.

For the finitely many small $j$ this need not yet be a saving. Use R8-A §2.1 at each such **fixed** $j$. After $l$ letters $J:L$ is, mod $9^j$, a scalar times its final-window shape. Its derivative at any $V(0)$ is the scalar times a fixed unit given the window and $V$. Uniform convergence to the product of the uniform scalar and window makes $|f(V)|\le1/2$ for $l$ sufficiently large, uniformly in $J,V$. Choose $j_0$ so $C_1\tau_1^j\le e^{-\eta_1 j}$ for $j\ge j_0$ and some $\eta_1>0$, and take $l_0\ge j_0$ large enough for the smaller conductors. With $l=\max(j,l_0)$, set $\eta=\min(\eta_1 j_0/l_0,(\log 2)/l_0)$. This covers $j_0\le j<l_0$ since $\eta l\le\eta_1 j_0\le\eta_1 j$. Thus one has $\mathbb E_V |f(V)|\le e^{-\eta l}$ for **all** conductors.

Partition the fair part, for this character only, into $B=\lfloor\lceil C_0m\rceil/(3l)\rfloor$ triples $GLV$ with an extra initial remainder. Freeze guards, extra letters and $V$'s. As in §4.1 the character factors, up to a fixed phase, into independent hidden averages: the derivatives of the $V$'s see fixed inputs mod $9^j$ because of the next guard or the fixed terminal word. Each $GL$ derivative sees $V(0)$; its incoming map for the cell estimate is the normalized guard. The extra initial derivative also sees a fixed input. Thus the unconditional character expectation in modulus is at most $e^{-\eta lB}$. Since $lB\ge C_0m/3-m$ for $m\ge l_0$, choose $C_0$ large enough to sum over fewer than $9^m$ characters with exponential saving. Fourier inversion proves (10). The partition was allowed to depend on the character; the total fair length did not.

### 6.2. Trials in one real tree

Take an $m$-maximizer for $A_k(m)$ and its representation by slopes and windows from R8-A (3). In a fair product sequence use disjoint trials of length $\lceil C_0m\rceil+2m$. Demand the designated windows after the randomizing part, the designated slopes at their end, and then the maximizing sum residue in the next $m$ letters. From every past the conditional probability is at least
$$
 c_k\,18^{-km}\,9^{-m} A_k(m)\ \ge\ c_k e^{-\kappa m},
 \qquad \kappa=\log(9\cdot18^k/\Theta_k).                            \tag{11}
$$
Indeed each window costs $2^{-m}$, each slope costs at most a constant times $9^m$ in reciprocal probability by (10), and the sum probability is its normalized count divided by $9^m$. This uses independence in the **fair product before projection**.

For each fixed sufficiently large $m$, almost every sequence succeeds, even after any starting depth. Intersect over $m$. At each success that path's **actual infinite sum** gives exactly the desired residual through $m$ digits. The projected law dominates a positive multiple of Haar by the R8 root lower counts on every residue ball. Hence Haar-a.e. target has a path exhibiting all those local maxima (equivalently use the measurable target events of existence of the finite successful cylinders). This completes (6). For the simultaneous path statement one can take compact subsets of the full-measure Borel set of successful sequences with measures tending to one and project those compacts.

For (9), start after depth $m$ and use $\lceil m^2 e^{\kappa m}\rceil$ trials. At first success stop at its prefix $P$ just **before** the $m$ sum letters, covering by that cylinder only on its depth-$|P|+m$ target ball. Its integrated $s_k$-cost is $2^{-k|P|}9^{-m}$, exactly the first-success probability through $P$ divided by $A_k(m)$. Cover all failures by their final cylinders on the corresponding target balls, costing at most $e^{-c_km^2}$ in total after integration. All depths are between $m$ and $O(m^3 e^{\kappa m})$. The expected gauge cost is therefore
$$
 O\big((1+m^3 e^{\kappa m})^\alpha
        (\Theta_k^{-m}+e^{-c_km^2})\big).
$$
This tends to zero under (9); the finite covers and Fatou suffice. Use a countable cofinal set of exponents for the simultaneous assertion.

### 6.3. Reverse implication without a rate of convergence

Suppose $\Theta_k=1$. R8-A §3 gives on a successful trimmed subtree a continuous density $g_P$ below each relative depth-$n$ prefix, with uniform shell tail beyond $l$ at most $C(n+1)^a9^{-\epsilon l}$, $\epsilon>0$. Its average on a target ball at depth $l\le n$ is bounded by $A_k(l)$: the restricted tail is dominated by the full law and the last $n$ letters give a recurrent representative to that precision. Instead of setting $l=n$ as for a critical constant, take
$l=\lceil (a+1)\log_9(n+1)/\epsilon\rceil$ for large $n$. The error is bounded and $A_k(l)=\exp(o(l))=(n+1)^{o(1)}$. Thus for each $\alpha>0$ the cylinder measure of R8-A (7) is bounded by $C_\alpha\beta_k^{-n}(n+1)^\alpha$. The uniform bounded-depth entrances of R8-A §4.3 and mass distribution give the right side of (8). Together with (9) this proves III. The exponent zero is deliberately absent from the right of (8).

**Assessment III.** (1) New vs fixed-precision mixing and a single unspecified gauge in R8. (2) Unconditional equivalence; (9) is the proved implication for positive pressure. (3) Every admissible parameter at both arities. (4) Settles an intermediate all-log-gauges criterion, not finiteness of $A_9^\infty$. (5) Linear-length relative rotation control makes the logarithmic trial budget possible. (6) Both gauge statements apply to original root fibers. (7) External priority unverified.

## 7. The eighth moment and the tenth-moment obstruction

[PROVED — PAPER] **Theorem IV (a small positive rate suffices; near-pair exclusion and a reflected test).** In this family,
$$
 \lim_{n\to\infty} H_8(n)^{1/n}=\Theta_8,\qquad
 \Theta_8<2^{1/25}\ \Longrightarrow\
 (k_*,k_{\rm reg},k_{\rm loc})=(9,9,10).                            \tag{12}
$$
The threshold $\Theta_8<2^{1/25}$ is sufficient for the triple in (12); necessity is not established. In particular a single depth with the **maximum over all recurrent windows** satisfying $A_8(m)\le 1.028^m$ would suffice. At arities $8,9,10$, the part of any fiber on which some two lanes have asymptotically almost identical or almost opposite sign strings (even along a subsequence, as quantified below) has dimension **strictly below** $s_k$. Thus the maximizing measure in II may be taken off all such partial diagonals.

For the limit, the lower bound is (7). For arbitrary allowed $U$, its signed match after a first block of length $l$ has updated outputs which, after dividing all of them by the same initial slope mod 9, have recurrent representatives through precision $l$. Indeed normalize by the same unit for all copies of $U$, use the window formula, and represent negative copies by $-J(-x)$ with reflected inputs. Repeating blocks costs $A_8(l)$ per block after the first, uniformly. Take the upper exponent and then the infimum. This also works for $H_{10}$ vs $\Theta_{10}$; it is not a boundedness transfer.

Here is the comparison with a ninth factor, including the cost of uniformity. For $n=3m+i$, $0\le i<3$, expose $i$ extra letters and $LV$ of lengths $m,m$. For a fixed shell frequency, discard the prefix phase. Given $V$ and the extras the suffix transform is that of $Y=[V]/V'(0)$ at $hc$. The expected collision of the slopes conditional on this data is at most $(m+1)2^{-m}$: in (4) a difference after $h'<m$ common inner letters demands one residue of the isometric $D(V(0))$ at depth $m-h'-1$, costing at most $2^{-(m-h'-1)}$, and that suffix event has probability $2^{-h'-1}$. Identical hidden words cost $2^{-m}$. Jensen with power $j/2$, then Cauchy–Schwarz on slopes and the conditioning, gives
$$
 \sup_{U,\,9\nmid h}|\widehat{U_*\nu}_n(h)|^j
 \le 9(m+1)2^{-m}H_j(m)                                               \tag{13}
$$
for even $j$ (the factor 9 more than covers the stabilizer). This justifies the uniform exponential input used in §6 independently via $j=10$ in §3.

Take $j=8$ and $\Theta_8<\lambda<2^{1/25}$. The absolute product shell at nine costs at most $H_8(n)$ times the single-factor bound, hence a polynomial times
$[\lambda(\lambda/2)^{1/24}]^n$. This is summable. It bounds every actual and recurrent nine-count from above, so R8-A (15) gives the first two minima and conditioning on a tenth variable gives the third by the R8 lower counts. No conclusion about the converse is used.

For the near-pair assertion, fix two lanes. Allow at most $\varepsilon n$ mismatches to a fixed relation (equal or opposite). The pair has at most $2^n\sum_{i\le\varepsilon n}\binom ni$ choices. Whatever their contribution, the normalized count on the remaining lanes is at most $C\,1.884^n$ by the sixth moment in I, adding free variables as needed. Hence the exceptional count divided by $\beta_k^n$ is at most
$$
 C\big[(1.884/2)2^{h_2(\varepsilon)}\big]^n ,
$$
where $h_2$ is binary entropy, $0<\varepsilon<1/2$ (bound the binomial sum by weighting with Bernoulli probability $\varepsilon$). Fix $\varepsilon$ sufficiently small for the base to be below 1. A geometric series of covers even at a slightly smaller dimension proves the assertion for infinitely many $n$, taking the finite union over pairs and relations. For comparison the whole-word permutation diagonal in the four-versus-four match contributes at most $4!(9/16)^n$ to $E_8$. The partial-pair estimate is stronger: it keeps arbitrary other lanes and permits sparse defects.

**Assessment IV.** (1) New vs R8: a recurrent positive-rate numerical threshold and uniform partial-diagonal exclusion using the improved six-moment bound. (2) The implication and exclusion are unconditional; its small-rate hypothesis is unverified. (3) Entire admissible family. (4) Does not settle whether the eighth moment has zero exponential rate. (5) Gives a finite sufficient certificate and rules out a class of high-energy explanations. (6) Upper counts, if triggered, hold at roots and histories; the reflected five-plus-four test in §7.2 separately suffices at ten. No claim of local regularity at nine. (7) External priority unverified.

### 7.1. Independent signal check

[EXACT COMPUTATION] At $A=5$, let $C_m$ count ordered four-versus-four matches at the **root**. Independently of the packed window calculations, generate the 128 atoms at depth seven. Enumerate nondecreasing four-multisets, adding the number of permutations $1,4,6,12,24$ as appropriate to their modular sum bin. Sum squares of bins. Fold the nine lifts and divide each folded bin by 16 for the preceding depth, since each ordered quadruple has 16 extensions. The formula is exactly $E_8=9^m C_m/2^{8m}$. All seven supplied decimals agree at five places by integer rounding.

| $m$ | $C_m$ | $E_8$ rounded |
|---:|---:|---:|
|1|70|2.46094|
|2|4900|6.05621|
|3|343000|14.90396|
|4|17452960|26.66117|
|5|765019360|41.08518|
|6|28185060400|53.21502|
|7|931811134240|61.85085|

[PROVED — PAPER] **Where the eighth-moment argument stops.** Even the depth-eight recurrent certificate at $A=5$ has $\lambda_8=1.200$. Its shell maximum exceeds $0.712111$ by the ceiling calculation, whereas (1) at $\lambda=1.028$ would require it to be at most $0.028(1.028)^7<0.035$. Using (13) with $j=10$ instead still gives $1.200(1.023/2)^{1/30}>1$ in the product estimate. These are failures of the particular bounds, **not** lower bounds for asymptotic growth. At the root even subexponential growth of $E_8(x,n)$ for the identity output alone would not justify substituting it for the supremum over windows in (12). The direct count conclusion that survives is I, supplemented by (6)–(9), not a prediction from the seven decimals.

### 7.2. Single-fiber checks

[PROVED — PAPER] For any actual $W$, reflection gives $(-W)(0)=-W(0)$ and $U_{-W}(x)=-U_W(-x)$. Write $R_m$ for the depth-$m$ probability law of $U_W(X)$, $\widetilde R_m$ for its reflection. Then
$$
 E_{10}(U_W,m)
 =9^m(R_m^{*5}*\widetilde R_m^{*5})(0)
 \le 9^m\|R_m^{*5}*\widetilde R_m^{*4}\|_\infty .
$$
The left expression is exactly the normalized descendant count under the ten-lane diagonal in $F_{10}(0)$. Thus a bound for the **actual** five-plus-four-minus peaks uniformly in $W,m$ would suffice for local regularity at ten, even without controlling arbitrary nine-tuples. This uses M1: local lower and upper estimates on the single zero fiber bound the count ratio of occupied subballs to the containing ball, and conversely (16) and the lower counts cover all fibers. A recurrent test of bounded depth does not already give this uniform bound.

[EXACT COMPUTATION] $A=5,\ W=+^5$. The columns below are unnormalized integer counts: the maximum for the indicated five-plus-four-minus tuple and the zero count for five-plus-five-minus. They satisfy $2^m\max N_9\ge N_{10}(0)$. Translation by the program's centering atom moves the location of a nine-peak but not the maximum; it cancels at ten.

| $m$ | $\max N_9$ | $N_{10}(0)$ below the diagonal |
|---:|---:|---:|
|1|126|252|
|2|15876|63504|
|3|1512396|11517408|
|4|112957276|1645608816|
|5|7126928296|202117184632|

[EXACT COMPUTATION] Reproduce from the project root with `python3 -B theory-exploration/round9/r9-A/verify_r9_a.py`. The verifier uses standard-library integer arithmetic and fractions, with four concurrent child interpreters for the larger finite tables. It writes no data files. The complete run exited 0 with `PASS [EXACT COMPUTATION]`. A preliminary witness check used nine unreflected laws and failed an assertion (exit 1); that comparison is not implied by symmetry for a nonempty $W$. The corrected witness reflects precisely the last four factors and checks the reflected atoms explicitly.

[OPEN] The remaining alternatives are sharply distinct. A recurrent pressure excess at nine would have to survive the off-diagonal restriction and would force the log-gauge loss (9), but would not on its own disprove $k_*=9$. Zero pressure would give the dimension identity and (8), not necessarily bounded $A_9$ or bounded root densities. And growth seen inside the one ten-fold zero fiber at some finite depths is not an unboundedness proof.

## Audit Revision Log (Post R9-RT-A)

M1–M4 specify the renewal hypotheses, the $r\le8$ digit restriction, the suffix unit permutation and the uniform exponent for intermediate conductors. M5 asserts all cited shell and $\rho$ ceilings, reflected witness pairs and rational rate and entropy inequalities. The earlier unreflected witness failed (exit 1); the last four factors must be reflected. Theorem IV gives sufficiency, not a proved equivalence.
