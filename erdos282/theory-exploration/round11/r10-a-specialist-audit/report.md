SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude

Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Task 065 · R10-A-V2 · Independent falsification audit

**Bottom line: STAND.** I find no counterexample or missing implication for the stationary, single-system class (1) at nine. With $Q=\log_2 9$, the conclusions that survive are
$$
(p_2,p_4,p_6,p_8)=(Q-1,Q-2,Q-3,0),\qquad
\Theta_8=\Theta_9=\Theta_{10}=1,\qquad
(k_*,k_{\rm reg},k_{\rm loc})=(9,9,10).
$$
The decisive step is that the leakage in (9) pays for **both** backward dependence and transported-angle dependence. Neither disappears pointwise. The proof gives no uniform bound on $H_8(m)$.

## Executive verdict table

| Point and link | R10-A lines | Verdict |
|---|---:|---|
| 1a. Dead ends, padding, support | 75–86 | PASS |
| 1b. Conditional entropy, rate, extreme law | 86–88 | PASS |
| 2a. Invertible angular update, (7)–(8) | 112–132 | PASS |
| 2b. All terms and signs in (9) | 134–152 | PASS |
| 3a. Two time directions, coarsening, variation | 156–167 | PASS |
| 3b. (6), reference subtraction and information | 104–110, 169–175 | PASS |
| 3c. Two-lane rectangle, (10), limits | 177–192 | PASS |
| 4. Shell orbit, change of law, real powers, (11) | 196–207 | PASS |
| 5a. Balanced witness, pair and subtraction, (12) | 67–73, 209–218 | PASS |
| 5b. Moment bootstrap and recurrent rates | 220–222, 254–258 | PASS |
| 6a. Jets, blocked closure, bank, spare and core | 268–285 | PASS |
| 6b. Generator and common shape | 289–297 | PASS |
| 6c. Delayed exchange and actual residual, (14) | 299–311 | PASS |
| 7a. (13), Theorem 5, shell summation | 228–250 | PASS |
| 7b. Uniform density and whole-fiber measures | 254–258, 311, 341–355 | PASS |
| 7c. Local scales, recurrent eight and obstructions | 345–359 | PASS |
| 7d. Independent dimension route, including trimming | 315–337 | PASS |
| 8a. Class, normalization and symmetry boundary | 52–73, 104–110, 260–359 | PASS |
| 8b. Symmetric numerical signal and M1 only | 14–38, 260 | PASS |

References are to `theory-exploration/round10/r10-A/report.md` as supplied, including its header. I used the permitted source verifier as an object of inspection, not a proof or an implementation dependency. Archive comparisons are limited to the cited formulas R7-A (4) and R9-A (7), (13). The mathematical checks below do not assume their conclusions. All Shannon quantities use bits; $\log$ on principal units means the 3-adic logarithm.

## 1. Lemma 1: maximizers can be dead ends

**L67–88, (3)–(4).** An actual failure of extendibility: set $u=9$, all maps initially identity, use balanced signs, and take target $9$. At either $k=4$ or $6$ the first signed sum must be zero. Changing the fixed lane signs just permutes the binary alphabet. The central binomial counts $6,20$ are maxima since the $k+1$ sums are distinct modulo nine. Every chosen column leaves residual $1$, impossible at the next step since updated maps reduce to $x$ and the possible sums still miss $1$. Thus extending all finite maximizers before averaging would be invalid.

Instead, the valid edge relation is closed: the residual congruence is clopen, and division by $u$ is continuous on its domain. Put the states at times $0,\ldots,n$ and valid edges at $0,\ldots,n-1$. After averaging shifts, a fixed edge $i$ is outside that interval with probability at most $\min(1,|i|/n)$. Hence every weak limit gives the closed valid-edge set probability one at that $i$. Intersect over the integers. The intersection is closed, so it contains the entire support. Its compact projection contains the state marginal support; **every** such state admits a forward path at every length. On this support $N_m\ge1$ and $\log_2 f_m$ is finite. Stationarity follows by cancellation of the two end laws divided by $n$.

Write $a_r=H(D_r\mid D_1^{r-1})$ under the uniform maximizing path law. The state at any unpadded start is a function of the preceding columns, so the conditioned block entropy there is at least the sum of its $a_r$. For $n\ge m$ exactly $m(m-1)$ appearances are missing relative to multiplicity $m$ for each $r$. Each costs at most $k$. Revealing the shift label can only reduce conditional entropy. Thus the average law has block entropy given state at least
$$
\frac{m\log_2 M_n-km(m-1)}n .
$$
For a refining generating sequence of finite clopen state partitions, project each block indicator onto the partition spaces in $L^2$. The union of these spaces is dense in the state-measurable subspace, so the posterior vectors converge in $L^2$. Bounded uniform continuity on the finite simplex gives convergence of expected entropy. The decreasing infimum of these continuous finite conditional entropies is upper semicontinuous, the direction needed for the lower bound in the limit. One subsequence works for every fixed $m$.

For an invariant legal law put $a(m)=H(D_1^m\mid Z_0)$. In the chain rule for $a(n+m)$ the first state and $n$ columns determine $Z_n$; keeping just $Z_n$ bounds the second cost above by $a(m)$. Thus $\inf a(m)/m$ is a limit. It is affine since a binary mixture label costs at most one bit before division by $m$, and upper semicontinuous by the infimum formula. The support bound $a(m)\le\mathbb E\log_2 N_m\le\log_2 M_m$ gives maximum rate exactly $b$; $M_{n+m}\le M_nM_m$ by (3). Its maximizing set is a compact face. Successive maximization of continuous determining cylinder probabilities leaves nested nonempty compact faces with one common law. Any invariant event of intermediate mass splits this extreme law, a contradiction. At this law $a(m)\ge mb$ for each $m$; subtract $m\log_2\beta_k$ from the support bound to obtain the second half of (4).

## 2. Lemma 2, part 1: no future information for free

**L112–132, (7)–(8).** By (2) the current shape $U/U'(0)$ equals $Y_{P_J}$ modulo $9^J$, also after differentiation. A new slope is $U'(s)$ since $b_s'(0)=u$. At precision $J$ the relative log angle therefore updates by translation determined by the pair past and new symbols. This is bijective in the old angle. The entire past at the new time contains the old past and the traversed symbols, so the two conditioning sigma fields, including the corresponding angle, coincide. The derivative chain rule over $m$ steps adds to $T_m$ just the normalized word-derivative log ratio determined by $V_m$. The last $m$ columns there are $V_m$, giving $H(T_m\mid V_m)=A'_m$. Shortening the inputs to $V_j$ changes them by multiples of $9^j$, so $T_j$ is the reduction of $T_m$ and is determined by $(X_j,V_m)$.

Stationarity and the conditioning equivalence give
$$
mH(V_1\mid\mathcal P,c_J)=H(V_m\mid\mathcal P,c_J)
\in[mh-JQ,mh].
$$
Without the angle the one-step cost is $h$, by the decreasing finite-past conditional entropies and their Cesàro mean. The loss from revealing $c_J$ is at most its entropy. Divide by $m$ and let $m$ grow **at fixed $J$**. Equality now holds at every length. Increasing $J$ gives the full-angle statement by the projection argument of point 1 and equality in conditional entropy. In particular $I(X_m;V_m)\le H(V_m)-mh=o(m)$. No ergodicity or independence of hidden maps is used here.

**L134–152, (9).** Fix $L\mid m$, $t=j+L$, on the indicated grid. Write $E_j=I(c_t;V_m\mid X_j,P_t)$. The exact ledger is
$$
\begin{aligned}
A'_m&=H(T_m\mid V_m)-H(T_0\mid V_m)
=\sum_j H(T_t\mid T_j,V_m)\\
&\ge\sum_j H(T_t\mid X_j,V_m)\\
&=\sum_j\{G_j+H(c_t\mid X_j,P_t,V_m)\}\\
&=\sum_j\{G_j+A'_t-A'_j+D_j-E_j\}.
\end{aligned}
$$
The initial term vanishes, and nesting accounts for the final term exactly once. The inequality uses determinacy of $T_j$, not of $X_j$ from $T_j$. After revealing $P_t$, translation by $F_t$ costs nothing. Since $c_j$ is a reduction of $c_t$,
$$
H(c_t\mid X_j,P_t)=H(c_t\mid P_t)-H(c_j\mid P_t)
=A'_t-(A'_j-D_j).
$$
Also $J_j=I(P_t;V_m\mid X_j)+E_j$. Consequently
$$
0\le\sum_j(D_j+G_j+J_j)\le2\sum_j J_j
=2I(X_m;V_m)=o(m).
$$
This uses $X_0$ trivial and nesting of $X_j$. The full $V_m$ is retained throughout.

## 3. Lemma 2, part 2: the finite-table argument

**Information tails, L156–167.** For the observed next symbol, the second moment of its conditional information is bounded by the supremum of $\sum p_i(\log_2 p_i)^2$ on the four-symbol simplex. The information of an observed block conditional on the infinite past is a sum of translates by the conditional chain rule. In the two-sided symbol space the shift is unitary; the orthogonal complement of the closure of its coboundaries is the invariant subspace. Averages telescope on coboundaries and have norm at most one as operators. Thus the averages converge in $L^2$ to the constant $h$ under **symbol** ergodicity. The inverse shift has the same invariants and reversed blocks the same entropy, so this works backwards as well.

For $0<\eta<h-1$ the expected top-$2^R$ mass is bounded by the probability of observed information less than $(1+\eta)R$ plus $2^{-\eta R}$. The reverse top-one mass obeys the same bound. Maximal set mass is convex, so coarsening conditioning preserves the upper estimates. Forward use (8) in its full conditional-law form. Backward, $P_j$ is part of the later signs relative to the nearest $R$ older columns. Adding $c_j$ can matter: $D_j$ is exactly the mean divergence in bits of the posterior of $B$ from its $P_j$-only law. Merging the positive-difference set and its complement lowers divergence by log-sum; binary divergence has curvature at least $4/\ln 2$ in the first probability. Hence mean total variation is at most $\sqrt{(\ln 2)\overline D/2}$ over the random grid and states. Here $\overline D=(L/m)\sum D_j=o(1)$ at fixed $L$.

Stationarity alone would be insufficient for the information tails: mix equal weights of identical fair lanes and independent fair lanes, using stationary map lifts and identical maps in the first component. Such lifts follow by shifting fair trajectories. The symbol rate is $3/2$ but $A'_m\le1+(m-1)Q/2$ by revealing the component. This does not affect §7.3: there the pair symbols themselves are i.i.d.

**Analytic comparison, L104–110, (6).** For $v_3(w)\ge2$ every later log term has valuation $i v_3(w)-v_3(i)>v_3(w)$ for $i\ge2$. The convergent product identity and this valuation make log an isometry to the additive group on these units, onto at finite precision by counting. Cancel the common inner suffix derivative. At the differing signs the normalized derivatives are $1\pm ux\bmod81$. An older derivative at $b_s(x)$ varies coefficientwise by multiples of $81$ since its nonconstant coefficients and the branch variation each supply a factor nine. Divide the resulting ratio by its constant term: it is $1\pm2ux+81E(x)$ with $E$ integral restricted. Factoring the difference at two inputs gives valuation exactly $2+v_3(x-y)$; the length-$a$ suffix adds $2a$. A constant unit normalization drops out. This proves (6), including with distinct older maps.

**Centering, L163–175.** For fixed $P_j$ choose one extension $P_t^0$. Both normalized shapes in each lane reduce to the same shape through $j$ by (2). Thus
$$
K(B,v)=9^{-j}\big(F_t(P_t,V_t)-F_t(P_t^0,V_t)\big)\pmod {9^L}
$$
is well-defined. Changing a lane input beyond $L$ changes this difference of log derivatives by valuation at least $2(j+1+L)$ by (6), or by zero change for identical histories. This justifies the notation $v=V_L$ **after** subtraction; the individual uncentered corrections need not truncate this way. With representatives fixed, subtract $c_j+F_t(P_t^0,V_t)$ from $T_t$ and divide by $9^j$. This is a bijection on the relevant residue class at fixed $(X_j,V_m)$, yielding $Z=z+K(B,v)$. Now
$$
\begin{aligned}
I(B,z;v\mid X_j)&\le J_j,\\
I(B;Z\mid X_j,v)&\le I(B;V_m\mid X_j,v)+I(B;Z\mid X_j,V_m)
\le J_j+G_j .
\end{aligned}
$$
The first line uses recovery of $(B,z)$ from $X_t$ given $X_j$; in the second, $v$ is a function of $V_m$ and the last summand equals $G_j$. The domain of the table has $4^{2L}$ entries and its range has $9^L$ values regardless of $j$.

**Rigidity, L177–185, (10).** At zero information the support factors between $(B,z)$ and $v$. Given $v$, all supported $b$ give the same translated law $\rho_b+K(b,v)$. For each $b$ choose $b'$ differing among the nearest $R$ columns. Choose a lane with minimum common inner length $j+r$, $r<R$. Among more than $2^R$ supported future prefixes, two must agree in the other lane through $R$ and differ in this lane after $s<R$ common symbols. Their input difference has valuation $2s$. In the rectangle the reference cancels. After dividing by $9^j$ the selected contribution has valuation $2(r+1+s)$; the other is zero or has valuation at least $2(r+1+R)$. Thus agreement through $L$ in the other lane is unnecessary. If one allowed both lanes to change at the same position, identical contributions could cancel.

The two translation identities give invariance of $\rho_b$ under this rectangle. Its order in the additive group is exactly $9^{L-r-1-s}\ge9^{L-2R+1}$. At $j=0$ the division is by one; the generator still lies in $9\mathbb Z/9^L\mathbb Z$, consistent with the low digit of the angle being fixed. Each occupied coset has uniform conditional mass, hence entropy at least $(L-2R)Q$.

**Limits, L187–192.** Fix small $\delta$, then $R$, then $L>2R$. On the random grid the two maximal masses are both at most $1/2$ except with probability at most $4\delta+o(1)$. These are closed constraints that imply both required support conditions. For any entropy tolerance $\epsilon>0$ there is a positive information tolerance uniform on these constraints: otherwise a fixed occurring table and convergent probability vectors give a zero-information counterexample by continuity of finite entropy, including at zero atoms. Markov's inequality discards a further $o(1)$ at this fixed tolerance. Since
$$
\sum_j H(z\mid B,X_j)=A'_m+\sum_jD_j,
$$
the lower rate for multiples of $L$ is at least $(1-4\delta)((L-2R)Q-\epsilon)/L$. Consecutive $A'$ increments lie in $[-2,Q]$, so the same liminf bound holds over all lengths. Send $\epsilon$ to zero, then $L$ to infinity, then $\delta$ to zero with $R$ reselected for each $\delta$. The upper bound $(m-1)Q$ finishes (5).

## 4. Lemma 3: the cost is a mean logarithm

**L196–207, (11).** Given $P_m$, absorb the second slope by permuting frequencies. The remaining multiplier is the first slope divided by the second. Neither shape needs to belong to $\mathcal C$: $Y_P$ is a unit dilation of $U_P\in\mathcal C$, preserving each shell sum. A depth-$l$ frequency is $9^{m-l}h$ with $9\nmid h$. Reduction $G_m\to G_l$ has constant fiber size $9^{m-l}$. A stabilizer must satisfy $g=1\bmod 3^{2l-v_3(h)}$. Its size in $G_l$ is at most three, also for $l=1$. Thus an orbit has at least $9^l/27$ elements. Average one factor on this orbit, then sum the other over the shell. This gives
$$
\mathbb E_{\rm unif}J\le1+27\sum_{l=1}^m9^{-l}H_b(l)^2 .
$$
For the conditional law $\rho$ the exact comparison is
$$
\mathbb E_\rho\log_2 J+H(\rho)-\log_2|G_m|
\le\log_2\left(\frac{1}{|G_m|}\sum_{\rho(g)>0}J(g)\right)
\le\log_2\mathbb E_{\rm unif}J.
$$
There is no division at zero mass. Upon averaging over histories the entropy cost is $(m-1)Q-A'_m=o(m)$. For every fixed real $b>0$ and $\epsilon>0$, all depths satisfy $H_b(l)\le C_\epsilon 2^{(p_b+\epsilon)l}$ by the limsup definition. The sum costs at most a constant times $(m+1)2^{m\max(0,2p_b+2\epsilon-Q)}$. Taking upper rates and then $\epsilon\downarrow0$ proves (11), including the zero-exponent boundary. This does not bound the true arithmetic mean of $J$.

## 5. Theorem 4: no circular rate estimate

**L67–73, 209–222, (12).** Orthogonality gives signed $f_m$ as a Fourier sum with unit target phase and conjugation in negative lanes. Hölder bounds it by $H_k(m)$. With balanced signs, identical maps and target zero give equality at each depth. The compact maximum is attained since finite residues are locally constant. Splitting paths at a fixed depth bounds the next count by the maximum at the actual updated states. Thus $H_k$ for even $k$, $B_k$, and $A_k$ are submultiplicative; appending the same number of columns preserves simultaneous recurrence. Target averaging gives the lower bound one for the normalized maxima.

Consequently the balanced unnormalized rate is $b=k-Q+p_k$ **before** any estimate on $p_k$. Under the strict hypothesis of (12), $b>k/2$. For any fixed pairing, the sum of pair rates dominates the joint rate by block entropy subadditivity and passage to limits for finitely many stationary processes. One fixed pair has rate above one, and its symbols are an ergodic factor of Lemma 1. No pair is selected as a function of $m$ or the state. Hölder with exponents $k/2,k,\ldots,k$ at the actual residual and (4) give
$$
mp_k\le\mathbb E\log_2 f_m
\le (2/k)\mathbb E\log_2 J_{k/2}+(1-2/k)\log_2 H_k(m).
$$
Use (11) on the pair and the already existing limit on the rightmost term. Subtracting $(1-2/k)p_k$ leaves (12). No maximum is passed through a limiting expectation.

Separation of the $2^m$ residues gives $H_2(m)=9^m/2^m$. Matching the words in $r$ pairs gives $p_{2r}\ge\max(0,Q-r)$. Any strict excess at four is bounded by $2p_2-Q=Q-2$. Cauchy–Schwarz at each map and depth gives $H_3\le(H_2H_4)^{1/2}$, so $p_3\le Q-3/2$. Any strict excess at six is bounded by $Q-3>0$. At eight the antecedent holds already at zero since $Q<4$, and $2p_4-Q=Q-4<0$. This proves the four asserted rates in order. Since $1\le A_8\le H_8$, $\Theta_8=1$. The threshold on pair entropy really is strict: identical fair lanes with identical maps have rate one and angle zero.

## 6. Steering and exchanges

**Jets and escape, L268–275.** After a first update write $U=(1+uh)x+u\sigma x^2/2\bmod81$. Centering $U(b_s)$ and dividing by $u$ gives $(h',\sigma')=(h+\sigma s,s)\bmod9$; higher terms vanish at this precision. The required plus count is $(k+t)/2\bmod9$. For two choices of the same actual count the linear sign sums cancel and the quadratic terms are constant, so the next index difference is $-\sum h_i(s_i-\tilde s_i)/2$. At nine the root common-argument sum is $9x$, nonconstant even though zero modulo nine. After a mixed column its quadratic coefficient is $u(2r-9)/2$ modulo 81, nonzero for $1\le r\le8$. A nonconstant restricted series cannot be constant on the infinite coded set: translate at an accumulation point, where the first nonzero term eventually dominates; translation back is invertible. This also applies after common pure compositions. If no mixed opportunity could be reached, both common choices would remain legal forever and every common tail would give the same target. This contradicts nonconstancy. No uniform escape time or escape from arbitrary nine-lane limit states follows.

**Controller, L277–285.** Equal-to-equal and opposite-to-opposite preserve $z=(h_i-h_j)/2$. Parked equal pairs plus at least one singleton realize every filler count since consecutive intervals start two apart. At nine first make the working pair equal by the majority sign, waiting through pure choices as necessary. At ten a split or either equal sign can be prescribed since the ranges $[1,9],[0,8],[2,10]$ each cover all residues.

Splitting from equal with the specified orientation adds $\tau$, giving $z_0$. Closing from $(o,-o)$ at $\tau o$ adds another $\tau$. At nine the only blockade is $j=\tau o\bmod9$; even at $j=0$ either closure works. In a blockade split again with new orientation $\tilde o$, retaining $z_0$. With identical fillers the two next indices are $b-\tilde o z_0$. If both closures fail, subtraction gives $-2z_0=2\tau$, or $z+2\tau=0$, the excluded destination. Removing zero from the step-two cycle leaves a connected path, and zero can be left. Pure waits while parked preserve both values.

Park bank and spare at $1,2$. The two choices splitting the spare separate the next indices by four; $\{8,0,1\}$ cannot contain both. For a representative in $[2,7]$ split both, orient the bank to reach $2$ and keep the spare opposite at $1$ or $3$. Varying its orientation changes the index by $2$ or $6$ up to sign, so a nonzero index is available. Subtract a feasible outside plus count from this representative to leave $1$ through $6$ in seven lanes. For any target in that core residue ball, split the opposite bank, retaining its value $2$, and fill the other five lanes. The next alternatives differ by four; **the core's** forbidden set $\{7,8,0\}$ cannot contain both. Induction covers the entire ball. Therefore one fixes the outside first column, plans the outside tails and only then solves for the baseline core, including its first column.

**Generator, L289–297.** The fixed points of $S,T$ reduce to $1$ modulo nine and $b_-(\zeta)$ reduces to $-1$. The derivative expansions give $L=1+u$, $D=(1-u)^2=1-2u$ and $D/L^2=1-4u$ modulo 81. For $n=3a+2\cdot9^{a-1}$ the shortest plus tail has length $a+2$. In the chain rule for $T^r S^{n-2r}$, after $a$ iterates the $S$ orbit is fixed to precision $a$, and $T^i\xi$ is likewise fixed for $i\ge a$. The incoming derivative therefore has the same value modulo $9^a$ for all these $r$. Increasing $r$ adds one factor $D$ and removes two $L$ factors. The log of their ratio has valuation two, so it generates the group of order $9^{a-1}$, trivial for $a=1$. This visits each slope once. The last $a$ letters fix the normalized shape by (2).

**Switches, L299–311, (14).** Tuning to slopes $1+u^{r_i},1$ with common shape $x\bmod9$ gives the required map difference coefficientwise. The time step $n_{i+1}-n_i=1+L_{i+1}$ forces
$$
r_i-r_{i+1}=1+L_{i+1}-(j_{i+1}-j_i)>0.
$$
The backwards recursion is finite, albeit very large. At the last event $N-n_{\rm last}=(m+1)-(m-1)=2$, so every prescribed split occurs before the end.

If two maps differ by $9^a E$, the difference after a common update is $9^a(E(b_s(x))-E(s))/u$. Every centered term contains $u$; hence no precision is lost. Work in planned order: exchanging at a previous event changes each incoming map there by a multiple of $9^{r_{\rm prev}}$. Subsequent identical planned updates preserve this precision. Induction over exchanges gives errors divisible by $9^{r_i+1}$ before event $i$ and by $9^m$ at the end. Earlier centers remain fixed when comparing two schedules differing just at $i$. Later switches do not change the first signs of the two suffix arguments $x_+,x_-$. The change in summed centers is
$$
u^{n_i}(U_1-U_2)(x_-)-u^{n_i}(U_1-U_2)(x_+)
\equiv -2u^{N+j_i}\pmod {9^{N+j_i+1}} .
$$
All schedules are therefore compatible through $N$ with the **same** target and core; compatibility at earlier depths follows by reduction. In the residual the sign reverses, giving $+2u^{j_i}$ to the precision shown after division by $u^N$. At digit $j$ the nine choices of how many of eight switches to turn on give steps $2d^j\bmod9$, a unit. Higher carries are immaterial since later groups preserve every lower digit. This proves exhaustion without assuming the original core can accommodate arbitrary outside changes.

## 7. From moments to actual fibers

### 7a. The shell estimate and the direct upper route

**L228–236, (13).** Condition on the extra $i$ letters and the second $m$-word $V$. Discard prefix phases by the triangle inequality. The remaining transform has shape $Y_V$, with frequency $hd^{2m+i}$ times the final normalized slope. For two hidden words with common inner length $a<m$, their $V'$ factors cancel. By (6), if slope equality holds at two inputs then those inputs agree modulo $9^{m-a-1}$. There may be **no** such input. At $a=m-1$ the bound is one, not an assertion that all slopes match. For instance, in the asymmetric polynomial tested below, $d=2,m=2$, incoming history $(+,-,-)$, hidden words $(-,-),(+,-)$ give slope rows $(73,37,1,37)$ and $(1,46,10,46)$ modulo 81 in lexicographic $V$ order. No entry matches. The other pair $(-,+),(+,+)$ matches everywhere.

Separation of prefixes bounds the probability by $2^{-(m-a-1)}$. Hence the averaged squared slope mass is at most
$$
2^{-m}+\sum_{a=0}^{m-1}2^{-a-1}2^{-(m-a-1)}=(m+1)2^{-m}.
$$
Jensen cubes the nonnegative transform bound inside the average. Conditional Cauchy–Schwarz on the slope sum then bounds the cube by the average of $\sqrt{3H_6(m)\sum\rho^2}$; square and use Cauchy–Schwarz again. The factor is three, since a shell multiplier has valuation at most one, not the looser nine in R9-A (13). With $n=3m+i$ the sixth root gives every $\gamma<(1-p_6)/18$ positive, absorbing small lengths in the constant.

**L240–250, Theorem 5.** In the nine-lane witness, after revealing any two words and the state, the remaining seven have a single required sum. Inversion, six-factor Hölder and one trivial bound give at most $\beta_7^m H_6(m)$ completions. The pair's conditional entropy is at most its ordinary entropy. Taking rates gives $h\ge 2-p_6+p>1$ for every pair. At each shell frequency the geometric mean of the 28 quantities $(a_i a_j)^4$ over the first eight equals $\prod_{i\le8}a_i$, since each factor occurs seven times. The arithmetic mean dominates it. Reduction of old characters gives the exact disjoint sum
$$
\sum_{l=1}^m S_{ij}(l)=J_{ij}(m)-1.
$$
Even bounding the ninth factor by one, the density is bounded by one plus a constant times the sum of the $J_{ij}$. Each is at least one, so the logarithm costs at most a constant plus the sum of their logs. By (11) at $b=4$ these expectations are $o(m)$. Equation (4) forces $p=0$, giving the upper dimension by level covers without $p_8$.

### 7b. Uniform convergence and critical measure

**L254–258, 311, 341–355.** In the main route each new shell at $k\ge9$ is bounded absolutely by $C_\gamma 2^{-\gamma l}H_8(l)$ using one decaying factor and Hölder on eight. This is summable since $p_8=0$; at ten two spare factors give the stated squared decay. Uniform limits of the locally constant $f_m$ give joint continuity, nonnegativity and boundedness of $g$. On every fixed target ball their integrals eventually equal the projected probability, so $g$ is a density with integral one, not just a pointwise bound. This bounds $B_9,B_{10}$ and yields both remaining $\Theta$ values by averaging.

Compactness gives a single precision at which the oscillation is less than $1/2$. At the final baseline maps there exists a target with density at least one. Point 6 reaches this residue and the same map precision in planned order, so the new density is positive by permutation invariance. Finite conditioning passes to the limit as $g=\beta_k^{-1}\sum_{\rm compatible}g_{\rm child}$. Propagate positivity back to the specified starting target. Compactness now gives a positive minimum at the identity root for nine, and at all map tuples for ten. These are different assertions.

The child identity makes $\pi(P)=\beta_k^{-n}g(\mathbf U:P,t_P)/g(\mathbf U,t)$ consistent, assigning zero to incompatible words. Its paths satisfy every congruence, hence the exact equation. At either root the upper mass is $C\beta_k^{-n}$; conversely $N_n\le C\beta_k^n$. The former bounds the cost of any cover below by a positive constant since a set of positive diameter is contained in a cylinder of that diameter and points have zero mass. The latter bounds level-cover cost above. This yields uniform whole-fiber critical measure, and thus dimension $s_k$. Inside any occupied ball the same count bound gives the Assouad upper bound; a smaller global covering exponent would contradict positive critical measure. At a recurrent tuple a positive-density target exists by integration, giving the claimed maximum dimension at nine and ten.

### 7c. Local scales and lower obstructions

**L345–359.** At ten each occupied depth-$n$ ball is a scaled copy of an actual updated fiber. Uniform whole-fiber estimates there give bounds proportional to $9^{-ns_{10}}$. For $9^{-(n+1)}<r\le9^{-n}$, sandwich between the depth-$n+1$ and depth-$n$ balls, losing at most $9^{s_{10}}$ for closed balls. Endpoint conventions for open balls cost at most another fixed step.

At eight choose record lengths of $A_8$ if unbounded, or use $1\le A_8\le C$ otherwise. The mass of each fixed depth-$j$ cylinder under the extended maximizing words at $n\ge j$ is at most
$$
\beta_8^{-j} A_8(n-j)/A_8(n)\le C\beta_8^{-j}
$$
along the chosen lengths. At $k\ge8$ all residues are represented by plus counts, so extension is valid. The simultaneous recurrent set is closed as the intersection of closures of tails of common-length histories. Take a joint limit of tuples, targets and probability laws. Clopen compatibility passes to it and the mass bound gives the lower dimension. $A_8(m)=2^{o(m)}$ gives the matching upper bound by covers. This is attainment on the closure, not a root lower bound.

Below eight some residues are absent. More strongly, for $4\le k\le8$ the target $k$ times one coded point forces a singleton: the plus count in $[0,k]$ is unique modulo nine, and the diagonal continuation is available at each identical updated tuple. This rules out even a local definition testing only occupied balls at these positive exponents. Smaller arities have negative expected exponent.

At nine tune from successive actual prefixes to slopes $(1^8,-8)$ with one common shape modulo $9^m$, possible since $-8\equiv1\bmod9$. Concatenate $m$ common pluses after each tuning and take unbounded $m$. Fix **one** target, the sum of the resulting infinite tuple. At each tuned node all $2^m$ common words match modulo $9^m$. At every pure subprefix a common continuation exists, so the next plus count is zero modulo nine; only the two pure choices remain. Induction excludes any mixed competitor, and lifting makes all $2^m$ subballs occupied. Local lower mass at the parent and local upper mass at the children would imply $1\le C(2/\beta_9)^m$, impossible. This failure is compatible with uniform whole-fiber bounds.

### 7d. Independent lower dimension route without $p_8$

**L315–327.** Write $e_m=mQ-H(\text{sum mod }9^m)$ for four independent fair codes. Revealing individual prefixes instead of just the sum prefix reduces the conditional entropy of the next digits. Given those prefixes the next sum is translated and multiplied by a unit. This proves $e_{n+m}\le e_n+\mathbb E_Pe_m(\mathbf U:P)$. If $e_n\ge\eta n$ along a sequence of tuples, block at each offset $0,\ldots,m-1$; incomplete pieces cost at most $2mQ$ per offset and each complete start occurs once. Thus
$$
m e_n\le\sum_{i=0}^{n-m}\mathbb E e_m(\mathbf U:P_i)+2m^2Q.
$$
A common stationary limit of shifted fair histories has $\mathbb E e_m\ge\eta m$ for every fixed $m$ by continuity. Its pair-symbol marginals are i.i.d. fair, so point 3 applies without ergodicity of the map extension. Jensen under the sum law, orthogonality and Cauchy–Schwarz give
$$
e_m\le\log_2\int d_m^2\,d{\rm Haar}
\le\tfrac12(\log_2 J_{12}+\log_2 J_{34}).
$$
By (11) at four the expectation is $o(m)$, a contradiction.

**L329–335.** Put $M_m(t)=\sup\int d_m^{1+t}\,d{\rm Haar}$. On each positive sum-prefix cell the finer density factors as $d_n$ times the conditional tail density. The latter is a mixture of translated, unit-rescaled individual-prefix densities. Convexity of the power $1+t$ bounds its integral by $M_m(t)$, giving $M_{n+m}\le M_n M_m$. Empty cells contribute zero. At fixed $l$ finitely many laws occur and all give value one at $t=0$, so the right derivative of $\log_2 M_l$ is the largest $e_l$. Choose $0<\alpha<\gamma$, then $l$ with $\sup e_l<\alpha l/4$, then small $t>0$. Iteration with the finitely many remainders gives $M_m(t)\le C2^{\alpha tm/2}$.

At each $n$ condition on the actual fair prefix before applying Markov to the untrimmed depth-$l$ tail density. The prefix probabilities sum to one; there is no factor $2^{4n}$. The union cost is at most
$$
CK^{-t}\sum_{n\ge0}(n+1)^{-at}\sum_{l\ge1}2^{-\alpha tl/2}.
$$
Choose $at>1$ and $K$ to retain at least half in each group. Divide below each prefix by its **original fair mass**, not its surviving mass. Each violating ball retains nothing and each other ball can only lose mass. Thus the finite squared Fourier sum is bounded by $K(n+1)^a2^{\alpha l}$ by Parseval and mass at most one. The restrictions factor across the two independent groups even below fixed prefixes. Cauchy–Schwarz and (13) on the unrestricted ninth lane give shell bound $C_\gamma K(n+1)^a2^{-(\gamma-\alpha)l}$.

**L337.** Starting mass is at least $1/4$. For each fixed Fourier coefficient, finitely truncated removal tests use finitely many residues, even at equality with the cutoff. Omitted tests cost a uniformly summable tail, so each coefficient is continuous in the maps. The full shell bound then gives joint continuity in maps and target, and continuous prefix densities bounded by $C'(n+1)^a$. Apply point 6 with oscillation less than $1/8$ to this starting density. Assign the groups in planned order and begin restriction **at the reached node**, not before steering. The density there is positive. At subsequent prefixes use the restrictions inherited from that node, not fresh tests. Their finite measure decomposition gives the pointwise cylinder identity by continuity. The resulting fiber law has cylinder masses bounded by a constant times $(n+1)^a\beta_9^{-n}$, hence by $C_s9^{-ns}$ for every $s<s_9$. Restoring the finite entrance changes no dimension. Together with Theorem 5 and the obstructions, this proves $k_*=9$ independently of $p_8$ but does not remove the polynomial cost at critical dimension.

## 8. Full-class and symmetry audit

**L52–73, (1)–(3).** The coefficients in R7-A (4), lines 57–62, impose no relation between opposite branches beyond the displayed low terms. With $u=9d$, the divided difference of a branch is $u$ times a principal unit, and the two first residues are distinct. This proves the common-prefix metric. Substituting the branch as an integral series in $ux$ into an incoming map and centering gives degree-$i$ coefficient divisible by $9^{i-1}$ after division. The linear coefficient is $U'(s)\equiv1\bmod9$. These bounds give uniform tails, compact closure and coefficientwise continuity. For a length-$j$ word $P$, expand the older map at $P(0)$: all centered terms of order at least two contain $u^{2j}$ before division. The linear term gives the **current** slope times $Y_P$, proving (2). Centering each lane separately gives (3) without reflecting it.

For the rational specialization the first scaling gives $az+(1-a)/z$. Norms above one grow; norms below one escape or meet a pole. Boundedness at a unit requires $z^2\equiv1\bmod9$. The second scaling has $C^2=1-1/a$ with the principal root, and gives $a(x'-1/x')$. Solving the quadratic yields $uy\pm\sqrt{1+u^2y^2}$ with $u=1/(2a)$. Coefficient recursion divides only by two, so these branches lie in (1). Fixed rescaling of targets and distances does not change the exponents.

**Dependency check.** Equations (4), (7)–(10) use deterministic updates, symbol conditioning and the low-order derivative comparison (6). Equations (11)–(13) use unit permutations, absolute values and conjugation of a Fourier coefficient for a negative summand, never reflection of its coding law. The jets and generator in §7.1–7.2 need only the displayed first two nonconstant coefficients. Equation (14) swaps entire suffixes in one common system. The density, trimming and geometry arguments in §6–7 use independent codes, identical branches across lanes and permutations. In particular the coefficient $-8$ is a prescribed **slope**, not a negated lane. No step extends the proof to unrelated systems in different lanes.

**Where reflection is used, L14–38, 260.** Only in the symmetric setting does sign reversal give $\overline W(x)=-W(-x)$ and reflection of the fair output. In §1 this realizes balanced moments by all-positive recurrent tuples at zero: use repeated copies and their reversals along the same length sequence; Hölder gives the other inequality. R9-A (7), lines 170–173, states the needed cases $r=4,5$. A simultaneous all-plus limit agrees through depth seven up to unit dilation by (2). At a fixed output old characters are precisely those indexed by $9\mid h$, so cumulative moments persist, not necessarily their increments.

I recomputed the $A=5$ signal by propagating divided differences at depth seven and enumerating unordered four-multisets with permutation weights. Folding down one level divides each merged count by $16$ because each shorter four-tuple has that many lifts. The seven squared counts are
$$
70,\ 4900,\ 249328,\ 10141480,\ 349724824,\ 11058087568,\ 332353897048 .
$$
The resulting $E_m$ and differences match all rows 18–24. The integer bracket in lines 26–28 and $a_0^{112}<E_7<a_0^{113}$, $2^{111}<E_7^{25}<2^{112}$ hold. Together with the early-depth inequalities these exclude depths below 113 and 112 respectively, without certifying success there or any positive rate.

In M1 the centers of five $W$ and five reversed words cancel. The relative count is the balanced tenth moment by orthogonality. Every compatible descendant lifts; local bounds on this one fiber thus bound the counts by partition into subballs. Conversely a bound for all actual single outputs bounds tuple counts by Hölder; with the independently established lower bounds at ten this gives local regularity. This reflected identification is not asserted for (1) in general. As a negative control the verifier uses
$$
b_s(x)=s+z+s z^2/2+(2+s)z^3+(1+s)z^4,\qquad z=9dx,
$$
for which $b_+(1)+b_-(-1)=2u^3+2u^4$ is nonzero modulo $9^4$.

## Academic positioning

R10-A §8, line 363, attributes the invariant two-symbol dynamics and escape statement to Shilei Fan and Lingmin Liao, *Rational map $ax+1/x$ on the projective line over $\mathbb Q_p$*, Theorem 3(2). The inverse-branch calculation above supplies the setting directly. The ordered additive fibers, worst moment rates and three critical arities are the project's questions, not conclusions attributed to Fan–Liao. This isolated audit does not establish literature priority or independent publication acceptance.

## Required fixes and reproduction

**Required fixes: none.** The dead-end example refutes a stronger extension premise, not Lemma 1. At the endpoint of (13) the residue condition is necessary, not sufficient. Neither changes the proof.

From the workspace root:

~~~sh
python3 -B theory-exploration/round11/r10-a-specialist-audit/verify_r10_a_v2.py
~~~

Observed exit status **0**, final line `PASS: finite checks only`. The independent standard-library verifier uses integers and rational arithmetic. In addition to the signal it checks a 127-phase stationary ledger, 16,896 two-lane rectangles, orbit and collision bounds, controller cases, and four switch schedules across two adjacent digits at relative $N=1473$. That test starts after the first tuning, not at the start of the astronomical full schedule. A separate finite trimming test retains 3,018 of 4,096 paths. The executable tests do not establish the limiting statements, which rest on the arguments above.
