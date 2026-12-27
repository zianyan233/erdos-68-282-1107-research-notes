<!--
SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
-->

# R8-A · Task 044 · The lower side of the Fan–Liao transition

## 1. Verdict

[PROVED — PAPER] **There is no target with a strict global dimension drop at nine.** In fact, with $\beta_k=2^k/q$ and $s_k=\log_q\beta_k$, for every system (4) of R7-A, every odd prime power $q\ge9$ and every $k\ge q$,
$$
 \boxed{\quad \dim_H F_k(y)\ge s_k\ \text{for every }y,\qquad
          \dim_H F_k(y)=s_k\ \text{for Haar-a.e. }y.\quad}                 \tag{1}
$$
Thus $\inf_y\dim_H F_9(y)=9\log_9 2-1$. Even the **root counts** satisfy $N_n(y)\ge c\beta_k^n$ uniformly in $y,n$. For $k\ge q+1$ the same lower count holds from every normalized history, with the same constant across histories. At $k=q$ this all-target count assertion is at the root, not at every history. Constants here may depend on the system and $k$.

[PROVED — PAPER] At $q=9$, combining a second-jet renewal bound with an exact-shell version of the R7-A pressure argument gives
$$
  9\le k_*\le k_{\rm reg}\le 24,\qquad 10\le k_{\rm loc}\le24.             \tag{2}
$$
These bounds include the asymmetric structural class. At arity 24 there is no separate cost of eight support variables or even of one extra Fourier factor. The lower result (1) does **not** use the 24-factor certificate.

[OPEN] The primary **equality for all targets** remains unresolved. There is now only one possible direction of failure: **excess**, not deficit. Separately:

* $k_*=9$ is equivalent to excluding every such excess at nine. A nonempty exceptional set would be Haar null.
* $k_{\rm reg}=9$ remains open. The uniform positive result below is for a logarithmically enlarged gauge, not necessarily $\mathcal H^{s_9}$. Section 6 characterizes the uniform positive half by a recurrent upper-count test, and both halves by that test plus a root upper-count test. Failure of the first would force $\mathcal H^{s_9}=0$ for almost every target.
* $k_{\rm loc}=10$ remains open. By (1) and §6 only the **upper** descendant count at ten needs proving. R7-A §4 excludes nine for each parameter.
* No dependence or independence of these three exact minima on $a$ at nine is established. The exclusion of a drop, the infimum, the almost-everywhere dimension and the bounds (2) are parameter independent.

[PROVED — PAPER] The mechanism for (1) is **four plus four plus one** at nine. Random prefixes mix a finite derivative group at any *fixed* precision. This gives uniform high-probability bounds on the projected mass of four variables at all scales, not a worst-case bound on that mass. Restrict each four-tuple to a large closed subset; the ninth variable makes the restricted convolution continuous. Two freely programmable coordinates then realize all residual targets at any fixed precision while keeping the normalized outputs fixed to that precision. This last step is needed: having a continuous positive part of a density somewhere would not by itself settle arbitrary targets.

Labels govern the following text until changed. The tiers are [LEAN VERIFIED], [PROVED — PAPER], [PROOF CANDIDATE], [EXACT COMPUTATION], [CONDITIONAL], [CONJECTURE], [OPEN]. There is no Lean claim. Internal inputs: `round7/r7-A/report.md` (after its revision log) and `round7/r7-redteam/report_A.md`, especially the distinction between actual histories and their closure, and the hypotheses on the controller.

## 2. Normalized histories and a finite mixing lemma

[PROVED — PAPER] Write $q=p^e$, $u=qd$ with $d$ a unit. The two branches are
$$
 b_s(x)=s+ux+\tfrac{s}{2}u^2x^2+\sum_{i\ge3}c_{s,i}u^i x^i,\qquad
 s=\pm1,\quad c_{s,i}\in\mathbb Z_p .
$$
Use the fair coded law $\nu$ and the max product metric. Agreement for $n$ signs in each coordinate is a ball of radius $q^{-n}$ in the code space; this coding is isometric by divided differences. The fiber is the ordered sum fiber in these coordinates. For the admissible rational system use the R7-A §2 scaling, $A=qa$, $d=(2A)^{-1}$, $C^2=1-1/a$, $C\equiv1\bmod q$, $b_s(x)=ux+s\sqrt{1+u^2x^2}$, target $y/C$ in place of the unit-disk target $y$. The rational square condition is part of admissibility; the structural proof needs no such condition.

For a word $W$ (outermost first), put
$$
 U_W(x)=(W(x)-W(0))/u^{|W|},\quad
 U:W=[U\circ W]/u^{|W|},\qquad [f]=f-f(0).
$$
Let $\mathcal C$ be the compact coefficientwise closure of the $U_W$, including $x$. Its members have zero constant, linear coefficient $1\bmod q$, and coefficient of $x^i$ divisible by $q^{i-1}$. These follow by substitution and persist by uniform coefficient decay (R7-A §4, audit M3). The updates preserve $\mathcal C$. Congruence coefficientwise modulo $q^a$ persists under every update: after centering, each nonconstant term has a factor $u^{|W|}$. We use a residual target $t$; under a product prefix $P$ of length $n$ the new target is $(t-\sum_i U_i(P_i(0)))/u^n$ when integral. More generally $F_{\mathbf U}(t)$ denotes the code fiber for $\sum U_i(X_i)=t$.

### 2.1. Rotation at fixed precision

[PROVED — PAPER] Fix $m\ge1$, $G_m=(1+q\mathbb Z_p)\bmod q^m$, and $Y_V=[V]/V'(0)$ for words $V$ of length $m$. After at least $m$ letters, with last $m$ letters $V$, an updated map has the form
$$
 U_{\rm now}\equiv \lambda Y_V \pmod {q^m},\qquad
 \lambda=U_{\rm now}'(0)\bmod q^m\in G_m.                                 \tag{3}
$$
Indeed the normalized outer map evaluated at $V(x)$ linearizes modulo $q^m$ after centering and dividing by $u^m$. Thus $(V,\lambda)$ has a finite transition: shift the window and multiply $\lambda$ by $Y_V'(s)$ at the next sign $s$. Here $b_s(0)=s$, $b_s'(0)=u$. Its stationary distribution is uniform on words times uniform on $G_m$.

We give the reachability detail, also used later. Put $S=b_+$, $T=b_+\circ b_-$, and let $\xi,\zeta$ be their fixed points. Define $L=S'(\xi)/u$, $D=T'(\zeta)/u^2$, $R=D/L^2$. As in R7-A (9),
$$
 L\equiv1+u,\quad D\equiv1-2u,\quad R\equiv1-4u\pmod {q^2}.
$$
Thus $R$ has order $q^{m-1}$ modulo $q^m$ by binomial lifting at odd $p$. From **any** current map, append a block
$$
 T^r S^{n-2r},\quad n=3m+2q^{m-1},\quad m\le r<m+q^{m-1}.                  \tag{4}
$$
The new slopes run through $G_m$ exactly once. To see it, the slope modulo $q^m$ is
$$
  L^{n-2r-m}\left(\prod_{i=0}^{m-1}\frac{S'(S^i0)}{u}\right)
 U'(T^r\xi)\prod_{i=0}^{r-1}\frac{T'(T^i\xi)}{u^2}.
$$
Indeed $S^j0\equiv\xi$ and $T^j\xi\equiv\zeta\bmod q^m$ for $j\ge m$. Consecutive slopes therefore have ratio $R$. All end windows equal $+^m$. Appending any prescribed $m$ letters next multiplies by a fixed unit independent of $r$. Hence a common power of the transition matrix is strictly positive. Its rows contain a common positive multiple of the uniform law, so iteration contracts total variation. In particular convergence to stationarity is uniform in the initial history. For independent coordinates take the product chain. **No mixing time uniform in $m$ is used.**

### 2.2. Entropy and a small positive moment

[PROVED — PAPER] Let $B=\lceil\log_2 q\rceil$; $2^B>q$. Write $\mu_{\mathbf U}$ for the sum law of $B$ independent outputs with arbitrary $\mathbf U\in\mathcal C^B$. Put
$$
 f_{\mathbf U,n}(z)=q^n\mu_{\mathbf U}(z+q^n\mathbb Z_p),\qquad
 E_n=\sup_{\mathbf U}\int\log f_{\mathbf U,n}\,d\mu_{\mathbf U}.
$$
Here use natural logs. Then
$$
 E_n=o(n),\qquad
 \forall\epsilon>0\ \exists t_0>0,C_0<\infty:\quad
 \sup_{\mathbf U}\int f_{\mathbf U,n}^{\,t_0}\,d\mu_{\mathbf U}
 \le C_0 q^{\epsilon t_0 n}.                                             \tag{5}
$$

For the first assertion consider a stationary window of length $m$. Condition on the $B$ words $V_i$ and compare two independent future tuples, using the **same** independent Haar multipliers $\lambda_i$ in (3) for both. If the minimum common prefix length over the pairs is $j<m$, one difference has valuation $ej$. Varying its multiplier uniformly on $G_m$ gives match probability at most $q^{-(m-j-1)}$ modulo $q^m$. The chance all common lengths are at least $j$ is $2^{-Bj}$. Thus the stationary average of $\int f_m\,d\mu$ is bounded by
$$
 (q/2^B)^m+q\sum_{j=0}^{m-1}(q/2^B)^j\le K_q=1+q/(1-q/2^B).
$$
Jensen gives mean entropy deficit at most $\log K_q$. Break $n$ into blocks of fixed length $m$. In the Shannon chain rule, conditioning the next sum block on the **individual coordinate prefixes** instead of only the preceding sum digits can only decrease entropy. Given the prefixes the block is an affine unit change of the normalized tail sum modulo $q^m$, including its carry. Hence its expected deficit is bounded in the limit by $\log K_q$ by §2.1. The initial blocks and final remainder cost $o(n)$ for fixed $m$. Thus $\limsup E_n/n\le(\log K_q)/m$ for every $m$.

For the second assertion set $J_t(n)=\sup\int f_n^t\,d\mu$. It is submultiplicative for $t>0$: condition on one sum residue, express the following block law as a mixture over product prefixes, and apply convexity of $x^{1+t}$ to its density. Multiply by the first block's density power and sum. Choose fixed $n_0$ with $E_{n_0}<\epsilon n_0\log q/2$. At this depth there are only finitely many residue laws (integer counts with a common denominator), so the right derivative of $\log J_t(n_0)$ at zero is $E_{n_0}$. Take small $t_0>0$ and iterate, absorbing the remainder. This proves (5); it is **not** an $L^2$ estimate on the full law.

## 3. Trimming two projections without losing dimension

[PROVED — PAPER] For any $k\ge 2B+1$, split the coordinates into two groups of $B$, one distinguished single coordinate and any extras. There are constants $a,C>0$ and, for **every** tuple $\mathbf U$ in $\mathcal C^k$, a submeasure of the fair product with the following properties:

1. Its sum density $g(\mathbf U,t)$ is jointly continuous, nonnegative, integral at least $1/4$ for each tuple.
2. Below any length-$n$ product prefix, divide out its fair mass $2^{-kn}$, center, and normalize by $u^n$. The resulting sum submeasure has continuous density at most $C(n+1)^a$, with no conditioning by the surviving mass.

For the single coordinate use the uniform shell decay proved in R7-A §7: for some $\gamma>0$,
$$
 |\widehat{U_*\nu}_l(h)|\le C_1 q^{-\gamma l}\qquad(q\nmid h).
$$
The characters are $e^{2\pi i h x/q^l}$ interpreted on residues. This input uses only the two-block comparison and a sufficiently high moment, not small-arity smoothing. Specifically R7-A bounds the $2r$ power at depth $3m+i$, $0\le i<3$, by $q(m+1)(qC_{2r}/2)^m$, with $qC_{2r}=\sum_{j\bmod q}|\cos(\pi j/q)|^{2r}\to1$. It applies to all our maps, including the closure.

Take $0<\eta<\gamma$ and apply (5) with $\epsilon=\eta/2$. Within one $B$-group delete a code tuple if for **any** $n\ge0,l\ge1$ its own actual group prefix $P$ of length $n$ and normalized future sum $Z_P$ satisfy
$$
 f_{\mathbf U:P,l}(Z_P)>K(n+1)^a q^{\eta l}.                             \tag{6}
$$
Here $\mathbf U:P$ denotes the coordinate updates. Given the prefix, the probability of this test failing (exceeding the bound) is at most
$C_0 K^{-t_0}(n+1)^{-a t_0}q^{-\eta t_0 l/2}$. Average over prefixes, choose $at_0>1$, then $K$ large enough for total deletion at most $1/2$. Each test is clopen at finite precision. Retain the restriction, **without** renormalizing. Apply independently to the two groups and do not trim the remaining variables.

Below $P$, with the fair prefix cost divided out, let $\omega$ be the projected restricted tail law of that group. Its density at depth $l$ is everywhere at most the right side of (6): a residue exceeding it under the untrimmed law has no survivors. Consequently by finite Parseval,
$$
 \sum_{h\bmod q^l}|\widehat\omega_l(h)|^2
 =q^l\sum_{z\bmod q^l}\omega(z+q^l\mathbb Z_p)^2
 \le K(n+1)^a q^{\eta l}.
$$
This remains true if previous or subsequent tests removed still more codes. Cauchy–Schwarz for the two groups, the single-coordinate bound and trivial estimates for extras give absolute product sum on the exact shell at most
$C_1 K(n+1)^a q^{-(\gamma-\eta)l}$. The summable shell bound proves both density assertions by finite inversion, including the uniform polynomial growth below prefixes. To see joint continuity at the starting node, truncate (6) to finitely many tests: each fixed Fourier coefficient is then locally constant in the maps. The omitted probability tends to zero uniformly by the summable test bounds. Thus each fixed coefficient for the full restriction is continuous, and the **full** restrictions have uniform shell tails. This order of limits does not assume shell bounds for the finitely tested laws.

If $g(\mathbf U,t)>0$, use the continuous subdensities $g_P$ of part 2 to assign compatible cylinders mass
$$
 \pi(P)=\beta_k^{-n}\frac{g_P(t_P)}{g(\mathbf U,t)} .                    \tag{7}
$$
The finite cylinder decomposition gives consistency everywhere by continuity. The resulting probability lives on the exact fiber and satisfies
$\pi(P)\le C(n+1)^a\beta_k^{-n}/g(\mathbf U,t)$. Thus that fiber has dimension at least $s_k$ and positive Hausdorff measure for gauge $r^{s_k}(1+\log_q(1/r))^a$ at small radii. The polynomial loss cannot just be discarded at the critical exponent.

## 4. Steering to a point of positivity

### 4.1. Free two coordinates

[PROVED — PAPER] At $k=q$ start at the actual root. At $k=q+1$ one may start from **any simultaneous history or limit of these**; for $k\ge q+2$ freeze the $k-(q+1)$ excess coordinates to $+^\infty$ first. Relative to stopping them at $+^N$, their tails contribute the fixed sum $\sum_{i>q+1}(U_i : +^N)(\xi)$, which we subtract from the depth-$N$ residual target. We claim that after finite choices two specified non-controller coordinates can run arbitrarily for as long as desired, with the others completing the sum. More precisely one may name the two lanes outside the four controller slots. The pair may be assigned to the same $B$-group.

Use the following R7-A §§2–3 facts. At a node write $j=(k+t)/2\bmod q$. A sign column with $r$ pluses is allowed exactly for $r\equiv j$. The second jet is $(1+uh_i)x+\tfrac u2\sigma_i x^2\bmod q^2$, $\sigma_i$ the previous sign, $h_i$ the sum of successive sign products. For two columns with the same actual count, exchanging $+,-$ changes the next index by $\pm(h_i-h_j)$ for the exchanged coordinates. Opposite signs continued by opposite signs preserve this difference, as do equal signs continued by equal signs.

For clarity, use only the **one-pair** start of R7-A, not $B$ bank pairs. At nine the latter start is unavailable. At $k=q$ there is always a return to a mixed opportunity: after a mixed column $\sum U_i$ has nonzero quadratic coefficient modulo $q^2$, since $2r-q\not\equiv0\bmod q$; at the root it is $qx$. Common pure composition preserves nonconstancy. If all futures were pure opportunities, every common tail would solve the same sum equation, impossible for a nonconstant restricted series on an infinite compact code set. No uniform waiting time in the closure is asserted. At $k=q+1$ a split or either prescribed equal sign of one working pair is always possible.

Here are the exact steering parameters. Park a bank pair with equal previous signs at $z=(h_i-h_j)/2=1$ and a spare at $z=2$ modulo $q$. The R7-A programming rule moves $z$ by $2\tau$, $\tau=\pm1$, whenever the destination is nonzero: split with the first orientation giving increment $\tau$, then close for a second $\tau$. If closure is blocked by a single minority slot, compare the two orientations of a further split with the same fillers. Both following closures blocked would give $-2(z+\tau)=2\tau\bmod q$, the excluded destination. Parked pairs stay equal; the remaining singletons realize the filler counts. Deleting zero from the step-two cycle leaves a connected path. This uses actual mixed returns at $q$, and just pair freedom at $q+1$. At $k=q+1$ a limit tuple in $\overline{\mathcal H}_{\rm sim}$ may mix empty ($x$) and nonempty coordinates. One compatible column puts every coordinate into the exact second jet modulo $q^2$ with $\sigma_i\in\{-1,1\}$.

Split the spare: the two next indices have circular separation 4, so one has distance at least 2 from zero. Split both pairs next, moving the bank to $z=2$. The spare now being split from $z=1$ or 3, the two next indices have separation at least 2, so one has distance at least 1. These inequalities use $q\ge9$. Thus we have opposite bank signs, difference 4 and $1\le j\le q-1$.

Keep a core of $q-2$ coordinates including this bank. Choose **one** column outside the core so the core must supply a count in $[1,q-3]$ (two outside slots at $q$, three at $q+1$). For each such core count split the bank and fill the others. The two orientations change the next **core** index by 4; the forbidden residues form just three consecutive slots. At least one orientation keeps the core in $[1,q-3]$, indefinitely. This is a whole one-digit ball in the core sum support, not just one path. Fixing the outside column suffices, since every later outside tail leaves this first core residue unchanged. After completing that column for any chosen baseline continuation, the two outside lanes are free in the sense needed below: plan their tails first, then complete the core, including its first column. When we later vary the two lanes, we will keep the core unchanged through the required matching depth.

### 4.2. Delayed exchanges

[PROVED — PAPER] Fix a precision $m$. From the situation above we can reach, at one common future depth, normalized maps identical modulo $q^m$ **in ordered lane coordinates** and residual targets exhausting $\mathbb Z/q^m$. A permutation of physical coordinates used to order the lanes is immaterial. The following construction specifies the timing, including the large tuning lengths.

Count depths from just after the fixed outside column. At each event time $n_i$ the two incoming lane maps $U_1,U_2$ of the baseline are tuned so that
$$
 U_1-U_2\equiv u^{r_i}x\bmod q^{r_i+1},\qquad n_i+r_i=N+j_i .            \tag{8}
$$
The list $j_i$ is $0,1,\ldots,m-1$ in order, **each repeated $q-1$ times**. The common final depth is $N$. To tune for $r$ use (4) at precision $r+1$ in both lanes, of common length $L(r)=3(r+1)+2q^r$. Both end windows are all plus; by (3) the common normalized shape is $x\bmod q$. The two slopes can be set to $1+u^r$ and 1, proving (8) from arbitrary incoming histories. Immediately after each tuning, the next letters are $+,-$ in lane order.

Schedule backwards: let $r_{\rm last}=m+1$ and set
$$
 r_i=r_{i+1}+1+L(r_{i+1})+j_i-j_{i+1}.
$$
Set $n_1=L(r_1)$, $n_{i+1}=n_i+1+L(r_{i+1})$ and $N=n_1+r_1-j_1$. Then (8) has the required timing, the $r_i$ strictly decrease and the last split fits before or at $N$. Plan the baseline forward and pad to $N$ arbitrarily. Use §4.1 to complete a baseline matching the given target through $N$, even exactly if desired. All remaining coordinates are now held fixed.

At each event we may exchange the incoming maps between the two subsequent lanes, equivalently swap the two entire remaining suffixes in physical coordinates. The total center so far is unchanged by relabeling. Earlier exchanges perturb the maps in scheduled order by multiples of $q^{r_i+1}$ at event $i$: each exchange costs precision $q^{r_h}$ with $r_h>r_i$ and all subsequent fixed-letter updates preserve congruences. Thus (8) still holds. Compare toggling event $i$ off to on with all other switches fixed. The two arguments of the maps start with $+,-$, and hence are $1,-1\bmod q$, regardless of later switches. The change of the sum center at depth $N$ is
$$
 -2u^{N+j_i}\pmod {q^{N+j_i+1}}.                                        \tag{9}
$$
This follows by evaluating $(U_1-U_2)(x_-)-(U_1-U_2)(x_+)$ and restoring $u^{n_i}$. All schedules therefore match to depth $N$. The ordered final maps agree modulo $q^m$ by the same congruence preservation. After division by $u^N$, each group of $q-1$ switches supplies all $q$ choices of one digit (step 2 is a unit), and later groups do not alter earlier digits. Greedy digit choice gives the claimed exhaustion. This is a finite, not efficient, control construction. It uses repeated slope tuning, not an inference that arbitrary local runs change global dimension.

### 4.3. Consequences

[PROVED — PAPER] Since $g$ is jointly continuous on a compact space, choose $m$ so equality of maps coefficientwise and of targets modulo $q^m$ gives oscillation less than $1/8$. At the baseline final maps some residual target has $g\ge1/4$ by its integral. Choose switches realizing that target modulo $q^m$. For $k\ge q+2$ the fixed shift from the frozen tails is harmless: §4.2 exhausts $\mathbb Z/q^m$ with the excess prefixes held at $+^N$. The reached point has $g\ge1/8$. Apply (7) there and restore the finite prefix. This proves the lower dimension statement for $k\ge q$: $2B+1\le q$ at nine and thereafter (check the jumps just above powers of two).

A finite successful prefix remains successful with $g>1/16$ in a neighborhood of the starting maps and target; compatibility through its depth is clopen. Reordering the final tuple can be fixed in that neighborhood. At $q$ cover the root target space, at $k\ge q+1$ cover the product of the compact simultaneous history closure and target space. Take a finite subcover. Thus the gauge lower bound from (7) is uniform in these respective senses. **Additionally**, at the successful node the unrestricted finite residue densities dominate the averages of $g$ on the same target balls. Uniform continuity gives a fixed positive lower bound for all sufficiently fine such balls. The prefix costs just $\beta_k^{-n}$ in the original density. Bounded prefix lengths and full lifting for the remaining bounded depths prove the uniform count lower bounds in §1.

For every $\varepsilon>0$, Haar averaging gives $\int N_n(y)\,dy=\beta_k^n$, so the targets with $N_n(y)>\beta_k^n q^{\varepsilon n}$ infinitely often are Haar null by summation. Level covers give the other half of (1). More precisely the set with dimension at least $s_k+\delta$ has dimension at most $1-\delta$ for $0<\delta\le1$: eventually $N_n\ge\beta_k^n q^{(\delta-\varepsilon)n}$ there for any $0<\varepsilon<\delta$, and at most $q^{n(1-\delta+\varepsilon)}$ residues can do this. Take the countable union over starting depths, then $\varepsilon\downarrow0$. In particular there cannot be persistent full-mixture bias of the R7-A §8 type producing a deficit, including along a proposed periodic minimizing construction.

## 5. An upper estimate at nine and exact contraction at 24

### 5.1. Second-jet Fourier renewal

[PROVED — PAPER] Here $q=9$. Use $k$ independent outputs. For even $k$ we also need the R7-A moment
$$
 H_k(n)=\sup_U\sum_{h\bmod 9^n}|\widehat{U_*\nu}_n(h)|^k
$$
with $U$ any integral restricted series reducing coefficientwise to affine of unit slope modulo 9. It is a scaled match probability. After removing constants and dividing by the common leading unit, negative copies can be written as $-U(-x)$ applied to the reflected system $-b_{-s}(-x)$ (with the same normalization of $U$). Thus all coordinates have leading slope 1 modulo 9 and the same $u$, with possibly different higher coefficients. After one column all maps have the jet
$$
 U_i(x)\equiv (1+uh_i)x+\tfrac u2\sigma_i x^2\bmod 9^2,\qquad
 h_i'=h_i+\sigma_i s_i,\quad \sigma_i'=s_i.
$$
Indeed for arbitrary initial output the old correction to linearity affects only the new slope at this precision. A first column costs a bounded factor. The following argument also works directly for unsigned counts, including odd $k$.

Write $T$ for the **positive linear** operator that sums over compatible sign columns with factor $9/2^k$, updating the actual maps and carry. Thus $T^n1$ is the normalized count. With $b_i=(1+s_i)/2$, $r=\sum b_i$ and $j=(k+t)/2\bmod9$ represented in $[0,8]$, $r\equiv j$ and
$$
 j'=b-\sum_i h_i b_i-g_0(r-j)/9\pmod9,\qquad g_0=d^{-1}\bmod9,            \tag{10}
$$
where $b$ is independent of the column. This follows by substituting the jets in the residual update. The **integer wrap** $(r-j)/9$ cannot be omitted, even at $k=9$. Define $c_l=|\cos(\pi l/9)|$, and
$$
 D(j)=T1=9\,2^{-k}\sum_{r\equiv j\bmod9}\binom kr .
$$
The normalized Fourier coefficients of $D$ have moduli $c_l^k$. Write $E(x)=\exp(2\pi i x)$. Using the positive exponential convention $D(j')=\sum_l\widehat D(l)E(+l j'/9)$, keep the zero frequency **exactly** as $D(j)$. At $l\ne0$ insert
$9\mathbf 1_{r\equiv j}=\sum_{v\bmod9}E(v(r-j)/9)$ and use the wrap phase $E(-l g_0(r-j)/81)$, extended to all columns before factorization. The fair independent bits give
$$
 TD\le D+ \sum_{l=1}^4 2c_l^k\sum_{v\bmod9}
          \prod_i f_l(v-lh_i),\qquad
 f_l(x)=|\cos(\pi(x/9-lg_0/81))|.                                      \tag{11}
$$
Opposite signed frequencies pair by conjugation. This retains cancellation within each complete column sum before taking absolute values.

For a nonnegative vector $f$ on nine residues let
$$
 Q_{l,t}f(x)=\tfrac12\sqrt{(a-b')^2+4c_t^2 ab'},\qquad
 a=f(x-l),\quad b'=f(x+l).
$$
Applying $T$ to a product in (11) costs at most a sum over $t\bmod9$ of the same products with $Q_{l,t}f$ substituted. Indeed Fourier-expand the count constraint just once and average each new sign; $\sigma_i$ merely interchanges the two terms of the complex average, leaving its modulus unchanged. No independence conditioned on a carry has been assumed. Iterate **four** times. Hölder in the common translate $v$ bounds the sum of each resulting product by $\sum_x f_{\rm new}(x)^k$. Therefore
$$
 \begin{split}
 B_k(g_0)&=\sum_{l=1}^4 2c_l^k
       \sum_{t_1,\ldots,t_4\bmod9}\sum_x
        (Q_{l,t_4}\cdots Q_{l,t_1} f_l(x))^k,\\
 T^5D&\le T^4 D+B_k(g_0)\,1,\qquad T^6D\le T^5D+B_k(g_0)D .
 \end{split}                                                           \tag{12}
$$
In particular $T^n1\ll_k \lambda^n$ whenever $\lambda>1$ and
$\max_{g_0}B_k(g_0)\le(\lambda-1)\lambda^5$, by positive iteration and induction on $n$, bounding finitely many initial norms. This is an infinite-depth estimate. It gives $H_k(n)\ll_k\lambda^n$ for even $k$ by the signed reduction, with the implied constant independent of the initial output.

[EXACT COMPUTATION] The verifier bounds (12) from above for every unit $g_0$; reflection $x\mapsto-x$ identifies $g_0$ with $-g_0$. Columns three and four are integer enclosures after multiplication by $10^6$ (upward on the left, downward on the right).

| $k$ | $\lambda$ | upper $10^6\max B_k$ | lower $10^6(\lambda-1)\lambda^5$ |
|---:|---:|---:|---:|
|8|1.931|24812381|24995455|
|9|1.768|13197508|13266993|
|10|1.633|7296585|7350800|
|12|1.422|2434803|2453637|
|18|1.090|136855|138476|
|22|1.022|24237|24528|

[PROVED — PAPER] To check the enclosures: Machin's identity $\pi=16\arctan(1/5)-4\arctan(1/239)$ follows by tangent addition with the angle in the correct quadrant. The script brackets each arctangent by alternating partial sums, then applies cosine bounds on $[0,40\pi/81]$ using truncations with 12 and 13 terms (the omitted terms decrease). Reflection supplies all absolute cosines needed modulo 81. The grid is $10^{-12}$. For $a,b'$ in intervals use their minimum and maximum possible absolute difference and lower/upper products separately in the radicand. Integer square roots are rounded outwards. Powers and the final comparison use integers and fractions only.

In particular at nine this already brackets every dimension between $s_9$ and $s_9+\log_9(1.768)$. At eight the diagonal obstruction still holds, and at ten $\lambda=1.633$ is not a uniform upper count independent of depth. One additional consequence at nine: the exceptional dimension bound in §4.3 can be intersected with $1-2\delta+\log_9(1.090)$, by averaging squared root densities (Parseval, the 18th moment) in the same argument. A negative upper bound signifies emptiness.

### 5.2. Contract the actual shell, not the whole moment

[PROVED — PAPER] Use $n=N+m$ with $N=12m+i$, $0\le i<13$. For fixed output $U$ the exact shell sum of 24th powers is the **difference** of its depth $n$ and depth $n-1$ moments, not a difference of suprema. In the signed match, condition on $N$ letters in each coordinate. Both moments have the same prefix indicator and factor $9^N$. Suffix inversion in their difference leaves exactly $9\nmid h$ modulo $9^m$; no low-shell term remains. We claim the uniform upper bound
$$
 C(m+1)^4 H_{22}(N)(3/8)^m H_{12}(m)^2 .                               \tag{13}
$$

Here are the details using R7-A (12)–(15). Bound the absolute product of suffix coefficients by the average over distinct pairs of the product of their 12th powers (AM–GM). With the pair's prefixes fixed the prefix constraint on the remaining 22 has probability at most $9^{-N}H_{22}(N)$ by inversion and Hölder, even for unbalanced signs. Thus the two selected prefixes average independently. For each, after $i$ extra letters, use four triples of length-$m$ blocks $G_j L_j V_j$. Freeze everything except the four $L_j$. The suffix is a scalar slope $c$ times the output $Y_{V_4}$ as in (3), allowing a unit normalization in $c$. The expected collision probability of the conditional slope distribution modulo $9^m$ is at most $C(m+1)^4(3/8)^m$.

Specifically, compare two draws of the $L_j$. The guards make the derivatives of the intervening $V_j$ cancel modulo $9^m$ in the ratio. The four remaining ratios use independent inputs $V_j(0)$, since a length-$m$ block erases dependence of its output modulo $9^m$ on its input. A shared suffix of length $h_j$ of two hidden words delays the ratio test to digit $h_j+1$ by R7-A (12): cancel the common suffix derivative, then at the unequal signs the quotient has linear coefficient of valuation $e$ and all higher terms divisible by $q^2$, up to a unit. Thus every active ratio supplies a new fair unit-separated digit, conditionally on previously exposed input signs. For $v$ active ratios, multiplication by the other units and Fourier–Hölder give the bound $C_v=9^{-1}\sum c_l^v$ for a specified product digit ($C_0=1$). With $r_j=\min(m,h_j+1)$ the delay vector costs at most $2^{4-\sum r_j}$; $C_v\le 2^{4-v} C_4$ by moment log convexity and $C_1\ge1/2$. The missing active tests number $\sum r_j$, canceling that cost up to a constant. Finally $C_4=3/8$ and there are at most $(m+1)^4$ vectors.

On each unit orbit of shell frequencies, scalar multiplication of a point mass by this slope law has squared counting norm at most 9 times its collision probability (the stabilizer has size at most 3). The triangle inequality against the 12th powers, whose sum is at most $H_{12}(m)$, then Jensen over the frozen data, give the same squared-norm bound times $9H_{12}(m)^2$. Cauchy–Schwarz between the independent selected prefixes gives (13). This derivation is why unequal lifts of the system parameter, or partial 3-conductors, do not require a heuristic independence approximation.

[EXACT COMPUTATION] The exponential factor per $m$ in (13) is at most
$$
 \rho=\tfrac38(1422/1000)^2(1022/1000)^{12}
 =\frac{480741105469095117460133422020254587923}
 {488281250000000000000000000000000000000}<1 .
$$

[PROVED — PAPER] Hence 24th powers are uniformly summable over shells. Hölder gives absolute summability of Fourier products for any 24 normalized outputs, uniformly. Finite inversion gives a uniform upper density and upper counts from every history. For all $k\ge24$ add unrestricted variables. Together with §4.3 this gives two-sided descendant counts, hence local Ahlfors estimates: take a subsequential cylinder limit of uniform distributions on all level-$n$ solutions. Full lifting and the count ratios give mass comparable to $\beta_k^{-r}$ in every occupied depth-$r$ product. Covering and mass distribution in the exact block metric also give the claimed Hausdorff bounds. The lower obstructions in (2) are R7-A §§2,4: below eight some targets are missed, at eight a pure diagonal is forced forever for a suitable target, and at nine flat local runs preclude local regularity. This proves (2).

## 6. What a remaining counterexample must do

[PROVED — PAPER] Let $\mathcal R$ be the set of limits of simultaneous history tuples with lengths tending to infinity. At precision $m$ it consists exactly of the tuples in (3) with independently prescribed windows and slopes: use (4) and then append the desired windows. This prescription has a common finite length from **any** incoming tuple. For arbitrarily long histories prepend arbitrary letters and take a compact subsequence. Define
$$
 A_k(m)=\max_{\mathbf U\in\mathcal R,t}
      \frac{N_m(\mathbf U,t)}{\beta_k^m}.
$$
Here $N_m$ is the number of compatible ordered product words for the indicated normalized maps and target. This is a finite maximum at each depth. A history already of length at least $m$ has a representative in $\mathcal R$ to this precision. The limit set is closed under updates. Therefore $A_k$ is submultiplicative by splitting the count, and $A_k(m)\ge1$ by Haar averaging.

[CONDITIONAL] If $\inf_m A_k(m)^{1/m}=1$, then at that $k\ge q$ every target has dimension $s_k$. Indeed start with $m$ arbitrary letters and then use $A_k(m)$ on each subsequent $m$-block; the initial and final costs are constants for that fixed $m$. Take the upper exponent, then the infimum, and use (1). This is sufficient, not asserted necessary.

[PROVED — PAPER] There is a more severe **measure** obstruction than seeing some large finite counts. If $\sup_m A_k(m)=\infty$, then
$$
      \mathcal H^{s_k}(F_k(y))=0\qquad\text{for Haar-a.e. }y,\quad k\ge q. \tag{14}
$$
Fix $L>1$, a depth $m$ and a recurrent tuple and target residue $z$ giving ratio at least $L$. Begin trials after an arbitrary depth $d_0$. In each trial prescribe finite words taking the current normalized outputs to that tuple modulo $q^m$ by the common-length prescription above. Call the endpoint prefix $P$. Success means the prescription was followed **and** the next $m$ letters give normalized sum $z\bmod q^m$. The fair product probability of success given the past is bounded below by a positive constant independent of that past. Use disjoint time blocks including these $m$ letters, and stop at first success.

For each possible $P$ with no previous success, include its depth-$|P|$ cylinder in the cover only on the corresponding target ball of depth $|P|+m$. Its integrated $s_k$-cost is
$$
 \beta_k^{-|P|}q^{-|P|-m}
 = 2^{-k|P|}q^{-m}\le L^{-1}\Pr(\text{first success through this }P).
$$
The extra $m$ digits specify the target ball, not the cost of the covering cylinder. After finitely many trials also cover all unsuccessful paths by their full endpoint cylinders on the corresponding target balls; their total integrated cost is exactly their remaining fair probability, tending to zero. For fixed $d_0$ the expected content at that resolution is therefore at most $1/L$. Contents can be computed by countably many finite cylinder covers by compactness (coverage of a fiber by a clopen union is open in the target). Passing to small scales by monotone convergence and then $L\to\infty$ proves (14). The use of **arbitrarily large upper** counts at recurrent states is essential; small relative counts along one path do not imply (14).

[PROVED — PAPER] A consequence is that if all-target equality fails at nine, then the critical measure must be zero for almost every target **even though almost every dimension is correct**: the sufficient rate test must fail, forcing unbounded $A_9$. A uniform upper bound over all actual descendant counts normalized by $\beta_9^m$ would instead imply $k_{\rm reg}=9$ by the root lower count and the cylinder limit argument. At ten, $k_{\rm loc}=10$ is equivalent to a uniform upper bound of this kind at ten, since the lower half is now automatic. Necessity follows by partitioning occupied balls and using local two-sided estimates. The recurrent test by itself is not identified with a uniform constant on all transient histories.

### Exact critical-measure reductions

[PROVED — PAPER] Put $A_k^\infty=\sup_m A_k(m)$ and
$B_k^{\rm root}=\sup_{y,n} N_n(y)/\beta_k^n$ (unrelated to the renewal coefficient). For $k\ge q$,
$
 \begin{aligned}
 \inf_y\mathcal H^{s_k}(F_k(y))>0
    &\iff A_k^\infty<\infty,\\
 \text{uniform whole-fiber bounds at }s_k
    &\iff A_k^\infty<\infty\ \text{and}\ B_k^{\rm root}<\infty .
 \end{aligned}                                                         \tag{15}
$
In particular (15) is an exact test for $k_{\rm reg}=9$ at nine with **no quantification over Hausdorff cuts**. The assertion that either numerical test is finite there is not part of (15).

Necessity in the first line follows from (14). For sufficiency improve (7). At a compatible prefix of relative depth $n\ge1$ in the trimmed tree, its **untrimmed** normalized maps agree at precision $n$ with some recurrent tuple, even if the tree started in the closure. Indeed apply (3) to the $n$ letters just taken and use the independent slope prescription. Thus the average of $g_P$ on any depth-$n$ target ball is at most $A_k^\infty$, since the untrimmed law dominates. The difference from that average is bounded in absolute value by the sum over shells $l>n$ in §3, at most
$
 C'(n+1)^a q^{-(\gamma-\eta)n}.
$
The error is uniformly bounded, so (7) now has **no** polynomial loss. The finite successes and compactness of §4.3 give the positive uniform critical lower bound. This argument uses recurrence only at the resolution already paid for by the prefix and uses the trimmed Fourier estimate beyond it.

For $k\ge q+1$ this lower bound holds from every simultaneous history. At $k=q$ it also holds uniformly from all simultaneous histories **with current $j\ne0$**, including their closure: take a mixed column first. Its next sum of maps has the nonzero quadratic coefficient used in §4.1, so all later escape and steering arguments apply. The set of these starting states is compact. We do not extend this assertion to all $j=0$.

The upper count at the root suffices for the critical upper bound by level covers. Conversely suppose both whole-fiber bounds hold. The first line now applies. At $k\ge q+1$ add the uniform lower bounds on the disjoint depth-$n$ pieces, scaling by $\beta_k^{-n}$, to get the upper count. At $k=q$ let $M_n(y)$ be the number of compatible depth-$n$ nodes with current $j\ne0$. The same addition gives $M_n(y)\ll\beta_k^n$. The other nodes give just two children each, so
$
 N_{n+1}(y)\le 2N_n(y)+2^k M_n(y).
$
Since $\beta_q>2$ this yields $B_q^{\rm root}<\infty$. This proves (15) without mistaking the obstruction in pure cylinders for a whole-fiber obstruction.

[PROVED — PAPER] For the symmetric rational family at nine there is also an exact single-output test for the **local** question:
$
 k_{\rm loc}=10\quad\Longleftrightarrow\quad
 \sup_{W,m}\sum_{h\bmod 9^m}
   \left|\widehat{(U_W)_*\nu}_m(h)\right|^{10}<\infty .                  \tag{16}
$
Hölder and inversion give upper counts from the right side for arbitrary actual tuples; lower counts were proved in §4.3. Conversely take five copies of $W$ and five copies of its sign-reversal. The reversed normalized output is $-U_W(-x)$ and the law of the input is symmetric, so the normalized count for residual zero is exactly that moment. In the symmetric rational family $b_{-s}(-x)=-b_s(x)$ forces the prefix centers to sum to $5W(0)+5(-W)(0)=0$ for every $W$. Thus every such test lies in the **single fiber $F_{10}(0)$**. Local Ahlfors regularity of this fiber alone gives, by full lifting and local ball estimates, $\sup_{W,m}\sum_{h\bmod 9^m}|\widehat{(U_W)_*\nu}_m(h)|^{10}\le C(0)/c(0)<\infty$. By (16) this implies uniform local Ahlfors regularity across all $y\in\mathbb Z_3$. Reflection is not assumed for a general asymmetric system.

### Finite-lookahead obstruction

[PROVED — PAPER] An adversary choosing a fresh high target digit **separately at every product node** cannot decide this problem even with arbitrary fixed lookahead $b\ge1$ and all jets retained. Precisely, give a node an exact residual modulo $q^b$ and weight $W=N_b$. Before lifting allow the adversary to choose one further residual digit, shared by this node's children; after lifting each child gets its induced $b$ digits. For $k\ge q-1$ all weights are positive. Under independent uniform fresh choices the expected sum of child weights is $\beta_k W$, by counting extensions one level deeper and averaging their last digit. Hence at $r$ steps it is $\beta_k^r W$. Choose $q^r>2^{kb}$. This expectation is never an integer, because $1\le W\le2^{kb}$ and $q$ is odd. Some deterministic choices give strictly larger and some strictly smaller total weight. The relative gaps are bounded below at fixed $b,r,k,q$ by finiteness of the possible $W$. Iterating at $r$-step boundaries yields exponential deviations in **both** directions in this relaxation. Bounds on $W$ transfer them to counts. The choices need not come from any one target. In particular the lower deviation is impossible for a real root at $k=q$ by (1); optimizing this relaxation more accurately cannot prove the desired equality.

[EXACT COMPUTATION] For one-digit lookahead, using the actual maximum weight rather than $2^k$, sufficient $r$ for arities $(q-1,q,q+1)$ are $(2,3,3)$ at 9, $(5,5,6)$ at 25, and $(8,9,9)$ at 49. The obstruction is not a small-prime accident.

## 7. Full conditional prefix checks

[EXACT COMPUTATION] Use $a=A/9$ and the **conjugated** target coordinate, so the minimizing representatives need not agree with the original R7-A representatives. For each depth-five minimizing residue $y_5$ chosen below, the exact conditional next law under the full prefix mixture is
$$
 \Pr(j\mid y_5)=\frac{N_6(y_5+9^5j)}{512 N_5(y_5)} .
$$
The table records the extreme numerators; the verifier prints all nine sorted numerators. The final column is minimized independently over all $9^6$ targets. The asymmetric row uses $u=9$, $c_{+,3}=1,c_{-,3}=2$ and no higher terms.

| $A$ | $\min N_5$ | $y_5$ | least lift | greatest lift | $\min N_6$ |
|---:|---:|---:|---:|---:|---:|
|2|14832|28980|697680|949140|697680|
|5|9255|1530|469908|572058|419301|
|8|29556|8903|1099368|2279844|756972|
|14|17604|2923|867492|1148436|867492|
|23|8208|16045|428868|501552|311364|
|asymmetric|5016|54747|142902|418176|123849|

The script takes the ninth cyclic power of the full 64-word indicator with 64-bit radix digits. No coefficient before or after wrapping can exceed the total $2^{54}$. Summing the nine lifts and dividing by 512 recovers the parent count. All five rational depth-five minima agree with R7-A. In particular for $5,8,23$ a depth-five minimizing path is already globally nonminimizing at depth six; reflection covers its negative too.

[EXACT COMPUTATION] Additional checks enumerate the slope cycle and last-window edge rule at precision $9^3$ in all six systems and at $25^2,49^2$ in the asymmetric system. The tests include actual word evaluations for a one-exchange jet at nine, the controller residue inequalities, and the interval certificate (12)–(13). The nested schedule is proved by (8)–(9), not by trying to instantiate its enormous length. Reproduce with `python3 -B theory-exploration/round8/r8-A/verify_r8_a.py` from the project root.

[OPEN] The missing step for the primary identity is an upper result at nine. A sufficient target is zero exponential rate of $A_9$; for whole-fiber measure, unbounded $A_9$ would already disprove the critical lower bound by (14). For the rational family the missing local estimate at ten is a bounded tenth moment of single normalized outputs, not a positivity question. The observed dependence of the finite conditional laws on $A$ settles none of those upper tests.

## Post-Audit Revision Log (R8-RT-A)

- **M1.** The zero fiber suffices for (16). Original overly cautious caveat (superseded): “Even if local constants are allowed to depend on the individual target, a uniform count over all histories need not follow just by this argument; (16) uses the uniform notion of R7-A §8.”
- **M2.** Recorded the frozen-tail shift and why residue exhaustion absorbs it.
- **M3.** Specified positive Fourier synthesis to fix the wrap-phase sign.
- **M4.** Explained the one-column reduction for mixed limit histories.
