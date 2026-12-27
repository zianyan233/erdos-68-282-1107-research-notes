<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# R2-O · What a cancellation can erase

[PROVED — PAPER] **Main restriction on HighExclusion.** At a cut after $m$ fresh positive odd steps, the current reduced denominator contains at least $m-O(\log m)$ pairwise coprime nontrivial factors from different choices. Each factor has survived **every intervening cut** since its assigned choice. More strongly, on a set of indices of natural density one a choice has a divisor of relative logarithmic size tending to one, made entirely of previously unseen primes that are not used again even up to time $i(\log i)^\beta$, for each fixed $0<\beta<1$. There is no hypothesis on rises, bounded returns, periodicity, or the frequency of nonunit cancellations.

[EXACT COMPUTATION] **Index 5.** Nine turns of $(26,43;1,3)$ force the primes $5,11,29,41$ into the denominator even from the worst starting residues. The verifier independently constructs and replays finite starts. It also exhibits an irregular climb from 395 to 5024 followed by a cancellation cascade and termination.

[PROVED — PAPER] **Construction result.** An explicit infinite real greedy expansion has rational block truncations that regenerate and completely clear successively higher 3-debts. The construction below keeps the next root *below* the prime-stripped denominator scale at block boundaries. Its sum nevertheless cannot be rational: a scaled positive tail tends to 1 strictly from above on a fixed rational grid if the seed is rational.

[OPEN] Neither conjecture is decided. No nonterminating rational seed, universal upper bound for primitive letters, or exclusion of all high words is claimed.

## 1. Reduced odd dynamics and a chronological factorization

[LEAN VERIFIED] Reference scope only: the odd archive's `updates/2026-12-21/ceiling42-and-prime-support/STATUS.md`, `proofs/RoundThree.lean` as described there, and `updates/2026-12-20/core-transcendence/STATUS.md` give the split into five low cycles and the arbitrarily-late-high alternative. The latter allows unbounded, nonperiodic paths. The ceiling-43 scan itself is not part of that kernel classification. No new Lean verification is claimed here.

[PROVED — PAPER] Start at a fresh suffix, renumbered from zero. Write $a_i/b_i>0$ in lowest terms with odd $b_i$, and let $n_i$ be the least odd integer at least $b_i/a_i$. For the arguments with growth take $n_0\ge5$. An infinite distinct-choice trajectory reaches such a suffix: the increasing choices are unbounded, and if the positive remainders had positive limit, the eventually chosen consecutive odd reciprocals would have divergent sum. Once the unconstrained minimum is at least 5 and fresh, the next reciprocal threshold exceeds $n_i(n_i-2)/2>n_i$. To see freshness eventually, if deletion always constrained the choice after some point the consecutive odd harmonic tail would again diverge; at an unblocked step late enough the minimum is large. Monotonicity of the threshold ensures unused smaller choices cannot reappear.

[PROVED — PAPER] On positive edges put $g_i=\gcd(a_i n_i-b_i,b_i n_i)$. Then
$$
 b_i+g_i a_{i+1}=a_i n_i,\qquad g_i b_{i+1}=b_i n_i,
 \qquad 0<g_i a_{i+1}<2a_i.
$$
In particular $G=\prod_{i<m}g_i<2^m a_0/a_m$ for $m>0$. A prime divides $g_i$ exactly when it divides both $b_i,n_i$, by reducedness. For $e=v_p(b_i), f=v_p(n_i), t=v_p(b_{i+1})$, subtraction gives $t\le\max(e,f)$, with equality when $e\ne f$. Indeed the summands have unequal valuations in that case. Thus a drop requires a tie, and
$$
 v_p(g_i)=e+f-t\ \ge\ 2(e-t)_+ . \tag{1}
$$
This pays even for partial drops, not just a final wipe. Also $g_i\mid n_i^2$: in the unequal case its exponent is the minimum, and in a tie it is at most $2f$.

### 1.1 Last-cover factors and simultaneous erasure

[PROVED — PAPER] **Theorem 1.** Set $s_0=b_0, s_j=n_{j-1}$ for $1\le j\le m$. There are pairwise coprime $d_j\mid s_j$ with
$$
 \prod_{j=0}^m d_j=b_m,\qquad
 \prod_{j=0}^m(s_j/d_j)=G,\qquad
 d_j\mid\gcd(b_j,b_{j+1},\ldots,b_m). \tag{2}
$$
For every $p^t\Vert b_m$, assign the *whole* power to the last source with $v_p(s_j)\ge t$. Such a source exists by the maximum rule. If any cut from $j$ onward had exponent below $t$, all later sources would be below $t$ too, impossible at the end. This proves chronological survival, not merely divisibility at the final cut. Multiplying the edge equations gives the loss identity. In particular $d_j$ misses every numerator from cut $j$ through $m$.

[PROVED — PAPER] Each $n_i>G$ supplies a nontrivial factor, and the product of **all** choices that supply none divides $G$. Since $n_{i+1}>n_i^2/4$, we have $n_i\ge4(n_0/4)^{2^i}$. Only $O(\log(m+1))$ early indices can fail $n_i>2^m a_0$, proving the stated lower bound for the number of distinct primes in $b_m$. Equivalently one may use the smaller actual threshold $G$, including $G=1$. This is a cut-by-cut bound, not the assertion that a fixed prime lives forever.

[PROVED — PAPER] For cuts $u<v$, write $C=\gcd(b_u,\ldots,b_v)$. Summing (1) through the first minimum separately for each prime gives
$$
 (b_u/C)^2\mid\prod_{u\le i<v}g_i. \tag{3}
$$
In particular, if different primes in $b_u$ divide numerators at **different** later times up to $v$, the squares of their full starting powers must all be paid from the same budget. A later reacquisition does not refund a payment.

### 1.2 New prime mass rather than number of pure choices

[PROVED — PAPER] **Theorem 2.** Fix $Y>1$. From each $s_j$ retain the full prime powers with bases $p>Y$ occurring in no other source; call their product $c_j$. Outside a set $J$ of at most
$$
 \pi(Y)+\frac{\log G}{\log Y}
$$
source indices, one has the **joint** bound
$$
 \prod_{j\notin J}(s_j/c_j)\mid G. \tag{4}
$$
Moreover $c_j\mid b_k$ for every $j\le k\le m$. Here $\pi(Y)$ counts primes at most $Y$.

[PROVED — PAPER] For each discarded base, put one source attaining its largest exponent into $J$. For a repeated base the total exponent minus the maximum is at most $v_p(G)$, by $G b_m=\prod s_j$ and the maximum rule. Thus every repeated base divides $G$, and at most $\log G/\log Y$ such bases exceed $Y$. Single small bases lose nothing outside their owner. This proves (4) prime by prime. A unique base enters at full strength and never meets a tie. In fact the repeated bases are exactly the prime divisors of $G$: the reverse inclusion follows from the two-input condition for a fee and tracing the prior denominator back to a source.

[PROVED — PAPER] **Moving horizon.** For a fixed infinite path take $Y=m/(\log m)^2$ at large $m$. The exceptional count is at most $(\log 2+o(1))m/\log m$, using only $\pi(Y)\le Y$. For $N\le i<2N$ take $m=\lceil 2N(\log(2N))^\beta\rceil+1$. Outside $O(N/(\log N)^{1-\beta})$ indices, $n_i$ has a divisor $c_{i+1}$ coprime to $b_0$ and all other choices through $m-1$, with
$$
 0\le 1-\frac{\log c_{i+1}}{\log n_i}
 \le \frac{m\log2+\log a_0}{2^N\log(n_0/4)}=o(1).
$$
Summing dyadic blocks gives natural density one (the finitely many early blocks are negligible). This is stronger than freshness at time $i$: it forbids reuse up to the indicated superlinear horizon, even when $g_i>1$.

[PROVED — PAPER] The distinction from the archived `creative-A/proofs/Geometry.lean` contraction and `global-prime-inventory-and-attacks/` climb bounds is the simultaneous allocation to **individual choices** with a forward lifetime, without assuming an efficient climb or any rise cap. A fee may repeatedly spend a small shared part while the rest of a digit is entirely new. Equations (2)–(4) allow this; they do not make denominator support a bounded resource.

### 1.3 A local restriction on what can be bought

[PROVED — PAPER] Write $A,B,C$ for three successive heads, $g,h$ for the two fees, $n,n'$ for the choices and $b$ for the first denominator. Elimination gives
$$
 A n^2+gh C=gB(n+n'),\qquad
 (2b+gB)^2\equiv (gB)^2-4Agh C\pmod {n'} . \tag{5}
$$
Indeed $b(b+gB)=Ag(Bn'-hC)$. The first identity preserves the extra factor 2 because both choices are odd. Every prime in the second choice, hence every isolated prime assigned to that choice in Theorem 2, sees the indicated discriminant as a square, possibly zero. This is a changing local condition on large rises as well as on falls.

## 2. Index 5: forced acquisitions and a delayed-exit obstruction

[PROVED — PAPER] At a turn beginning with $26/b$, write
$$
 n=(b+43)/26,\quad y=bn,\quad n'=(y+78)/43,\quad
 F(b)=yn'/3=P(b)/Q,
$$
$$
 P(b)=b(b+43)\big(b(b+43)+2028\big),\quad Q=26^2\cdot129.
$$
The raw common scale is multiplied by 3 per turn, so from scale one the raw heads are $26\cdot3^j,43\cdot3^j$, while reduced heads remain 26 and 43. The raw rises have ratios $43/26$ and $78/43$, both below 2. The per-turn product of reduced fees is 3, below the two-step budget 4. These observations do not make the raw word periodic.

[PROVED — PAPER] **Reciprocity check.** At center 43, (5) forces $n^2\equiv-3\pmod {43}$; at center 26 it forces the incoming digit squared to be $-3$ modulo 13 and 4. The minus sign alone would fail at 43, but quadratic reciprocity gives $(3/43)=-1$ and $(3/13)=1$. Thus the fee twists precisely the failed sign, and $-3\equiv1\pmod4$. The odd raw heads flip modulo 4 despite the identical reduced odd heads. The unit-fee period-eight wheel cannot be applied to these reduced pairs. In (5) the discriminants for choices leaving 26 (with preceding 43) and leaving 43 are respectively $-16104$ and $-6263$.

[EXACT COMPUTATION] The roots of $-3$ are $13,30$ modulo 43 and $6,7$ modulo 13. Iterating the entire field by $P/Q$ gives the following successive image cardinalities, starting at time zero; the last singleton is always zero.

| prime | sizes |
|---:|:---|
| 5 | 5, 2, 1 |
| 11 | 11, 5, 3, 2, 1 |
| 29 | 29, 11, 6, 5, 4, 3, 2, 1 |
| 41 | 41, 16, 12, 9, 6, 5, 4, 3, 2, 1 |

[PROVED — PAPER] At 3 the second fee implies $3\mid y,n'$, hence $3\mid F(b)$ even without a starting assumption. For $b=3x$, put $w=x(3x+43)/26$. Then
$$
 F(3x)/3=w(w+26)/43\equiv x(x+1)\pmod3.
$$
The residues $1\to2\to0$ and $0\to0$ force $9\mid b$ after at most three turns. The scale keeps tripling, but this denominator valuation then **stops increasing**.

[PROVED — PAPER] **Return clock.** At the four field primes take $z=b$ and $f=F$; at 3 take $z=b/3$ and $f(z)=F(3z)/3$. If $e=v_p(z)\ge1$, then for every positive $r$ within the repeated block,
$$
 v_p(f^r(z)-z)=2e+v_p(r). \tag{6}
$$
Indeed $P(b)-Qb=b^2(b^2+86b+3877)$. In the chosen coordinate $f(z)=z+D(z)$ with integral local coefficients, $D$ starting in degree two with unit coefficient (at 3 it is $3877/(26^2\cdot43)$). This gives the first displacement and invariance of $e$. For any iterate $T=\mathrm{id}+E$, $E\in z^2\mathbb Z_p[z]$. If $d=v_p(E(z))\ge2$, Taylor expansion and induction give
$$
 T^j(z)-z\equiv jE(z)+\binom j2 E'(z)E(z)\pmod {p^{d+2}},
$$
since $p\mid E'(z)$ and quadratic errors have valuation at least $2d$. At odd $p$, taking $j=p$ raises the valuation exactly one, and a multiplier prime to $p$ leaves it unchanged. This proves (6). On the stabilized block $F(b)/b=n(n'/3)$ is integral and coprime to $b$: the 3-exponent is unchanged and no other old prime can meet a choice at these fees.

[PROVED — PAPER] **Nonperiodic bridge consequence.** After any nine complete turns, let $u$ be the resulting 26-cut. Then $H=9\cdot5\cdot11\cdot29\cdot41=588555\mid b_u$. If the later positive numerators collectively encounter all five bases by cut $u+l$, (3) forces
$$
 346396988025=H^2\mid\prod_{i=u}^{u+l-1}g_i,
 \qquad H^2 a_{u+l}<26\cdot2^l .
$$
Thus at least 34 more edges are necessary. If all five bases divide the *same* landing head, its lower bound is $3\cdot5\cdot11\cdot29\cdot41$, requiring at least 52 edges. The continuation is arbitrary: it need not remain in the pair, obey a rise cap, or avoid intervening cancellations. These are necessary delays, not reachability claims.

### Local lifts and actual integer starts

[PROVED — PAPER] Let $L=P-QX$. At 13 use $(p,x,z)=(13,113,13)$, at 43 use $(43,123,1)$. In both cases $p^2z\mid L(x)$ and $L'(x)/z$ is a unit. For $k\ge2$, a correction $x\mapsto x+t p^k$ uniquely extends divisibility from $zp^k$ to $zp^{k+1}$, by the linear term; $2k\ge k+1+v_p(z)$. Use these fixed-point residues to precision $p^{K+1}$ for $K$ turns, together with $b\equiv3\pmod4, b\equiv0\pmod9$. Each return loses at most one digit at 13 and 43 relative to the chosen fixed residue: at 43 only the second division costs a digit; at 13 first form $b(b+43)/26$ (one digit lost), then divide only by the unit 129. The extra factor $z$ in the congruence for $L$ compensates the second 13 in $Q$. Before each turn the two initial digits therefore still give the required divisions: $13\mid b+43$, $y\not\equiv0\pmod{43}$, $43\mid y+78$. The first digit is odd; for odd $y$, $y(y+78)/129\equiv3\pmod4$. The output is a unit at 13. Together with the 3-rule these give exact reduced steps. CRT allows a large enough positive representative for freshness; it gives no fixed integer common to all depths.

[EXACT COMPUTATION] The two derivative units modulo their primes are 7 and 41. The least CRT representative at $K=5$ is **798826915100096307**. Direct rational replay actually gives six turns and then head 23 with fee 1. At $K=9$ it is **2124490080715827776682046299**. The verifier also checks $K=32$. These latter replays keep the true denominator modulo a multiple of every remaining division and test each odd digit, reducedness and exact fee, rather than expanding the doubly growing integers. The inequality $0<gc<2a$ proves minimality, and the initial digit is above 5. The precision is divided by $ag$ per edge. This is finite integer certification, not a claim that the 32-turn seed runs forever.

## 3. Trying to sustain an odd cancellation cascade

[PROVED — PAPER] A candidate strategy is to grow through fresh choices, then clear obstructing primes at a run of ties before resuming the climb. There is a precise loss of control: a proposed landing $c$ at fee $g$ requires $gc\equiv-b_i\pmod{2a_i}$ for odd $n_i$, and $0<gc<2a_i$. This gives at most one raw gap; even its factorization into $g,c$ is fixed by reduction. At a fee $g\ge3$ the landing is below $2a_i/3$. The cancellation list is a search criterion on the initial rational, not an independent steering input.

[EXACT COMPUTATION] I searched for a high corridor with several distinct nonunit fees and separately for frequent ties. Here are the actual outputs, including the failed endings. Fees list positive-to-positive edges only; the last subtraction to zero is replayed separately.

| seed | successive positive heads, including the seed | fees | stop after |
|:---|:---|:---|---:|
| $395/3719$ | 395, 626, 1033, 1712, 1117, 2078, 2587, 5024, 2927, 1018, 283, 2, 1 | 1, 1, 1, 3, 1, 1, 1, 3, 5, 7, 25, 1 | 13 |
| $157/1137$ | 157, 92, 59, 28, 47, 4, 7, 2, 1 | 3, 3, 3, 1, 15, 1, 3, 3 | 9 |

[EXACT COMPUTATION] The first path has ten edges staying above 42, including a run of fees $3,5,7$. The next gap at 283 is 50 and its fee is 25, so the very next head is 2, not a renewed climb. In the second path six of eight positive edges cancel, with two intervening increases. No extremality over all seeds is asserted.

[OPEN] The unbounded escape that remains is to pay for rare, expensive erasures by much larger intervening rises while isolated large parts accumulate. The two finite failures do not rule it out. Nor is the forced absorption in §2 an obstruction to a path that never tries to reuse the absorbed primes in its numerators.

## 4. Square greedy: losing and renewing a debt

[LEAN VERIFIED] Reference scope: the square archive's **InertStrictOrbit.lean**, lines 436, 487 and 519 in the 2026-12-21 inert-upstream-and-strict-orbit update, uses the pinned domain
$$
 [0,\pi^2/6-1)\ \cup\ [1,\pi^2/6).
$$
These are left-closed, right-open intervals for the real image of the rational input, not all of $[0,\pi^2/6)$. The archive STATUS identifies the upstream pin as 9097e2f90e66d2f6244209cb1c07f7120d17ec53. No new upstream build was run.

[PROVED — PAPER] All positive lower-window examples below are less than $1/2<\pi^2/6-1$ by $\pi>3$. Adding 1 makes the first root 1 and restores the same lower tail. At a fresh positive remainder $a/b$, the least square root is $n=1+\lfloor\sqrt{\lfloor(b-1)/a\rfloor}\rfloor$, so $(n-1)^2a<b\le n^2a$. For $n\ge4$ the gap to the preceding reciprocal square is less than $1/n^2$; subsequent roots strictly increase. Thus deletion is respected, including after an initial 1.

[PROVED — PAPER] **Debt update.** Write $E=v_3(b)$ and $h=2v_3(n)$. If $E\ne h$ the new exponent is $\max(E,h)$. At a positive tie put $b=3^E B$, $n=3^{E/2}u$. Then the outgoing exponent is
$$
 \max(0,E-v_3(au^2-B)),
$$
with zero for exact termination. A strict overbid puts the normalized residual $3^h r'$ in class $-1\bmod3$. A lower hit preserves that class; an equal hit subtracts 1 modulo 3. Thus one equal hit after an overbid is safe, but the second without an intervening reset costs at least one level, and can erase the entire debt. An odd positive exponent can never tie. These rules use actual roots, not hypothetical choices of their residue classes.

[EXACT COMPUTATION] In the next table the first vector is $E_0,\ldots,E_{20}$ and the second is $h_0,\ldots,h_{19}$. Both seeds and their upper-window translates have strictly positive tails after 20 lower-window steps.

| seed | denominator exponents | incoming root levels |
|:---|:---|:---|
| $73/1089$ | 2,2,1,1,2,2,1,1,4,4,4,2,2,0,4,4,4,4,4,4,4 | 0,2,0,2,2,2,0,4,0,4,4,0,2,4,0,0,0,0,0,0 |
| $109/1182$ | 1,1,2,2,4,6,6,6,6,6,6,8,10,10,10,10,10,10,10,10,10 | 0,2,0,4,6,0,0,0,0,2,8,10,0,2,0,2,0,0,0,6 |

[EXACT COMPUTATION] The first six roots for $73/1089$ are $4,15,106,1371,223869,153797703$. At step 13 the 3-debt disappears entirely, but 7, 11 and 23 still divide the denominator. Step 14 regenerates level 4. For $109/1182$ five strict overbids occur before the end of the replay. Neither experiment asserts a stopping time beyond the observed horizon.

[OPEN] A single fixed prime would suffice if one could keep positive debt forever, for instance by preventing a second equal hit between consecutive strict overbids after the first overbid. The first seed breaks that rule; the second replay supplies no induction on the higher digits of the next **actual** ceiling root. Switching to another prime requires proving that the last outstanding debt cannot disappear before the next one is acquired. The following construction tests exactly that gap from the opposite direction.

## 5. An infinite adaptive square construction and its rationality failure

[PROVED — PAPER] **Goal of the experiment.** Make successive triples cancel all their 3-denominators, repeatedly permitting a new, higher debt, while keeping the next root comparable to the least square-root denominator of the partial sum. This avoids a fixed word, a rational self-map and a Pell ladder. The obstruction is not simply that the next root is too large compared with that denominator.

[PROVED — PAPER] Start with two coprime roots $2^{128},2^{224}+1$, both units at 3. Let $M_0$ be their product. For $i=1,2,\ldots$ put $e=\lceil i/3\rceil$, $k=3^e$. Choose the **largest** $u$ coprime to $M_{i-1}$ with
$$
 \frac{i+1}{i+2}M_{i-1}<x_i=ku<M_{i-1},\qquad
 u\equiv r_i\pmod {k^2},\qquad M_i=M_{i-1}u.
$$
At the first two positions of each triple take $r_i=1$; at the last take the least positive root of $2r_i^2+1\equiv0\bmod k^2$. This root exists: 1 solves the equation modulo 3 and the derivative $4r_i$ is a unit, so at each higher power precisely one next digit lifts a given root.

[PROVED — PAPER] **Existence at every step.** Write $M=M_{i-1}$, $w=\omega(M)$. Inclusion-exclusion over the prime divisors of $M$, all coprime to $k$, gives at least
$$
 \frac{M}{(i+2)3^{3e}}\frac{\varphi(M)}M-2^{w+1}
$$
eligible integers, allowing two endpoint errors per divisor. Here $\varphi(M)/M\ge2^{-w}$ and $4^w\le4^6\sqrt M$ since primes from 17 onward have square root at least 4. It suffices that $\sqrt M>2\cdot4^6(i+2)3^{3e}$. Inductively $M\ge2^{64(i+1)}$: this holds at the start, the sufficient inequality follows since $2^{32(i+1)}$ grows by a factor exceeding the right side's successive ratio (at most 36), and $u>M/(2\cdot3^e)>2^{64}$ maintains the bound.

[PROVED — PAPER] **Greediness.** For each consecutive pair $x,y$ including the anchors we have $y^2>4x^3$. For the anchors and first new root this follows from the displayed powers and $x_1>M_0/2$. Subsequently $M_i^2/x_i^3=M_{i-1}^2/(3^{2e}x_i)>M_{i-1}/3^{2e}>16$ and $x_{i+1}>M_i/2$. The sum after $x$ is at most $2/y^2<1/(2x^3)$, smaller than $(x-1)^{-2}-x^{-2}$. Thus the infinite sum and every finite truncation genuinely choose those roots. Their values are below $1/2$.

[PROVED — PAPER] **What cancels.** The three unit parts in triple $j$ satisfy $u_1^{-2}+u_2^{-2}+u_3^{-2}\equiv0\bmod 3^{2j}$. Consequently the sum of that triple is 3-integral. At every complete triple cut the partial sum $S_j$ has reduced denominator exactly $M_{3j}^2$: every non-three prime occurs in only one root, and its maximal denominator exponent cannot cancel. The full root lcm is $3^j M_{3j}$. In a finite truncation at a later complete cut, the three transitions of triple $j$ have denominator levels $0\to2j\to2j\to0$, because one or two remaining unit squares do not sum to zero modulo 3. These valuation statements concern rational partial sums and truncations, **not** a 3-adic valuation of the infinite real sum.

[PROVED — PAPER] **Where the disproof fails.** Write $X$ for the infinite real sum, $M=M_{3j}$, $x=x_{3j+1}$. We have $x/M\to1$ from below, yet $x/(3^jM)\to0$. The tail after $x$ is $O(x^{-3})$, so
$$
 1 < M^2(X-S_j) = (M/x)^2 + O(M^2/x^3)\ \longrightarrow\ 1 .
$$
If $X=A/B$ were rational, every such value would belong to $B^{-1}\mathbb Z$, since $M^2 S_j$ is integral. The open interval $(1,1+1/B)$ contains no such point. **Thus this exact construction is irrational**, even though no next root at these cuts exceeds the stripped scale. More generally any convergent sequence of these normalized tails for a fixed rational seed must eventually be constant. This last observation applies only at cuts with the stated integrality.

[EXACT COMPUTATION] The verifier builds the two anchors and first three triples, tests every greedy cell by integer suffix sums, verifies the full lcm and stripped integrality at each cut and the level sequence $0,0,0,2,2,0,4,4,0,6,6,0$. This is a terminating rational truncation. The all-depth argument above, not this truncation, establishes irrationality.

## 6. Self-tests and scope of verification

[PROVED — PAPER] **Terminating shadows.** The test implements the matching conditions of the odd archive's creative-D-shadows/proofs/Shadows.lean (Shift, Match, Tracks and EndAt). At a cut with residual $t/B$ use a replacement $\sum_{j=1}^t 1/(B h_j^2)$, keeping the earlier digits. Here $B$ is odd in the odd tests and a square in the square test. With $m=8\cdot3^4\cdot5\cdot11\cdot13\cdot29\cdot41\cdot43$, take $L$ the lcm of $2mB$ and all $2m$ times the reduced prefix denominators, $h_j=1+L\prod_{k<j}h_k^2$, $U=\prod h_j$. The $h_j$ are pairwise coprime odd units modulo the prefix denominators and are 1 modulo $m$. For the input decrease $\delta$, $U^2\delta$ is a multiple of $m$ coprime to $U$: modulo a prime of $h_j$ only its own term survives, a unit. Thus at each matching cut the new reduced denominator is exactly the old denominator times $U^2$ and both coordinates agree modulo $m$. The actual greedy inequalities, including all new tail terms, are verified separately for these examples.

[EXACT COMPUTATION] Three differing inputs with $U>1$ were checked against their originals:

| original | common choices | terminating replacement terms after cut | specific check |
|:---|---:|---:|:---|
| $26/22149592695$ | 6 | 2 | original heads 26,43,26,43,26,43,2; same fees 1,3,1,3,1,39 |
| $157/1137$ | 7 | 2 | shared early cancellation cascade |
| $\sum_{n\in(6,15,51,333,5013,360351)}n^{-2}$ | 5 | 1 | original debt levels 1,2,2,0,4,4,0; replacement has the same levels |

[PROVED — PAPER] **What survived the tests.** The denominator square multiplier cancels in every common-edge fee $b_i n_i/b_{i+1}$ (use $n_i^2$ for square roots). The absolute heads generally change: a shadow does **not** reproduce the literal 26,43 word. The inventory bounds apply to both paths; they are necessary conditions, not tests of immortality. In the genuine 26,43 replay a shared factor 3 pays repeatedly while the other old primes remain untouched. The CRT lift makes an arbitrary finite number of turns compatible with the local return clock and the isolated-factor bounds. Neither this modular test nor the cited contraction argument supplies a common integer start.

[PROVED — PAPER] **Description complexity.** Given a fixed rational seed and the rule, a program supplied only a self-delimiting encoding of the length $l$ can print the exact first $l$ steps or stop at zero. This costs $O(\log(l+2))$ bits beyond a fixed program and seed. The same holds for the deterministic CRT family and for the finite tower truncations when the length is the parameter. Distinct prime bases, large bit lengths and numerous residue classes therefore give no linear lower bound on Kolmogorov complexity. The proofs use divisibility, inequalities and rational-grid spacing, not randomness or independent-digit assumptions.

[EXACT COMPUTATION] **Reproduction from the lab root:** run the following command with assertions enabled. The standard-library script uses integers and Fraction only for numerical decisions, performs no network access or file writes, and checks concrete instances of the structural identities as well as the reported replays.

    python3 -B theory-exploration/round2/r2-O/verify_r2_o.py

[OPEN] HighExclusion still needs a contradiction for all persistent high paths or a counterexample. Neither variant has yielded a fixed rational realization of an infinite positive path here. Finite shadow agreement, simultaneous local lifts, and an explicitly irrational infinite construction supply neither.
