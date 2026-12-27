SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude  
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R10-RT-O · Independent audit of R10-O

## 1. Executive verdict

References R and V are line numbers in `r10-O/report.md` and `r10-O/verify_r10_o.py`. No fatal gap found in (1)–(10) on the intended domains. Two scope clarifications matter. Finite checks and paper arguments are assessed separately.

| Claim | Verdict | Finding |
|---|---|---|
| R22–38: fresh reduction, (1)–(2), CRT, hit definitions | PASS | Positive fresh tail suffices. |
| A, R8–12,42–75,239: joint existence and necessity | PASS WITH MINOR REVISION | Specify complete laps for a rotated one-sided start. |
| R44–75: tables, simple and dyadic lifts, critical constants and gains | PASS | All residues reproduced. |
| R77–81,202: ordinary lap and 16 quotients | PASS | CRT, actual choices and sizes agree. |
| R83: fixed-word L3 exclusion | PASS | All rotations, each simple prime separately. |
| R85–97: L4 address restrictions, (3), markers | PASS | Correct from lap 1, not an L4 exclusion of the word. |
| R99–101: low-cycle control | PASS | The only critical branch at 11 has no legal successor. |
| B, R14,105–128: (4), triggers and (5) | PASS | Drop and nonunit-hit payments are disjoint. |
| R130–137: (6), R9 comparison, both uncapped exclusions | PASS | Common prefix lengths, not simultaneous events. |
| R139–141,241: strict and unsettled examples | PASS | The 225 example uses (5), not two completed head corridors. |
| C, R16,145–179: height, (8), joint defect, (7), deadlines | PASS | Includes pure powers of two and paid primes. |
| R183–204,243: (9), unpaid hits and limitations | PASS | Dominant exponent, not necessarily a new prime. |
| D, R208–222: legality, contents and nonvanishing | PASS | Only the specified point is separated. |
| R222–229,245: (10) | PASS WITH MINOR REVISION | Ordinary comparison requires a fresh positive row with $b>3a$. |
| R18,233–251: conventions, scope, methodological limits | PASS | No priority or termination inference. |
| R253–255: uniform escape equivalence and sufficient route | PASS | Equivalence, not a proof of escape. |
| V1–228, R257–265: stated finite results | PASS | Exit 0 and counts reproduced. |
| V177–208 as coverage of (4)–(10) | PARTIAL / NEEDS FIX | Several assertions are aggregate only or absent. This is a testing gap, not a failed theorem. |

## 2. Findings

### Model and domains (R22–38,233)

An increasing threshold cannot revive a smaller ineligible label. If only finitely many odds were skipped on an infinite run, the subtracted sum would diverge. A late skipped odd between successive choices is below the new threshold and above all used labels. Thus we may restart with $x>3$. For $0<s=r/a<2$, $x'-n=(x+s)(x-s)/s>0$. Reducedness gives $(a,r)=1$; multiplying $bn$ by $a$ modulo $r$ gives $b^2$. Hence reduction costs exactly $g$, odd, and $a'g=r<2a$ telescopes to (2). Opposite parity and coprimality follow from $r=an-b$. A hit at an odd prime with $p\mid b$ forces $p\mid r,g$; a unit hit need not make the whole fee one (at $4/455$, $p=3$, $r=g=5$).

Finite replay needs only the finitely many head, parity and gap primes, with precision for exact fee tests and losses under division. CRT supplies arbitrarily large reduced starts, not one common integer. The [unused-label definition](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/282.lean#L38-L44) removes the chosen label; the cited [Pihko reading note](https://erdosproblems.ai/wiki/library/unit_fractions/pihko_2001_remarks_greedy_odd_egyptian_fraction_algorithm) allows initial repetition. No transfer between conventions is required.

### A. Local arithmetic and ordinary restrictions

**Reconstruction (R42–75).** The product of heads is $2^{17}\cdot3\cdot5\cdot11\cdot37\cdot59\cdot107\cdot157$. Adjacent heads are coprime, opposite in parity, with $0<r<2a$. Since $b'=bn$, any head-prime factor of either variable would reach a later head requiring a unit. At an odd cut I pulled back the last constraint $x=-r$ through seven maps, retaining nonzero preimages. For higher digits I carried homogeneous numerator and denominator before cancelling the last prime. Results:

| Prime | Cut | Input residues | Critical phases |
|---:|---:|---|---|
|3|1|2|1,2,3,4,5,6|
|5|1|1,3|3,4,5|
|11|3|4,5,6,7,8,9|none|
|37|0|1,3|none|
|59|6|4,18|none|
|107|2|16,41,65,78,86,99|none|
|157|4|25,73|none|

At 2, testing odd labels forward gives the following disks. For a pair $(m,R,t)$ the second label is odd exactly when the intermediate denominator is $R-t\bmod 2d$, equivalently $x(x+R)=m(R-t)\bmod 2d$.

| Phase | $d$ | Inputs mod $d$ | Bits lost |
|---:|---:|---|---:|
|1|16|1,15|3|
|3|64|9,55|5|
|5|32|11,21|4|
|7|4|1,3|1|

In a common disk $x+y+R=2\bmod4$ and the next secant numerator is odd. The net loss is $v_2(R)-1$, giving a bijection onto odds by injection at equal finite cardinalities. All 16 pair codes occur exactly once modulo $2^{14}$. At each simple odd prime the secant numerators are units on a common branch. One digit is lost, and every branch attains all $p^2$ outputs modulo $p^2$ in the check. The same equal-cardinality argument works at every precision. Inverse branches contract, so nested preimages give any itinerary and repeated choices give periodic points. Surjectivity here concerns the terminal value, not automatic admissibility of its next branch.

All 9 lifts at 3 and all 50 lifts at 5 modulo $p^3$ give respectively $5\bmod9$ and $18\bmod25$. At those return residues the eight $D$ values in order $1,2,3,4,5,6,7,0$ are

- mod 9: $(6,3,3,6,6,3,5,7)$;
- mod 25: $(12,19,20,20,5,19,13,13)$.

The first seven divisions preserve agreement modulo $p^2$. Thus $x+y+r$ has exactly the displayed valuation at every step, including the last input. Subtracting the single division loss gives gains $6-1=5$ and $3-1=2$ for distinct inputs **in the return disks**. These invariant complete disks have unique fixed points. All local choices can be aligned at phase 1; outside the heads there is no division cost.

**Initial fragment (R12,75,239).** Necessity holds on every full phase-1 lap, including every triple starting at phase 3 reached from phase 1. It need not apply to an isolated initial phase 5. Starting there, the mod-5 preimages through phase 0 are $1,2,4$; only 4 hits. Input 1 follows $1,2,4,3$ at phases $5,6,7,0$, with no critical numerator. This simple suffix maps onto $\mathbb Z_5$, so can land at the periodic phase-1 point; keep the other coordinates periodic. This is a genuine one-sided local exception to a stronger rotation-independent reading, not a counterexample to the full-lap result.

**Ordinary check (R77–81,202).** The least dyadic code, critical classes and self-returning first simple branches give residue:modulus pairs
$15537:16384,\ 2:3,\ 3:5,\ 14:121,\ 98:1369,\ 2781:3481,\ 7100:11449,\ 20246:24649$.
Direct CRT gives $5034950835099344977073\bmod39991795252372873789440$. Starting at head 107, exact fraction subtraction gives gaps $176,157,64,59,32,37,60,107$, all fees one, the claimed hits, and a 16703-bit final denominator. The square congruence holds. The 16 slot quotients are pairwise coprime, minimum bit length 66. The seed itself need not start in both depth-two return disks.

**L3 (R83).** Fix any of the five simple primes. Refine the progression around an admissible member modulo twice the starting head as well as its original modulus. This preserves oddness and reducedness at any rotation and yields a full local disk densely populated by arbitrarily large admissible integers. The prescribed prefix of length $s$ has degree $2^s$ with nonzero leading coefficient over $\mathbb Q_p$; the empty prefix is the identity. Its derivative cannot vanish identically in characteristic zero, even if reduction mod $p$ is singular. Choose a nonroot in the disk. After translation and scaling by $p^h F'(x)$, the linear coefficient is 1 and coefficients of degree $k\ge2$ acquire $p^{h(k-1)}$ before division by $F'(x)$. For large $h$ they vanish modulo $p$. Unique digit lifting gives a disk in the image. Finite branch cylinders are closed; density forces the whole image into each survivor set. Its measure cannot be bounded by $(m_p/p)^k$ for every $k$. No adaptive union is covered.

**L4 and (3) (R85–97).** From lap 1 every indicated preceding cut exists. The first differing symbol has difference order zero; pulling it back through $L_p$ equal branches gives exactly $L_p$ at the cuts. The prefix from cut to phase 1 omits the singular head, so loses nothing. Infinite agreement implies equal integer denominators, contradicting growth; eventual periodicity would give such a pair.

For $i=1$ both $B_j$ and $B_1$ are outputs, hence agree modulo 9 and 25. For $i\ge2$, start with $B_{j-i+1},B_1$, again both outputs, and apply precisely $i-1$ returns. Thus the base order is at least 2 and the exact increment is $(i-1)d_p$, giving the two stated lower exponents, **not** necessarily equality. On six modular returns from the displayed seed the initial difference $B_2-B_1$ has local orders 7 and 3; these are local iterations, not six ordinary laps.

Every later $b$ is a multiple of $B_i$, coprime to the heads on an infinite realization. Modulo $B_i^2$ only the linear term $(a_{t+1}/a_t)b_t$ remains; its product is one over complete laps. This square and the seven odd prime powers are pairwise coprime. Since $n<b$ at each of $8j$ rows, $0<B_j-B_i<B_0^{2^{8j}}$. For $i=t_k+1,j=t_k+2$, the first mismatch at 157 is exactly
$L=t_{k+1}-j=1+(k+1)256^j$:
the later stream reaches 73 while the earlier is still at 25. Hence $L\log157/256^j$ is unbounded, contradicting (3). The growing gaps preclude eventual periodicity, but inverse branches still realize this stream locally.

**Low word (R99–101).** For 11 the phase-2 and phase-6 sets are respectively $\{4,5\}$ and $\{1,3,6,8,10\}$. Only 10 is critical; all eleven lifts give 7, rejected at phase 2. The two surviving simple alphabets have sizes 2 and 4, so each pair of blocks costs a measure factor $8/121$. The same disk and inverse arguments apply, comparing like phases for periodicity. This is independent of the distinct phase-0/4 test at 13 in R9-O §4, lines 167–185.

### B. Trigger, fee and boundary accounting

**(4), R105–114.** Modulo $a_i$, $K_i=-r_i^2$ is a unit and $a_i>1$. Expansion gives $D_i^2-r_i^2=4b_i(b_i+r_i)=4a_i g_i b_{i+1}$. At a unit hit, $r_i=-2b_i$ and $b_i+r_i=-b_i$ modulo $p$; $a_i$ is also a unit. So $g_i,a_{i+1}=r_i/g_i,b_{i+1}$ are units. Even independently of the next gap, $g_{i+1}\mid b_{i+1}^2$ is a unit. Thus $E_{i+2}=v_p(D_i^2+K_i)$, at least the minimum, equal for unequal orders. If $p\mid r_{i+1}$ the rise is zero. Equal orders can cancel, as at 3 in the unsettled example.

**(5), R116–128.** Write $u=v_p(n), f=v_p(g)$. Then $E'=E+u-f$, $f=\min(v_p(r),2E)$. Unequal $u,E$ leave the larger order by subtraction of reduced fractions. A drop therefore requires $u=E>0$, $f=2E-E'>E$, hence $v_p(r)>E$ and $W=E$. Conversely $W>E>0$ implies $v_p(r)=v_p(b+r)=E$ since $p$ is odd. Then $u=f=E$ and $E'=E$. **No row can pay both terms.** A drop pays $2(E-E')+E'$, not always just twice the drop.

| Start, row (zero based), $p=3$ | $(E,W,u,f,E')$ | Test |
|---|---|---|
|$40/229$, 2 | $(1,2,1,1,1)$ | nonunit hit |
|$40/229$, 3 | $(1,1,1,2,0)$ | separate full drop |
|$9/67$, 1 | $(2,2,2,3,1)$ | partial drop |
|$5/79$, 3 | $(2,3,2,2,2)$ | weighted hit |

Summation gives $v_p(G_N)\ge2P_p+T_p$, $P_p=A_p+E_0-E_N$. Each positive $h_i$ charges the different step $i+1$ from zero. Longer certificates require disjoint rises. The finite-order restriction prevents undefined subtraction.

**(6), R130–137.** Between two $p$-heads the endpoint orders vanish. A zero local denominator could never recover. Each disjoint hit corridor needs a rise and contributes weight at least one, so $A=P\ge\max(H_p,B_p)$ and $T_p^*\ge B_p$. This dominates $3B_p$ on exactly the intervals counted in R9-O §2, lines 107–112. Taking separate maxima per corridor is valid for internal certificates. Distinct primes multiply even with overlapping times. At $40/229$ the 3-heads 51 and 6 enclose a fee of 27; at $25/163$ the 3-heads 12 and 6 enclose a unit trigger ($K_2=3288$), no nonunit hit and fee 9.

Either settled $H_p$ or counts of positive triggers at each prime suffice at the stated density. In the latter case a second trigger cannot start at $i+1$ (its next order would have to be zero) or $i+2$ (positive order). By the next trigger a drop back to zero has occurred. Charge the intervening disjoint drops, discarding at most one last event per prime, not just one unit of arbitrary unsettled **weight**. At $99/967$ the eight-row prefix triggers at 5 on row 1 and at 3 on rows 2 and 6. Synchrony is unnecessary. Along common lengths, $225^{N/7-O(1)}\le G_N<2^Na_0$ contradicts $225>128$.

**R139–141.** For $572/6310610131$, gaps $(1033,2048,3375)$, fees $(1,1,225)$, $D_0=12621221295$, $K_0=3618735$, final head 15. Both primes give $E=(0,0,1,0)$, $W=(1,0,1)$, $h_0=1$. Thus (5) forces 225 with no nonunit hit. For $26/3677$, gaps $(41,14,15)$, fees $(1,1,15)$, $D_0=7395$, $K_0=-225$, final head 1. Both have $h_0=2$, but $E_3$ as a time-indexed order remains 3 at prime 3 and 2 at prime 5, unchanged from time 2. No drop is owed before termination. On $H$ unit persistence forces all such charges to vanish.

### C. Uncapped separation and counting

**Height (R160–161).** Since $a_{i+1}\le r_i<2a_i$ and $g_i\le r_i$, $\log(a_i g_i)=O(i+1)$. In $b_{i+1}=b_i^2(1+r_i/b_i)/(a_i g_i)$ the parenthesis is bounded. The normalized log increments are $O((i+1)2^{-i})$; the tail multiplied back by $2^i$ is $O(i+1)$. Also $x_{i+1}/2>(x_i/2)^2$ since $s_i<2$. Induction gives the stated lower bound, hence $\lambda\ge\log(x_0/2)>0$. The same main term holds for $n_i$ and $D_i$ by (1).

**(8), R163–177.** For the initial pair $Vb_{i+1}-U=D_i^2$. Substitution of the next pair gives exactly
$(Vb_t-U)(Vb_t+U+r_tV)$.
Reducing $Vb_t-U$ and $VD_t=2(Vb_t-U)+2U+r_tV$ gives both gcd divisibilities without division. Thus even simultaneously over multiple primes the common product with exponents $\min(2W_i,W_t)$ divides one defect. Only divisibility is asserted locally.

At an odd $p\mid a_i$, $v_p(U/V)=-v_p(a_i)$. For even $a_i$, $r_i,g_i$ are odd and the **exact** order is $-2-v_2(a_i)\le-3$, including $a_i=2^k$. Negative order $q$ evolves to $2q-v_p(a_tg_t)$ since $r_t$ is integral. It cannot represent zero or $-r_t/2$ (order at least 0 at odd primes, at least $-1$ at 2). Thus both defects are nonzero. The uncancelled pair satisfies $L_{t+1}\le2L_t+O(t+1)$ with $L_{i+1}=O(i+1)$. Summing the geometric weights gives log size $O((i+1)2^{t-i})$ for both defects.

**(7), R145–156,179.** Split the product before taking logs; at each prime $\min(e,\sum f_j)\le\sum\min(e,f_j)$, so multiplicities are covered.

- Old $D_j$ with $j<i/2$ cost $O(2^{i/2})$ by height. The remainder cost $\sum_{i/2\le j<i}O((j+1)2^{i-j})=O((i+1)2^{i/2})$ by (8) in reverse index order.
- Future $D_t$ and $b_t$ cost $O((i+1)2^{N-i})$ by geometric summation through $N$, including the last denominator but not $D_N$.
- For $t\le i$, $b_t\mid G_i b_i$ and $(D_i,b_i)\mid r_i$, so each costs at most $\log(G_i r_i)=O(i+1)$. Choices divide $g_t b_{t+1}$ and add at most a second denominator sum plus log fees. All heads and fees together fit $O((N+1)^2)$.

This proves (7). At the stated deadline the relative future term is at most $O((i+1)/(i+2)^2)$; the other two relative errors vanish as well. Shorter horizons only decrease the gcd. This also covers fixed $(2-\epsilon)i$ horizons.

**(9), R183–204.** Slots, not values, are indexed. A prime in $Q(q)$ has exponent strictly greater than the sum elsewhere, impossible twice. The other slots for a derivative divide $M_{i,N}$ in product. For $i\ge J$ its relative future loss is $O(N2^{N-2J})=O(N/(N+2)^6)$ and the other relative losses vanish uniformly. Hence all $N-J$ derivative quotients exceed one.

For any prime let $S,M$ be the sum and maximum of orders in $b_0,n_0,\ldots,n_{N-1}$. The reduced final denominator divides their lcm by subtraction, whereas multiplication gives $v_p(G_N)=S-v_p(b_N)\ge S-M$. For a slot of order $e$, its overlap is at most $\min(e,S-e)$: if maximal use $S-e$, otherwise use $e\le S-M$. Thus the **whole** overlap with other choices divides $G_N$, not one fee bound per choice.

For fixed $n_k$ and $j>k$, $n_k\mid G_jb_j$, so $(n_k,D_j)\mid G_jr_j$ at cost $O(N+1)$ each. For $J\le j\le k$, use $n_k\mid g_k b_{k+1}$ and (8) at $j,k+1$, including $j=k$. This costs at most $\log g_k+O((j+1)2^{k+1-j})$ each. Summing gives the stated $O((N+1)^2+(N+1)2^{k+1-J})$, with an empty second range when $k<J$. Dividing by $2^k$ for $k\ge\lceil3\log_2(N+2)\rceil$ gives $O(1/N+N2^{1-J})$. Thus $N-O(\log N)$ choice slots and $N-J$ derivative slots each supply a different base.

Of the derivative selections at most one is 2. If $m$ divide $G_N$, then $\prod_{j=1}^m(j+1)\le G_N$, so $(m/2)\log(m/2)=O(N)$ for large $m$, yielding $m=O(N/\log N)$. At every remaining prime, $p\mid D_i,b_i$ would imply $p\mid r_i,g_i$, impossible. Hence $N/2-O(N/\log N)$ distinct odd primes have unpaid unit hits. Neither first occurrence nor global fee one nor future use follows.

### D. Profinite content (R208–229)

Every prime of $V_i$ belongs to $S$ and every prime of $S$ persists there. Starting from $U_0\equiv1\bmod V_0$, both $U_i$ and $U_i+r_iV_i$ stay units on $S$. Thus the rational recurrence is reduced. Outside $S$, $a_i,V_i$ are invertible, so the denominator and label are integral; the gap, division, parity and fee constraints at active primes are supplied by A. The rational sequence alone is not the profinite point.

The active denominators and labels are units. Consequently the contents are exactly $U_i$ and $U_i+r_iV_i$, with product $U_{i+1}$. The new factor is coprime to $U_i$, hence to previous factors. Its ratio to $U_i$ is $1+r_i/z_i<1+2/(z_i/a_i)$ and tends to one by the threshold recurrence. The additive identity fails since $a_i>1$, $V_i\ge1$ and $U_i>0$.

At a periodic active coordinate a zero $D$ would give the rational input $-r_i/2$. Its next image is precisely the starting comparison in (8); a return after eight rows is impossible by the negative valuation at a prime of $a_i$, even if different from the active prime. Rational equality in one completion is equality in $\mathbb Q$. Independently, the tables give finite orders directly: at 2 an odd head has gap divisible by four and $v_2(D)=1$, while an even head gives odd $D$.

Outside $S$ the contribution to $C(D_i)$ is $(2U_i+r_iV_i)/2$: the numerator is a unit at every odd active prime and exactly divisible by 2 since $4\mid V_i$. This exceeds $U_i$. At phases 3,4,5 the active factors are respectively 30,15,30. Hence the claimed strict ratio $>15$. On positive fresh ordinary rows $0<r<2a$ and $b>3a$ give $2<D/b<8/3$. Taken literally beyond this domain, R226–227 is false: the initial $2/3$ chooses 3 and gives $D/b=3$; a zero-gap row gives 2. Neither affects separation of this specified point on $H$.

### Original verifier audit (V1–228)

| Lines | What is established and what is not |
|---|---|
| 1–36 | Standard library, positive valuation inputs and valid fresh-row preconditions. Stops before head one; does not test the pre-fresh reduction. |
| 39–91 | The last divided residue can be zero: it is a branch image, not a certified next branch. This is appropriate. Critical lifts and both $D$ arrays are fully checked. Simple images are tested only mod $p$; exact higher gains follow on paper, not from counting marked phases alone. |
| 93–125 | Correct rejection of all 11 lifts and correct dyadic congruences. The inverse construction targets one code, not all pair images or codes. |
| 126–155 | CRT, ordinary rows, initial input units, hit phases, end residues, square and exact quotient sizes agree. No multiple-lap match, marker or L3 proof is executed. R58–59 concern return residues, not the initial CRT seed. |
| 158–174 | Composite 15 legitimately tests simultaneous divisibility here; it is not a valuation base. The unsettled case lacks final individual orders; the initial $D$ is not compared to its printed decimal claim. |
| 177–192 | Correct finite defects on later positive rows, but the terminal denominator alone is omitted. No explicit negative-order, height or product accounting tests. |
| 193–209 | Seven primes only. Prefix inequality and final aggregate rises allow unrelated slack to mask a local error. No direct assertion of disjoint payments, exact partial drop, per-trigger pivot and rise, unequal-order equality, or (6) over intervals. |
| 212–228 | Exit 0 reproduced with 1,055 starts and 3,842 rows. Assertions must be enabled: optimization also removes `assert __debug__`. No test of D or asymptotic proof. R265 explicitly limits the claim to finite controls. |

The independent checker uses backward residue sets, homogeneous lifts, forward dyadic enumeration, exact rational subtraction and successive removal of slot overlaps. It exercises a grid of 2,639 starts (10,009 rows), plus named controls. Across the fee controls it saw 285 drops including 32 partial, 602 nonunit hits including 52 of weight above one, and no intersection. It also checks 12 rational content rows. These are finite implementation tests, not evidence by extrapolation.

## 3. Progress toward unconditional Odd Greedy

- **CycleExclusion:** removing the critical 11 escape and periodic addresses on $O$ leaves irregular simple addresses. Neither (6) nor (9) rules out all residual low cycles.
- **HighExclusion:** $H$ defeats a local ban on simultaneous hits even with bounded high heads. The uncapped estimates require no alphabet bound, but neither excessive fees nor early reuse is forced on every surviving seed.
- **L3 versus L4 versus L5:** fixed-word empty interior is not a general progression exclusion; measure zero does not eliminate a single integer. CRT replay need not keep a bounded seed. The non-diagonal point in D excludes no other point.
- **R249–255:** for fixed head, take the union over legal length-$N$ words of the ordinary surviving starts. These sets decrease. Finite bounded minima are nondecreasing integers and must stabilize, giving one infinite start. Conversely that start bounds all minima. Freshness proves the L5 equivalence. Forcing a contradiction to (6) or (7) would suffice; neither alternative has been established. Priority remains unassessed.

## 4. Required revisions

1. R12,75,239: specify complete phase-1 laps for necessity, excluding an initial incomplete fragment at an arbitrary rotation.
2. R226–227: replace “every ordinary row” with “every positive fresh ordinary row with $b_i>3a_i$.”
3. For stronger verifier coverage, add row-local payment and trigger assertions, endpoint/corridor tests, higher-precision returns and content checks; explicitly reject optimized mode. These are test improvements, not prerequisites for the paper implications. No exponent in (3)–(9) needs correction.

## 5. Reproduction

From the lab root:

~~~sh
python3 -B theory-exploration/round10/r10-redteam/verify_r10_rt_o.py
~~~

Observed exit status **0**. Last line: `R10-RT-O: PASS (finite checks only)`.
