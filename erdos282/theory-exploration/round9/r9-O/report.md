<!--
SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
-->

# R9-O · Switching head primes: relative precision and integer obstructions

[PROVED — PAPER] **Main result.** An open family must withstand a simultaneous choice of prime coordinates on which only finitely many odd head primes remain. At least one must recur on even heads and at least one on odd heads. Each recurrent prime needs its **own** convergent discounted loss sum (Theorem 1). This excludes closed languages with point-finite external supports and gives a test even when critical returns occur infinitely often. It is not just a derivative condition on a fixed word.

[PROVED — PAPER] **Applications, using finite checks below.** No open family can keep its even heads in $\{34,38\}$ with no two successive even heads both 34; runs of 38 are unrestricted. For $\{14,22\}$ even an isolated ordinary orbit is impossible, without a switch rule. Both statements allow every intervening odd head and every fee before applying necessary tests. Theorem 2 gives an uncapped integer obstruction by fee pressure; Theorem 4 excludes a class of genuinely aperiodic 13-itineraries on $O$.

[OPEN] No general ban on switching, no new open witness, no decision of arbitrary aperiodic $O$ or universal termination. In particular the first two-head application is **not** an L4 exclusion.

## 0. Conventions and logical scope

[PROVED — PAPER] Use [R8-O, §3](../../round8/r8-O/report.md), [R8-G, §§6–7](../../round8/r8-G/report.md) and the [O audit](../../round8/r8-redteam/report_OX.md). Labels govern the arguments beneath them. Rigor vocabulary: [LEAN VERIFIED], [PROVED — PAPER], [PROOF CANDIDATE], [EXACT COMPUTATION], [CONDITIONAL], [CONJECTURE], [OPEN]. No kernel verification or outside priority check is claimed.

On a fresh reduced tail write $a/b$ with $b$ odd, $b/a>3$, $n$ the least odd integer at least $b/a$. Reserve $d$ for the progression modulus; call the raw gap $r$. For a nonterminal row
$$
 r=an-b=g a',\quad 0<r<2a,\quad g=(r,b^2),\quad
 b'=F(b)=b(b+r)/(ag),\quad s=r/a.
$$
The gap is the representative of $a-b$ modulo $2a$; zero terminates. Consecutive heads are coprime, fees are odd, parity alternates, and head one terminates. These apply after the fresh cut, not to an arbitrary blocked prefix. We use the fresh-tail reduction of R8-G §1.

* L1: row language / local paths. L2: specified algebraic certificates. L3 here means a progression on which every sufficiently large admissible start survives indefinitely, subject to the stated prefix-closed restrictions. Fix one head and impose the initial congruence at the cut only. This includes a nonempty cell of an open trap. L4 means a single ordinary infinite start. L5 is termination for all starts.
* The L3 negatives also exclude **L2 certificates implying those progressions**, not arbitrary formal identities or thin images. An L4 negative in a class excludes L3 there by ordinary lifts, not conversely. None proves L5.
* L3 restrictions are imposed from the stated cut, and must pass to limits of prefixes: a violation is witnessed at finite time. This includes fixed bounds on visits per prime, even different bounds for different primes. It does not automatically include “eventually, at a start-dependent time” on just the ordinary integers. Theorems about a single L4 tail can start arbitrarily late.

## 1. Simultaneous loss with changing supports

### Theorem 1 — a finite-support path and its discounted budgets

[PROVED — PAPER] From any such L3 progression with indefinite survival for every sufficiently large admissible start under the stated prefix-closed restrictions (initial congruence at the cut only), one can select **one** infinite profinite legal path in its prefix closure with these properties:

1. All odd head factors belong to a finite set $S$ (one can take the odd primes of the initial progression modulus after refining for reducedness). Some odd prime occurs infinitely often on even heads, and some odd prime occurs infinitely often on odd heads. They need not be distinct.
2. For every recurrent odd head prime $p$, put $E_i=v_p(b_i)$, $N_i=v_p(b_i+r_i)$, $W_i=v_p(2b_i+r_i)$, $q_i=v_p(a_i)$. Count **relative critical** rows by
$$
 C_p(i)=\#\{j<i:W_j>E_j\}.
$$
With initial disk depth $h_{p,0}$, one has
$$
 \sum_{i\ge0}\frac{q_i}{2^{C_p(i)}}\le
 \sum_{i\ge0}\frac{(N_i-E_i)_+}{2^{C_p(i)}}
 \le h_{p,0}-E_0+1.                                           \tag{1}
$$
In particular, every recurrent prime needs infinitely many of its own critical rows. If their number through the $k$-th visit is at most $\log_2 k+O(1)$ for all large $k$, even that is insufficient: the visit terms then dominate a positive multiple of the harmonic series. No bound is assumed on head size, fee factorization, controller complexity or return lengths.

**Selecting the path.** A finite row decision reads only $b\bmod 2a$ and the truncated valuations for the fee. Once fixed, the row is continuous on that cylinder and maps independently in each coordinate. Thus any finite prefix realized with local coordinates is realized by arbitrarily large ordinary inputs via finite refinement and CRT. Conversely, no finite bad prefix can occur when the progression satisfies the restriction. In particular one may set **all** odd coordinates outside $S$ to zero. At such a prime the head is a unit; the fee absorbs the entire local gap factor, the output stays zero, and the next head is again a unit. Zero at one place is not an assertion about an ordinary denominator.

Keep full disks at the remaining places, making choices on their product. At an odd place, if the disk contains zero, set that coordinate to zero permanently. Otherwise write it $z+p^h\mathbb Z_p$, with $E=v_p(z)<h$, and track $t=h-E$, not $h$. First fix the gap by choosing residues at all head primes and at two. If $p\mid a$ and $h\le q=v_p(a)$, the chosen gap satisfies $-r\equiv z\pmod{p^h}$. Choose $b=-r$ there: the row is legal, $p\nmid g$, and the output is zero. More generally whenever $-r$ belongs to the disk this deletion works: $r$ is already fixed, the fee is exact, and $v_p(r)=E$ implies $p\nmid a'$. No deleted prime can recur. At a surviving place, with $q=v_p(a)$ possibly zero, $h>q$, $N=v_p(z+r)<h$ and the fee decision is fixed. Here $v_p(0)=+\infty$. In particular fixing the gap did not use up any extra digits there.

**Whole subdisk calculation.** Put $W=v_p(2z+r)$ and $e=v_p(ag)$. For $W<h$ the full image has depth $h+W-e$, by
$$
 F(z+p^h u)-F(z)=p^h u(2z+r+p^h u)/(ag).
$$
After scaling, the linear coefficient is a unit and the higher coefficient vanishes modulo $p$; successive digit lifting gives surjectivity. The output order is $E+N-e$, so $t'=t+W-N$. If $W\ge h$, choose a subdisk of depth $h+1$ with center $z+p^h j$ satisfying $v_p(2(z+p^h j)+r)=h$ (avoid one residue of $j$). Here $N=E$ and the same calculation gives $t'=2t+1$. This deliberate refinement gives a **reachable** disk, not a claim that the entire critical image is a disk.

For $v_p(r)\ne E$ we have $W=N=\min(E,v_p(r))$. At equality either $N>E$ and $W=E$, or $W>E$ and $N=E$, or both equal $E$. At a $p$-head $E=0$ and $N\ge q$. Hence, writing $T=t+1$,
$$
 T'\le 2^{\mathbf1_{W>E}}T-(N-E)_+.
$$
Loss and gain are disjoint. Divide by $2^{C_p(i+1)}$ and telescope to obtain (1). Relative precision counts loss upon **entry into a denominator shell**; an erasure need not be charged a second time. The construction fixes the valuations used in (1) for all lifts retained at that row.

**Two and simultaneity.** Keep an odd dyadic disk. At an even head $A$ refine to depth $\max(h,v_2(A)+1)$ for the gap; the odd derivative numerator then gives the full disk with $v_2(A)$ fewer digits. At an odd head only parity is read. If the next head $C$ is divisible by four, the derivative numerator has order one; an odd disk of depth $j$ maps onto depth $\max(3,j+1)$. At $j=1$ split modulo four: both images agree modulo eight by the odd square formula. For $v_2(C)=1$ it suffices to retain some disk by taking a noncritical subcenter and refining past its derivative order.

Whenever $A$ is a pure power of two and the depth is at most three, choose the least positive compatible odd gap (refine to three first if needed). It is at most 7. Otherwise make any compatible choice. Were all late even heads pure powers, the head-2 finite descent of R8-O Theorem 4 rules out 2; for $A=2^r$, $r\ge2$, a pair then gives depth $\max(3,h-r+1)$. Thus depth reaches three. The small gap gives head one or an odd prime $M\le7$, then $C\le8$ if still pure. From then on the 13-edge strict rank descent in R8-O §3 applies with exactly those least representatives. This contradicts survival. This use of the audited descent needs no common bound on when the pure tail starts.

All choices are made with a **shared** gap and fee: coordinates decide their own residues of the gap first, then the unique representative is used everywhere. The images retained are products, each with preimages in the previous product. Nested compact starting sets give a path satisfying all finite decisions. The pure-tail contradiction and finiteness of $S$ give recurrence on even heads; odd heads exceed one, giving recurrence there too. This proves the theorem.

### Reading (1) from a switching language

[PROVED — PAPER] **Consequences of Theorem 1.** No open family can have pairwise coprime odd parts of its even heads, even allowing arbitrary pure dyadic interludes. More generally this holds with any prescribed finite visit cap per odd prime on even heads. For a fixed progression of modulus $M$ (including initial unit restrictions), it suffices to impose these caps on odd primes of $M$. For a closed language in which every path has point-finite even support the same conclusion holds. Without closure, the selected profinite path need not inherit point-finiteness.

For consecutive $p$-heads $i<k$ the departure and incoming rows cannot be relative critical. On departure $N>E$; on arrival $v_p(r)>2E$ by the exact fee. Thus distance two costs precision without recovery. For longer corridors use the following **upper count** of critical opportunities; counting impossible extra hits is safe.

* A unit hit requires $p\nmid a_j r_j$, $b_j=-r_j/2\bmod p$. Start there and apply the actual rows modulo $p$ through row $k-1$. If a $p$-fee is encountered, stop **before** dividing and require zero input there. Otherwise require the output at $k$ to be $-r_k\bmod p$. Reject that hit if the test fails. All divisions before stopping are units.
* A nonunit hit has $E=v_p(r)>0$, $v_p(g)=E$ and leaves order $E$. To reach the next $p$-head, order must later decrease. Before its first decrease it is at least $E$; a decrease from $D$ requires $v_p(g)>D$ (if $v_p(r)\le D$ there is no decrease). Thus this corridor spends at least $2E+1\ge3$ fee digits at $p$. If $p^3\nmid\prod_{j=i}^{k-1}g_j$, count **no** nonunit hits; otherwise one may count all interior $p$-fee rows.

These tests only use the row data, including the exit gap at $k$. Replace $C_p$ by any such upper count in the divergence test, starting at the first visit (discarding a finite prefix changes only a constant). If every candidate finite-support path with the required recurrences fails for even one recurrent prime, there is no L3 family. In particular it suffices that every odd prime recurring on even heads eventually has only sterile corridors. The same reasoning allows sparse exceptions as in (1). This is a necessary condition on a selected path, not a guarantee that every branch of an open family obeys the bound.

[PROVED — PAPER] **Four-row example.** At a given recurrent $p$ allow arbitrary switches between distances two and four. On the four-row returns suppose the three intervening heads, all four fees and the exit gap $r_k$ are $1\bmod p$. From the first intervening head the maps are $x(x+1), x(x+1), x^2$ in succession. A critical start on the first or second gives respectively $9/256$ or $1/16$ at re-entry, which must equal $-1$. Thus for $p\notin\{5,17,53\}$ neither can pay. This excludes openness when such recurrence is compulsory; there is no restriction on the other primes in the fees beyond the stated residues and actual legality.

[EXACT COMPUTATION] At 29 the ordinary residue test at the first intervening head has two simple solutions, 9 and 19. So sterility is not emptiness of this local test. The exceptions above are zeros of the critical tests, not existence claims.

**Seven-point assessment — Theorem 1 (including its tests).** (1) New relative disk budget, simultaneous zero choices and sparse-hit obstruction vs R8's single alternating prime. (2) Unconditional necessary condition for L3. (3) Unbounded alphabets, arbitrary fees and infinitely many support rules. (4) Resolves the point-finite and specified low-recovery subcases of the switching question, not all of it. (5) Can force a finite-support path and charge critical recoveries at their own places across switches. (6) Directly filters Odd Greedy progression certificates, not isolated starts. (7) External priority unverified.

## 2. Why modulus two taxes regeneration

### Theorem 2 — a two-row fee floor and an uncapped L4 exclusion

[PROVED — PAPER] Write an odd-to-odd passage as $M\xrightarrow{u}A\xrightarrow{v}L$ (arrows are fees), $A$ even. Set $P=uv$. Then
$$
 PL<4M,\qquad PL\equiv-M\pmod{\gcd(8,2A)}.                     \tag{2}
$$
If $M\equiv L\bmod4$, then $P\ge3$. If $M\equiv L\bmod8$ and **either** $4\mid A$ **or** $3\mid A$, then $P\ge7$. Consequently there is no infinite ordinary tail with odd heads in a single class modulo eight and every even head divisible by four or three. In particular the odd heads may have arbitrary exponents in any prime set consisting of primes $1\bmod8$ (for example $\{17,41\}$), with unrestricted switching among those even heads.

**Proof.** Let $l$ be the odd label at $M$, $y$ the denominator at $A$. Then $uy=Ml^2-uAl$, $y\equiv A-vL\bmod 2A$. Since $l^2=1\bmod8$ and $A(l+1)=0\bmod2A$, substitution proves (2); multiply the two strict gap bounds for its inequality. The first floor follows modulo four, the second modulo eight when $4\mid A$. For $3\mid A$, we have $3\nmid v$, and if $3\mid u$ then $v_3(u)$ is positive even by the incoming exact fee at a 3-head. Thus $P=3$ is impossible, while $P=3\bmod4$. With the floor seven the next odd head is strictly less than $4M/7$.

More generally, in $k\ge1$ consecutive passages let $H$ count those meeting the seven test and $J$ those meeting only the three test. Even for irregular paths, with initial odd head $M_0$,
$$
 7^H3^J \le \prod P < 4^k M_0/M_k \le 4^k M_0/3.             \tag{3}
$$
The last comparison requires $M_k\ge3$; for an arbitrary finite segment stop at $4^k M_0/M_k$. Thus on an infinite tail under the single-class-mod-eight hypothesis, if $R$ even heads are neither divisible by four nor by three, one needs $7^{k-R}3^R<4^k M_0/3$. This permits exceptions but forbids, for example, $R\le k/2$ infinitely often since $21>16$. This is an integer obstruction, not a statement about open images.

**Reverse diagnosis from the general precision rule.** For progression modulus $d$ the R8-G row cost is $v_p(ag)$ and the coefficient credit is capped at $\min(h,v_p(2b+r))$. At $d=2$ parity forces exactly one even head per pair. For an order-one even head the preceding numerator $2b+r$ is divisible by four, giving a potential extra derivative digit; for higher order it has order exactly one. The even row itself has no dyadic credit. Pointwise merging at depth one can still matter, as in Theorem 1; derivative balance alone would give a false obstruction. In the class of (3) with common odd residue mod eight, sufficiently many order-one heads **prime to three** are forced even without a disk argument. So the dyadically more favorable phase cannot simply be discarded.

At every modulus and for $\ell\ge1$ the exact product is $\prod_{i<\ell}s_i=(a_\ell/a_0)\prod_{i<\ell} g_i<d^\ell$. In particular on a closed odd word $\prod g_i=\prod s_i<2^\ell$. This bound also couples the different odd-place budgets: for each $p$ count completed consecutive-$p$-head intervals in the prefix with a nonunit critical hit, say $B_p$. They are disjoint at that prime. Then
$$
 \prod_{p\ {\rm odd}} p^{3B_p}\ \mid\ \prod_{i<\ell}g_i
       <2^\ell a_0/a_\ell .
$$
Overlaps at distinct primes are harmless by unique factorization. The bound is on **intervals**, not on the number of critical rows inside one. It cannot charge a unit critical hit.

At modulus two a fresh head one cannot pay for any of these events: its denominator itself is eligible. Hence every odd phase demands an external prime and a denominator unit there. For contrast, the already known R8-G seven rows at modulus seven have four head-one phases and fee product $5\cdot2\cdot2\cdot37=740$, above $2^7$; 37 is in the gap and fee, not a head. The general clock and external critical gains there do not contradict either (2) or (1). This comparison does not assert that every larger modulus has a regeneration witness.

**Seven-point assessment — Theorem 2.** (1) Adds the joint mod-eight/3 fee floor and density bound to R8's product and dyadic tests. (2) Unconditional. (3) Unbounded heads, including fixed prime sets and irregular exceptions. (4) Answers the requested restricted L4 and reverse-diagnosis questions, not general termination. (5) Converts residue restrictions into compulsory ordinary head contraction without assuming a period. (6) Applies to actual fresh Odd Greedy tails and hence to any proposed realization there. (7) External priority unverified.

## 3. Two concrete mixed-support tests

### Theorem 3 — unrestricted intervening heads and fees

[PROVED — PAPER] With the finite calculations below:

* **L3.** Even heads in $\{34,38\}$, forbidding only $34\to34$ in the even subsequence, cannot support an open progression. Both have dyadic order one and their odd parts are distinct. The number of intervening 38's is not prescribed.
* **L4.** No ordinary infinite tail has even heads in $\{14,22\}$, with **any** switch rule, including no switches. This argument actually excludes even a legal infinite profinite path in that language.

**Necessary bridge test.** In this section write $A\xrightarrow{u}m\xrightarrow{v}B$ for an even-to-even bridge. Exhaust all odd $m>1$ and odd $u,v$ with $um<2A$, $vB<2m$, $(A,um)=(m,vB)=1$. Here $uv<4A/B<7$ in both applications. Therefore $(m,u)=(B,v)=1$: a common incoming prime requires a positive even fee order, hence fee at least nine. For the first label $l$ and middle denominator $y$ we have
$$
 uy=A l^2-um l,\qquad y=-vB\bmod m.
$$
It follows that $-ABuv$ is a square modulo $m$ (multiply by $A$). For a following bridge $(B,w,n,t,C)$ the identical reasoning at $B$ requires $-mnvw$ square modulo $B/2$, and (2) requires $m+vwn=0\bmod4$. These are only necessary tests; no square-root sufficiency is assumed.

**Local states, one digit per recurrent prime.** If both even heads occur infinitely often use both odd parts as primes. If only one recurs, pass to the constant tail and use its odd part. All are at least seven, so none divides a fee. Once it divides a denominator it persists by $b'=bl/g$, impossible at the next corresponding head. Thus all denominators are units at each tracked prime. Also $p\nmid m$: in a mixed bridge this follows from coprimality, and in a same-head bridge in these applications it is checked on the surviving bridge list before forming states.

At each $p$ take all nonzero residues $z,y,t$ before, midway and after the bridge satisfying
$$
 Au y=z(z+um),\qquad mv t=y(y+vB)\pmod p.
$$
When $p\mid A$ require $z=-um$ and allow every nonzero $y$. Mark a hit at $p$ if $(2z+um)(2y+vB)=0\bmod p$. A vertex records the bridge, input and output tuples and the hit bits, merging duplicates. Join matching output/input tuples at the same even head subject to the two neighboring square/parity tests. Repeatedly prune vertices missing predecessors or successors. Every infinite path eventually stays in the remaining graph: each pass can discard at most the first vertex of an already surviving infinite suffix. A nonempty core is not proof of lifting.

[EXACT COMPUTATION] Standard-library verifier, functions `bridges`, `choices`, `transfer`, `trim`. Counts after the bridge test, before pruning, after pruning, distinct projected bridges after pruning, and surviving vertices marked at the respective primes:

|even heads|tracked primes|bridges|vertices|core|projections|hits|
|---|---|---:|---:|---:|---:|---|
|34,38 (no 34 repeat)|17,19|31|4076|258|16|31,0|
|14 only|7|3|9|0|0|0|
|22 only|11|9|45|0|0|0|
|14,22|7,11|29|683|25|6|8,1|

[PROVED — PAPER] **Why the first row suffices.** On the path supplied by Theorem 1, 38 recurs. If eventually constant, its 19-head returns are distance two and sterile. Otherwise both primes recur. All late 19-inputs are units and the core has **zero** 19-hits; the 17-hits cannot pay for any 19-division. Thus (1) diverges at 19. This uses a common surviving path, not independent optimization of the two projections. The nonempty outer graph is not an L4 witness.

[EXACT COMPUTATION] The last row projects to exactly the following $(A,m,B)$, all with $u=v=1$:
$$
 (14,25,14),\ (14,27,22),\ (22,17,22),
 (22,27,14),\ (22,31,14),\ (22,41,22).
$$
Deleting the 25 bridge and pruning again gives the empty graph.

[PROVED — PAPER] **Why this kills even an isolated path.** The singleton rows handle eventual constancy. In the mixed case 25 must recur and is followed from 14 by a 27 bridge (two 25 bridges violate (2)). In particular 3 must remain a denominator unit throughout this unit-fee tail. But from $z=1,2\bmod3$ at $14\to25\to14$, the middle residues $z(z+25)/14$ are respectively 1 and 0; both give output zero under $y(y+14)/25$. No subsequent fee can restore a unit. This contradiction uses no free digit and no periodicity.

**Seven-point assessment — Theorem 3.** (1) New switching classes beyond R8's constant-prime and power-of-two cases; neither is under the cap 16. (2) Unconditional with the displayed exact finite checks. (3) All lengths, all allowed switching schedules, not a search for a longer period. (4) Resolves concrete mixed-prime L3 and irregular L4 subcases. (5) Separates an unpaid recurrent place from a graph with many hits elsewhere, and detects forced loss of a third unit in the second class. (6) Directly rules out the corresponding tails at their stated levels for #282. (7) External priority unverified.

## 4. An aperiodic integer test on the forced word O

### Theorem 4 — exact match valuation with an ordinary square factor

[PROVED — PAPER] Fix the R8-G phase convention
$$
 O=(8,11,16,13,16,11,8,13),\qquad g_i=1,\quad r_i=a_{i+1}.
$$
Cut at phase zero, set $B_j=b_{4j}$ (block indices), and let the branch symbol be the **actual input residue** $B_j\bmod13$. For $i<j$ of equal parity let $L(i,j)$ be the common prefix length of the two symbol suffixes. On an ordinary infinite realization,
$$
 L(i,j)=v_{13}(B_j-B_i),\qquad
 B_i^2\,13^{L(i,j)}\mid B_j-B_i,\qquad
 B_i^2\,13^{L(i,j)}\le B_j-B_i < B_0^{16^j}.                  \tag{4}
$$
In particular a prescribed itinerary with unbounded $L(i,j)/16^j$ over such pairs is impossible, **even if it is aperiodic**. This is a very long repetition test, not a bound excluding typical aperiodic words.

**Proof.** The allowed block inputs are $4,11$ at phase zero and $6,9$ at phase four. On either branch all four derivative numerators are 13-units. Two inputs in the same branch agree modulo 13 through the input to the fourth row. The secant multiplier on each row is $(b+\tilde b+r)/a$. Thus the block loses exactly one valuation digit (only the fourth head costs a digit). At the first different branch the valuation is zero. Infinite agreement would force equality, impossible by strict ordinary growth. This proves the first equality.

On the unit-fee word $B_i$ divides every later denominator. It is coprime to every head in the word since those heads all recur. For $t\ge4i$, reduce
$$
 b_{t+1}\equiv (a_{t+1}/a_t)b_t\pmod{B_i^2}
$$
using $B_i\mid b_t$ and invertibility of $a_t$. The linear multipliers telescope to one at the same phase. Thus $B_i^2$ divides the positive difference independently of its 13-part. Finally each label is below $b_t$ since $a_t\ge8$ and $b_t/a_t>3$, so $b_{t+1}<b_t^2$. This proves (4). It is the ordinary height comparison, not the local existence of inverse branches, that gives the obstruction.

**Explicit irregular family.** At each phase choose the smaller allowed residue except at increasing marker positions $t_n$, where the larger one is chosen. Start at $t_0=2$ and choose any
$$
 t_{n+1}\ge (n+1)16^{t_n+3}+t_n+4 .
$$
There are infinitely many markers and their gaps tend to infinity, so the phase-coded word is not eventually periodic. Take $i=t_n+1$, $j=t_n+3$. Then $L(i,j)\ge t_{n+1}-j$, contradicting (4) for every fixed $B_0$. This local word is not disqualified by the branch grammar: each allowed disk maps onto all of $\mathbb Z_{13}$ by unit-slope lifting after rescaling. Every finite string therefore lifts there, and nested cylinders give a 13-adic realization. The other places may independently use the R8-G §7 paths for this fixed head word. This separates locally coherent aperiodic choices from ordinary starts; it does not separate all aperiodic choices.

[EXACT COMPUTATION] Both branch lists and all stated unit slopes are recomputed. The eight-row control $8/24292165005$ from [R7-O's verifier](../../round7/r7-O/verify_r7_o.py) ends at a denominator of bit length 7984 with $B_2-B_0=0\bmod B_0^2$, and $B_0,B_2=4,11\bmod13$ respectively. This checks the square factor and a zero match length, not an infinite orbit.

**Seven-point assessment — Theorem 4.** (1) Finite agreement plus square divisibility, beyond R8-G's infinite-agreement contradiction. (2) Unconditional necessary integer bound. (3) Infinitely many nonperiodic marker schedules, with arbitrary sufficiently large gaps. (4) Excludes a specific irregular class on $O$, not all L4 realizations. (5) Provides a seed-independent divergence test for finite repetitions even when every local prefix is possible. (6) Applies to the residual cap-16 word of #282 after phase alignment. (7) External priority unverified.

## 5. Reproduction and remaining boundary

[EXACT COMPUTATION] From the lab root, assertions enabled:

    python3 -B theory-exploration/round9/r9-O/verify_r9_o.py

Observed exit 0, final line `[EXACT COMPUTATION] PASS`. The seven finite disk examples include a paid relative critical tie and an incoming erasure. They check normalized secants, not infinite disk induction. The bridge computation works with a single residue digit at each tracked odd prime, not a sequence of increasing CRT precisions. No period length is enumerated.

[OPEN] An active finite set of odd primes could keep returning through sufficiently many genuine unit critical rows; (1) and the fee bound alone do not forbid that. Convergence is not sufficiency, the nonempty mixed core is only an outer test, and (4) leaves short repetitions unconstrained. No conclusion here rules out all L2 objects, all L3 traps, all L4 starts or proves L5.

## Audit Revision Log (Post R9-RT-O)

L3 requires indefinite survival, not just a progression of starts. The strict products require positive length. In (3), $3/11\to4/55\to1/165$ gives $M_1=1$ and $P=5>4M_0/3=4$, so the final comparison cannot cover all finite segments. Added assertions for both simple lifts at 29, the ordered middle residues through 25 and the 7984-bit control.
