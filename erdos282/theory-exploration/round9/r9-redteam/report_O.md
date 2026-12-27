<!--
SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
-->

# Task 056 · R9-RT-O · Independent audit of Odd Greedy

## 1. Executive verdict table

References **R** and **V** are line numbers in the submitted `report.md` and `verify_r9_o.py`. No fatal gap found in the four infinite-tail conclusions. The final inequality of (3) can fail on a finite passage ending at head one. This changes its scope, not the L4 exclusion. The finite controls below are independent of the submitted code.

| Claim | Verdict | Finding |
|---|---|---|
| R8–12, 16–27: fresh cells, levels, scope | PASS WITH MINOR REVISION | State infinite survival explicitly in the L3 premise. |
| R31–50, 68: Theorem 1, simultaneous selection and finite support | PASS | One profinite start, finite ordinary replays, not an infinite integer CRT solution. |
| R36–46, 52–62: relative recursion, (1), harmonic obstruction | PASS | The critical refinement is a reachable subdisk. |
| R64–68: dyadic choice, recurrence on both parities | PASS | Uses the descent inside R8-O, not its L3 conclusion on a single path. |
| R72–79: caps, pairwise coprimality, closed point-finiteness, corridor tests | PASS | Count completed intervals and use upper bounds for hits. |
| R81–85: distances 2/4, exceptions and simple roots | PASS | Independently checked simplicity, not just root count. |
| R89–97: Theorem 2, (2), both floors, uncapped L4 and prime-set corollary | PASS | Modulo four already excludes 5. |
| R99–103: (3) for a finite segment | PASS WITH MINOR REVISION | Require positive length and final odd head at least 3 for the last comparison. |
| R103–116: density obstruction, dyadic diagnosis, product and prime coupling, comparison | PASS | Infinite-tail conclusion unaffected. |
| R120–141: Theorem 3, bridge completeness and pruning | PASS | Necessary graph, not a lifting criterion. |
| R143–150: 34/38 counts, hits and L3 exclusion | PASS | No 19-hit in the joint core. |
| R146–161: 14/22, singleton counts, projections and profinite exclusion | PASS | A recurrent 25 forces loss of the required 3-unit. |
| R165–185: Theorem 4, branches, exact valuation, square and growth in (4) | PASS | Only the product of multipliers is one. |
| R187–195: markers, local coherence, finite control and cap alignment | PASS | Every finite prefix lifts, not necessarily at bounded height. |
| R199–203, V12–234: supplied computation and coverage | PASS WITH MINOR REVISION | Output reproduced; identify or assert the printed but untested particulars. |
| R12, 26–27, 85, 116, 161, 195, 205: strength and remaining boundary | PASS | Restricted exclusions only. No external priority judgment. |

## 2. Detailed findings by probe

### Theorem 1 · R18–85

**Underlying cells (R18–27).** With $Y=b/a$ and $s=n-Y$, the next reciprocal is $nY/s=Y+Y^2/s>n$ for $Y>3$, $0<s<2$. The label remains fresh. Before this cut labels strictly increase and reciprocals grow; bounded reciprocals would eventually require all successive odd labels, impossible by divergence of their reciprocal sum. A skip above the threshold gives freshness as in R8-G:20–29. The least odd label gives exactly $r=(a-b)\bmod 2a$ in $[0,2a)$. Since $(a,r)=1$, multiplying $bn$ by $a$ modulo $r$ gives $b^2$, proving the exact fee. It is odd, so $r/g$ has parity opposite $a$ and is coprime to it. Head one terminates at $n=b$.

**Selection (R25–35, 48–50, 68).** Assume that all sufficiently large admissible starts in the progression survive forever. Refine around one admissible residue to include oddness and units at every initial head prime. Write the resulting modulus as $D$. Inside its profinite residue class the only fixed coordinates are disks at $p\mid D$; include all odd such primes in $S$, even those not yet used by a head. Setting the rest of the odd coordinates to zero is legal in the product, not in the positive integers. At an external prime the head is a unit and the fee takes the whole $p$-part of $r$, so $p\nmid a'$ and $F(0)=0$ there. Induction preserves this invariant. The dyadic class is never zeroed.

Only the initial coordinate tuple must satisfy the original progression. Later denominators need not belong to it. Every finite decision reads a finite modulus: $2a$ for the gap, and for each $p\mid r$ only enough to compute $\min(v_p(r),2v_p(b))$. Division by a fixed integer is continuous on its integral domain. Pulling back a finite decision list thus gives a neighborhood of the chosen start; intersect with the starting class, then apply finite CRT and take arbitrarily large representatives. This also replays a terminal or forbidden prefix if one occurred. The verifier illustrates this with $37\bmod60$ inside $7\bmod30$ at head 10 and external zeros to finite precision, not a survival example.

Choose a single gap by CRT at the head primes and two, then a single fee using all coordinates. A disk containing zero can be frozen there, since reducedness prevents a current head factor there. Otherwise $E<h$. If $h\le q$, the chosen $-r$ belongs to the disk and preserves even the chosen residue modulo $p^q$. Whenever $N\ge h$ one may likewise choose $-r$: $v_p(r)=E$, the fee absorbs that factor, and the output is zero. This deletes the place, not the current row. Every recurrent place therefore has $h>q$, $N<h$ and fixed fee order throughout its retained disk. Images of the restricted products cover the next products coordinatewise. Pull back each successive closed choice to the compact starting product: the sets are nested and nonempty by this coverage. Their intersection supplies one path with all the decisions, not separate prime-wise itineraries.

**Precision (R36–46, 52–62).** Write $e=v_p(ag)$ and $R_p=v_p(r)$. For $W<h$ the difference quotient after removing $p^{h+W-e}$ is a polynomial in the displacement digit with unit linear term and higher coefficient divisible by $p$. Every residue has a unique next digit by substitution, hence full depth $h+W-e$. The new denominator order is $E+N-e$, giving $t'=t+W-N$. When $W\ge h$, $N=E$ and exactly one of the $p$ subcenters at depth $h+1$ has derivative order greater than $h$ since 2 is invertible. Use any other one. Depth becomes $2h+1-e$ and order $2E-e$, giving $2t+1$, also at a zero derivative center before refinement.

| Surviving case | $t'$ | Charge or credit |
|---|---|---|
| $R_p<E$ | $t$ | $N=W<E$, no charge |
| $R_p>E$ | $t$ | $N=W=E$, no charge |
| $R_p=E,\ N>E$ | $t-(N-E)>0$ | $W=E$ |
| $R_p=E,\ N=W=E$ | $t$ | neutral |
| $E<W<h$ | $t+W-E$ | $N=E$; $W=E+1$ gains one |
| $W\ge h$ | $2t+1$ | $N=E$; includes $W=E+1=h$ |

For equal orders normalize by $p^E$: cancellation of $b+r$ and $2b+r$ cannot coincide. At 3 the two forbidden ratios exhaust the units, so the equal-order neutral case disappears, not the $R_p>E$ case. A putative $t=0$ is a disk containing zero, already deleted. At a head prime $E=0$, $N\ge q$. Thus with $d_i=(N_i-E_i)_+$, $c_i=[W_i>E_i]$ we have $q_i\le d_i$, $c_i d_i=0$ and $T_{i+1}\le2^{c_i}T_i-d_i$. The finite telescope is
$$
 \sum_{i<n}2^{-C_p(i)}q_i\le\sum_{i<n}2^{-C_p(i)}d_i
 \le T_0-2^{-C_p(n)}T_n .
$$
The loss uses the **pre-row** count since any nonzero loss has $c_i=0$. Monotonicity proves (1). Finitely many hits leave infinitely many uniformly positive charges; at most $\log_2 k+O(1)$ hits through visit $k$ give a harmonic lower bound. Neither test requires periodicity.

**Exact R8-O match (R64–68).** R8-O:157–162 assumes a full progression of sufficiently large fresh reduced inputs at a fixed head and a restriction **from the start**, in particular “Every even head is a power of two.” Eventual purity on one profinite branch does not meet this hypothesis. R9 uses the constructive proof at R8-O:174–205, also audited at R8-RT-OX:144–160, which does apply:

* At $A$ even, $2b+r$ is odd. Refining to $H=\max(h,v_2(A)+1)$ fixes its dyadic gap residue and gives full depth $j=H-v_2(A)$. At an odd head only parity is needed and fees are odd. For $4\mid C$ the derivative numerator has order one. For $j\ge2$ the output depth is $j+1$; at $j=1$ both halves modulo four cover the same depth-three disk since $y^2=1\bmod8$ and $vC(y-1)=0\bmod8$. For $2\parallel C$ choose any nonzero-derivative subcenter and refine beyond its order. No fixed depth formula is needed there.
* For small prime gap $M=3,5,7$ survival forces fee one. A pure return has $vC<2M$, $(M,vC)=1$, $An^2+vC=0\bmod M$ and least next gap congruent to $C-(1+vC)/(Mv)$ modulo $\min(8,2C)$. The verifier splits every even gap by its two-part, tests all labels modulo $M$ and computes the next residue from all odd inputs. All 13 edges strictly decrease the R8 ranks or end at 1. From head 2 only 3 can continue, and reachable heads stay at 2 or 4, where the gap is exact without free digits.
* On a pure suffix avoiding 2, $A=2^r$, $r\ge2$. Pair depth is $\max(3,h-r+1)$, decreasing above three. At depth at most three, refine to three and force the least odd representative modulo eight by a lift modulo $2A$. No odd head prime constrains this choice at $A$. A surviving gap gives $M\le7$ and $C<2M$, hence $C\le8$ if pure. Depth returns to three; the table now applies even at 8. This is a strategy fixed before knowing the suffix, not a freedom to change a previously fixed integer.

Thus infinitely many even heads have odd factors; all odd heads exceed one. Finiteness of $S$ gives both recurrences. No simultaneous recurrence at a specified prime was assumed.

**Consequences (R72–85).** Pairwise coprime odd parts impose cap one; prescribed finite caps on just $S$ suffice. A closed language all of whose paths visit each prime only finitely on even heads also passes its restriction to the selected path. Start-dependent finite counts on ordinary inputs alone do not. At consecutive $p$-heads $i,k$, departure has $N>E$; the incoming row has $R_p>2E$, hence $W=E$. Distance two has no interior recovery. For an interior unit hit, $p\nmid ar$ and $b=-r/2\bmod p$. Forward reduction is valid until the first $p$-fee, whose input must be zero modulo $p$; without such a fee the exit must be $-r_k$. This test can overcount, not undercount.

A nonunit hit has $R_p=E>0$, $N=E$, fee order $E$, output order $E$. The next head visit requires a unit. At the first later decrease from $D\ge E$ before or on entry, the current head is a unit. If $R_p\le D$, then $N\ge R_p=v_p(g)$ and there is no decrease. Otherwise $N=D$ and $v_p(g)>D$ is necessary. Total fee cost is at least $2E+1$. This is about the **product in a completed corridor**:

* From $18/347$ the heads are $18,31,20,3$ with fees $1,3,9$. A nonunit hit at 31 and an erasure at 20 attain three digits without a single cubically divisible fee. From $6/655$ the fees $1,1,1,9,1$ return to a 3-head with no nonunit hit.
* A single square fee can itself be a hit: $11/477$ has gap 18, fee 9, $E=2$. At $29/3861$ gap 54 gives fee 27 and a hit with $E=3$. They would still need a later decrease. A cube in the product permits counting candidates; it does not certify a hit.

Upper counts only shrink the discounted lower test, so divergence still excludes openness. For distance four under R81 the intervening maps are $f,f,x\mapsto x^2$, $f(x)=x(x+1)$. Starting at $-1/2$ on either possible row gives $9/256$ or $1/16$. Matching $-1$ requires $p\mid265=5\cdot53$ or $p\mid17$. All fees are units there. At 29 the only roots are 9 and 19, each with one lift modulo $29^2$. This excludes compulsory sterile recurrence on the selected path, not every local return or every ordinary start.

### Theorem 2 · R89–116

**Floor (R91–97).** Multiplying $uA<2M$ and $vL<2A$ gives $PL<4M$. For input $b=Ml-uA$, $uy=bl$ and $y=A-vL\bmod2A$ give the stronger exact congruence
$$
 M l^2+PL\equiv uA(l+1)\equiv0\pmod{2A}.
$$
Since $l$ is odd, reducing modulo $\gcd(8,2A)$ proves (2). **$A$ is even**, so this gcd is 4 or 8, never 2. Common odd residues modulo four give $P\equiv3\bmod4$, excluding 1 and 5. If $4\mid A$ and $M\equiv L\bmod8$, then $P\equiv7\bmod8$. If $3\mid A$, the next fee $v$ is prime to 3; on entry $v_3(uA)>2v_3(b)$, so $v_3(u)=2v_3(b)$. Thus 3 cannot occur as the product, leaving at least 7. The 3-case actually needs only common residues modulo four. Contraction $L<4M/7$ proves the stated L4 exclusion, including products of primes $1\bmod8$ such as 17 and 41, with no exponent cap.

The exact congruence gives $PL\equiv-Ml^2\bmod3$ if $3\mid A$. Only for unit $l$ does this imply $3\mid PL+M$; $M$ is a unit and $3\mid l$ iff $3\mid b$ here. Direct fresh examples:

| Start | $(M,A,L)$ | $(u,v)$ | Test |
|---|---|---|---|
| $13/47$ | $(13,18,7)$ | $(1,5)$ | $5L\equiv-M\bmod6$ is possible, but the heads disagree modulo four. |
| $29/381$ | $(29,6,7)$ | $(9,1)$ | $PL+M=92$ is not divisible by 3. |
| $13/619$ | $(13,18,5)$ | $(1,7)$ | Common class modulo eight, floor attained. |

**Density (R99–105).** Count seven-test cases first, then three-only cases, then use $P\ge1$ elsewhere. Multiplying the strict bounds for $k\ge1$ telescopes to $4^k M_0/M_k$. The last inequality in (3) requires $M_k\ge3$. If arbitrary finite segments are included, $3/11\to4/55\to1/165$ has $P=5$ but $4M_0/3=4$. This is a wording issue on the intended infinite tail. Under common residues, $H=k-R$, $J=R$. Products 1 and 5 are impossible, 3 is confined to exceptions, and products at least 7 may also occur there. For $R\le k/2$ the lower bound is at least $21^{k/2}$ even for odd $k$. Thus $(\sqrt{21}/4)^k<M_0/3$ would be necessary. This fails eventually for fixed $M_0$, not necessarily at small $k$; $13/619$ passes at $k=1,R=0$. There is no strict product bound at $k=0$.

**Coupling (R105–114).** For a positive number $\ell$ of fresh rows, $s_i=g_i a_{i+1}/a_i<d$ gives the exact endpoint ratio in $\prod g_i=(a_0/a_\ell)\prod s_i$. Only the upper bound uses $2^\ell$ at $d=2$. For each odd $p$, half-open completed intervals $[i,k)$ between successive visits are disjoint. The preceding cost proof gives at least $3B_p$ fee digits, including at 3. Unique factorization combines the bounds even for identical intervals at distinct primes. In the verifier $12765/126727399579033$ visits $25442,3389,30$ with fees $1,15,225$: simultaneous nonunit hits at 3 and 5 in the middle row give exactly $3^3 5^3$. There is no such charge per hit or for unit hits. For the cited R8-G:31–34 word four heads are one, the fees multiply to $740>128$, and 37 is not a head factor.

### Theorem 3 · R120–161

**Exhaustiveness (R127–139).** Cutting to the next even head loses at most a prefix. The two gaps are $r=um$, $s=vB$, with $m>1$ odd, $u,v$ odd, $0<r<2A$, $0<s<2m$, $(A,r)=(m,s)=1$. The largest ratio $4A/B$ is at most $88/14<7$ in these families. Thus $uv<7$. A prime common to a fee and its destination head would occur in that fee to positive even order, impossible below 9. Since $uy=Al^2-uml$ and $y=-vB\bmod m$, we need $Al^2=-uvB\bmod m$. Multiplication by the unit $A$ gives precisely the square test, including composite $m$. For neighbors through $B$, the direct label test is
$$
 m l^2+vwn=0\bmod 2B .
$$
Because $B/2$ is odd and $m$ a unit modulo $2B$, odd squares modulo $2B$ combine the mod-four condition and the square test modulo $B/2$ by CRT.

Each tracked prime is at least seven and never divides a fee. A denominator multiple persists by $b'=bl/g$ even at a later division by a head, contradicting reducedness at its next visit. The bridge enumeration asserts $p\nmid m$ on **all** retained bridges before forming states. The verifier enumerates raw gaps and divisors, solves both equations jointly over the product of tracked primes using all unit middle residues, and merges only equal bridge/endpoints/hit masks. If $p\mid A$, the first equation forces $z=-um$ but imposes no further condition on $y$ there. Unit input turns $W>E$ into the stated derivative-zero test. This overapproximation loses no legal transition.

Edges match the full output to the next input, the common head and the direct label congruence. Queue deletion of sinks then sources leaves a suffix of every infinite walk: a sink cannot lie on one, and a source can remove only its current first position. Connecting paths may remain. No claim of simultaneous lifting follows.

| Even heads | Bridges | Vertices | Arcs before pruning | Core | Projections | Marked vertices in prime order |
|---|---:|---:|---:|---:|---:|---|
| 34,38 | 31 | 4076 | 13973 | 258 | 16 | 31, 0 |
| 14 | 3 | 9 | 0 | 0 | 0 | 0 |
| 22 | 9 | 45 | 40 | 0 | 0 | 0 |
| 14,22 | 29 | 683 | 1205 | 25 | 6 | 8, 1 |

**34/38 (R124, 145, 150).** Exactly $(34,34)$ is removed before enumeration; both mixed directions and $(38,38)$ remain. Hence 38 recurs. An eventually constant 38 tail has sterile distance-two 19-returns. Otherwise both recur, so both unit restrictions hold and the joint core has no 19-hit, despite 31 vertices marked at 17. In either case the infinitely many 19-visits violate (1) on the selected L3 path. This is not an L4 obstruction.

**14/22 (R125, 146–159).** The singleton graphs exclude either constant suffix without illegitimately tracking an absent prime. In the mixed core every fee is one, with precisely
$$
 (14,25,14),\ (14,27,22),\ (22,17,22),\
 (22,27,14),\ (22,31,14),\ (22,41,22).
$$
Removing every 25 vertex even from the unpruned graph leaves no infinite future. Thus 25 recurs. Its only core successor is $(14,27,22)$, since $25+25\not\equiv0\bmod4$. Modulo 3 the entire relation $(z,y,t)$ through 25 is $(0,0,0),(1,1,0),(2,0,0)$: both divisors 14 and 25 are units. Once zero, always zero by multiplication by the integral label on the unit-fee suffix. The next 27 head requires a unit. Earlier fees, starting at 22, revisits, higher 3-adic digits or additional dyadic restrictions cannot evade a contradiction in this necessary projection. It excludes even a profinite infinite path.

### Theorem 4 · R165–195

**Phase and match (R167–179).** Rebuilding the cited R8-G:185–226 cap-16 outer graph gives 2378 vertices, 2635 edges, 299 after sink deletion and 112 after source deletion. All core fees are one; the nine-head windows are exactly the eight rotations with first head repeated. Thus the conditional phase alignment is valid. The argument for (4) itself only needs the displayed word.

Modulo 13, evaluating three unit divisions and testing $b=-r$ before the fourth yields exactly $4,11$ at phase 0 and $6,9$ at phase 4. All four derivative numerators are units on these branches. At equal block parity the row data coincide. Matching first residues give matching inputs through the fourth row, so each secant numerator $b+\tilde b+r$ is a unit. The fourth denominator alone contributes one factor of 13. Each match therefore subtracts exactly one valuation digit; at the first mismatch order is zero. Agreement forever would make a strictly positive integer difference divisible by arbitrarily high powers. Hence $L=v_{13}(B_j-B_i)$, not $L+1$.

**Ordinary factor and height (R181–185).** Since $b_{t+1}=b_t n_t$, $B_i$ divides every later denominator. Every head recurs and is coprime to its own denominator, hence is a unit modulo $B_i^2$. The quadratic term vanishes there. The multiplier $a_{t+1}/a_t$ is **not** generally one (the first is $11/8$); their product is $a_{4j}/a_{4i}=1$ at equal phase. Even/odd switches do not break cancellation. Also $13\nmid B_i$, so the square and match factors multiply. At each row $1<n_t<b_t/a_t+2<b_t$; consequently $B_{j+1}<B_j^{2^4}=B_j^{16}$. Iteration from block zero gives $B_j<B_0^{16^j}$ for $j\ge1$, the first possible later index. Subtracting $B_i$ preserves the strict bound. The cited R7-O:234 control $24292165005$ ends after eight rows at 7984 bits and changes residue $4\to11$; the verifier checks each multiplier and their product as well as the square.

**Markers and lifting (R187–195).** The two phase alphabets are disjoint. Decoding smaller/larger gives infinitely many markers with unbounded gaps, impossible for an eventually periodic sequence containing infinitely many markers. For $i=t_n+1$, $j=t_n+3$, no marker intervenes before $t_{n+1}$ and the later suffix encounters that marker while the earlier one is still two steps short. Thus $L=t_{n+1}-j\ge(n+1)16^j+1$. This exceeds the fixed bound $L/16^j<\log_{13}B_0$ from (4) for large $n$. The first permissible $t_1$ is 1048582.

At 13 the secant calculation makes each rescaled branch an isometry from $\mathbb Z_{13}$ into itself, hence onto by permutation on each finite quotient. Pull back any finite list and use nested compact cylinders. Independently at 11 the simple branches at phases 2 and 6 are $(4,5)$ and $(1,3,6,8)$ with the same one-digit loss. At two start at phases $1,3,5,7$: for next head $R=16,16,8,8$, solve $x(x+R)=m(R-n)\bmod2R$ with $m,n$ the adjacent odd heads. The odd classes modulo $R$ are respectively $(7,9),(7,9),(1,7),(1,7)$. Depth $v_2(R)$ gains one then loses $v_2(R)$, covering all odds. These branch checks supply the auxiliary paths used in R8-G:280–286. Rotate to phase zero, using starts at phases 6 and 7 before that cut. No other primes divide a head or gap.

Finite CRT gives arbitrarily large positive inputs. All forced gaps are strictly between zero and twice the head, labels are odd, and the local unit checks force exact fee one and reducedness. Taking $b_0>24$ guarantees freshness thereafter. The verifier constructs all 32 five-symbol starts, rechecks 20 rows locally, and evaluates the first eight by rational subtraction. For blocks 0 and 2 it finds 16, 8, 4, 4 cases of match length $0,1,2,\ge3$ respectively. The marker prefix $(4,6,11,6,4)$ has the ordinary finite lift $380205777469806216205$. This is not a uniform height bound.

### Submitted verifier audit · V1–234, R141–159, 193–203

The original command ran with assertions enabled, exit 0, final line `[EXACT COMPUTATION] PASS`. Standard library only, no inter-verifier dependency. The following are coverage limits, not additional disproofs.

| Lines | What is checked and what is not |
|---|---|
| V12–60 | Seven legal centers, orders, two varying secant digits, four coarse flags. The shift cases use local recentering, not new ordinary starts. No deletion, simultaneous CRT, dyadic descent or infinite induction. The flags alone do not separate $N<E$ and $N=E$ or certify general surjectivity. The independent sweep tests 6177 images plus root and zero deletions. |
| V63–75 | Exact root set at 29, but no simplicity test; only four sample primes and the late value supplied as a constant. The factorization and lifts above close those checks. |
| V78–94 | Small residue implication only. $e=6$ represents one 3-divisible order-one case; the skip at V91–92 is valid for fees below 8, not a general prohibition on multiples of 3. The script assumes rather than derives the fee restriction. No strict gap, density, product or overlap test. |
| V97–139 | Gap bounds, gcd filters, brute squares, neighboring restrictions and unit states agree with the mathematics. The $p\mid A$ wildcard is intentional. The assertions on $m$ and fees execute for all retained bridges. |
| V142–194 | Fixed-point pruning, statistics, 14/22 projections, 25 deletion and two unit outputs are valid. V178 checks only that some projection starts at 34, not the entire first projection list; no such list is claimed. V191–193 does not assert the ordered middle residues or forced successor directly. Persistence and singleton/mixed case coverage require proof. |
| V197–224 | Tests branch lists and slope products, then exact gaps, reductions, square and residues for one lap. The length is printed, not asserted. The example has zero matches. No positive match, auxiliary primes, marker CRT or height induction. |
| V226–234 | Optimization guard is effective. The pass line concerns finite assertions, not proof of the four theorems. |

## 3. Honest progress assessment

R8-G:228–262 separates coefficient depth from pointwise coverage. Expansion of the quadratic gives cost $v_p(ag)$ and coefficient credit $\min(h,W)$; spending digits to choose a row is not regeneration. At $d=2$ the even row has odd derivative numerator; the preceding odd row has order one for $4\mid A$ but at least two for $2\parallel A$. Merging the two odd halves at depth one can defeat a derivative-only obstruction. Conversely a gain at one prime does not pay a different prime's division. Head one cannot restart as in the modulus-seven example.

Relative to R8-O:157–205 and R8-G:266–292, (1) forces a single finite-support path and bounds each recurrent place even under irregular changes of support. This yields genuine L3 exclusions beyond a common alternating prime. The fee floor and the forced loss of a third unit for 14/22 give L4 exclusions without a period assumption. Equation (4) goes beyond eventual periodicity, but only excludes especially long repetitions. The square strengthens the arithmetic condition; the gross divergence test already follows from the 13-part and height.

No argument bounds all recurring unit hits, promotes a surviving outer core to a trap, or bounds the least ordinary lifts of arbitrary coherent prefixes. Neither general L3 nor L4 nor universal termination is settled. L2 consequences require actual open progressions.

## 4. Exact required revisions

1. R25, 33: write “a progression on which every sufficiently large admissible start survives indefinitely, subject to the stated prefix-closed restrictions.” The initial congruence is imposed at the cut only.
2. R99–103: specify $k\ge1$ and $M_k\ge3$ for the last inequality of (3), or stop at $4^kM_0/M_k$ for a general finite segment. Use $\ell\ge1$ for strict products at R107.
3. V69–75, 191–193, 222–223: assert the two simple lifts, the two middle residues and the 7984-bit length, or label these as separately derived or observed. No change to either graph or to the seven-floor proof is required.

## 5. Reproduction

From the repository root:

```sh
python3 -B theory-exploration/round9/r9-redteam/verify_r9_rt_o.py
```

Observed exit status: **0**. Final line: `R9-RT-O finite checks PASS`. No third-party packages or workspace input files are required.
