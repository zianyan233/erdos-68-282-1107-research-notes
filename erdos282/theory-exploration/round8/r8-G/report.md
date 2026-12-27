<!--
SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
-->

# R8-G · Arithmetic greedy dynamics: exact entry, backward growth, and bounded heads

[PROVED — PAPER] **A(5,7), L1–L4.** The proposed four tests are necessary and sufficient. Their least denominator is **142**. A different nine-step prefix gives **2/31**, in fact a progression of such starts. Neither claim depends on a long numerical run.

[EXACT COMPUTATION] **L4 minima, ordered by reduced denominator.** Of all 5,311 admissible fractions with denominator below 142, 5,292 terminate and the other 19 enter the particular return class. All 120 unit fractions terminate. Thus **142 for unit fractions and 31 without the unit restriction** are the respective minima both for eventual entry and for nontermination, not just record upper bounds. At 31 only 2/31 works. These are not minima of the rational value: the infinite unit progression tends to zero.

[PROVED — PAPER] **General results.** A congruence pullback formula gives exact branching. Over all heads every nonempty finite-head open trap has predecessors of arbitrarily large first-hit depth. At modulus primes without excess head valuations, one critical-to-critical block test removes the entire precision problem there. A separate expansion obstruction applies to alternating external prime divisors. Normalization transfers the classification to all common scalings of a primitive pair.

[EXACT COMPUTATION] **Arbitrary periods, even nonperiodic paths.** Section 5 gives all-period head bounds for every unit class modulo 3, 4, 5, 7 and the odd problem. For (5,7) eventual head bound 10 is equivalent, on infinite paths, to eventual entry in the specified basin. For (1,2) bound 16 forces the low eight-cycle on a tail. Section 7 separates coherent local realizations of this cycle from an ordinary integer witness.

**Scope.** Labels used here: [LEAN VERIFIED], [PROVED — PAPER], [PROOF CANDIDATE], [EXACT COMPUTATION], [CONDITIONAL], [CONJECTURE], [OPEN]. A label governs its paragraph and following proof, displays or table until changed. No new Lean claim. L1 = legal local word; L2 = polynomial certificate (integral progression charts unless specified); L3 = open congruence trap, with open survival distinguished from invariant closure; L4 = an ordinary integer orbit, possibly isolated, not an assertion of isolation; L5 = the original universal termination statement or its indicated pair restriction. Excluding an L3 trap need not exclude L4. The background is [R7-G](../../round7/r7-G/report.md) and [the audit, §3](../../round7/r7-redteam/report_GOX.md); proofs and finite tests below do not take the proposed entry list on authority.

## 1. Exact dynamics and the seven rows

[PROVED — PAPER] **L1.** First suppose $1\le a<d$, $(a,d)=1$. Take $0<m/b<1$ reduced with $(b,d)=1$ (Graham's input condition here). Write $Y=b/m$. Take the least **unused** positive $N\equiv a\bmod d$ with $N\ge Y$. Equality terminates. At a fresh row with all used labels below $Y$, a prescribed nonterminal step is exactly
$$
 0<r=mN-b<dm,\qquad b\equiv ma-r\pmod{md}.
$$
Here $(m,r)=1$, and
$$
 g=(r,bN)=(r,b^2),\quad m'=r/g,\quad b'=bN/g=f(b)=b(b+r)/(mg).
 \tag{1}
$$
Indeed multiply $bN$ by the unit $m$ modulo $r$. All labels, fees and denominators remain units modulo $d$. Conversely, $r=gm'$, integral $b'$ and $(b',m')=1$ prove the **full** cancellation, not only divisibility. With $s=r/m$ we have $Y'=NY/s=Y+Y^2/s$. If $Y>d$, then $Y'>N$, and hence $Y'>d$ and all later choices are fresh. Labels strictly increase even before freshness: previously unused smaller labels were ineligible. In an infinite run $Y$ grows unboundedly (infinitely many skipped progression terms are necessary by divergence of the harmonic progression; at a skip the preceding unused term is below $Y$). Thus some skip with $Y>d$ starts the fresh regime. This does not authorize using fresh cells throughout an initial blocked run.

[PROVED — PAPER] **Exact cylinder theorem, L1, L2, L3, L4; L5 false for (5,7).** Let $Q=23310$, $Z=9620$, $C=Z+Q\mathbb Z_{\ge0}$ at fresh head 1. The list $W$ is
$$
 (m,r,g)=(1,3,1),(3,5,5),(1,2,2),(1,1,1),(1,6,2),(3,7,1),(7,37,37).
$$
For a full-set unit start $1/b$, $b>1$, the list occurs **iff**
$$
 E:\quad b=2\bmod7,\quad b=7,8\bmod9,\quad
 b=0,2\bmod5,\quad b=0,3,8,12,22,26,31,34\bmod37.
 \tag{2}
$$
It always returns into $C$ after seven steps. Specifying the seven heads and fees instead gives the same test: adjacent heads determine the first six gaps; the last fee 37 forces raw gap 37 in the fresh cell $0<r<49$. For this formulation the first choice already forces $b=2\bmod7$; the only small exception to inspect is $b=2$. It uses 5, leaving $3/10$ with 5 blocked, then 12 with raw gap 26 and fee 2, not the prescribed second row.

**Necessity.** Write $B_0=b$, $B_{i+1}=f_i(B_i)$. The first label is $b+3$, so $b=2\bmod7$. The first fee excludes $3\mid b$. Then $B_1=b(b+3)$, and fee 5 means exactly $5\mid B_1$, giving the two classes at 5. Necessarily $B_1=1,4,7\bmod9$ and
$$
 B_2=B_1(B_1+5)/15\equiv 1,0,2\pmod3
$$
respectively. $B_3=B_2(B_2+2)/2$ and $B_4=B_3(B_3+1)$ give $3\nmid B_4$ only in the third case; otherwise fee 2 at row 4 is impossible. Solving $b(b+3)=7\bmod9$ gives $7,8$. At 37 the first six divisors $m_i g_i$ are invertible. By (1) the last fee is equivalent to $B_6=0\bmod37$. To invert, start from $\{0\}$ and at $i=5,\ldots,0$ take all $x$ with $x(x+r_i)$ in $m_i g_i$ times the current set, in the field of 37 elements. The successive sets before the final inversion are $\{0,30\},\{0,31\},\{0,36\},\{0,5,30,35\},\{0,1,14,18,31,32\}$; the last inversion gives exactly the eight roots in (2). This tiny finite test is reproduced in the verifier.

**Sufficiency and return.** In the following table a pair is (residue, depth) in the indicated prime. For a row with divisor $D=mg$, pass from $(z,h)$ to the center $z(z+r)/D$ reduced at depth
$$
 h'=h+\min(h,v_p(2z+r))-v_p(D).
 \tag{3}
$$
This follows by expanding at $z+p^h T$, including coefficientwise. The two initial residues at 3 give the same next pair.

| $i$ | $D$ | at 3 | at 7 |
|---:|---:|---:|---:|
|0|1|$(7\text{ or }8,2)$|$(2,1)$|
|1|15|$(7,2)$|$(10,2)$|
|2|2|$(2,1)$|$(10,2)$|
|3|1|$(4,2)$|$(11,2)$|
|4|2|$(20,4)$|$(34,2)$|
|5|3|$(17,4)$|$(43,2)$|
|6|259|$(1,3)$|$(47,2)$|
|7|–|$(53,4)$|$(2,1)$|

Thus the two head-3 divisions have unit inputs with $3\mid B_i+r_i$. At head 7, $47+37=84=7\cdot12\bmod49$ fixes even the divided label modulo 7. Throughout, $B_i+r_i=5m_i\bmod7$ and $7\nmid B_i$. At 2, $B_1$ is always even, so $B_2$ is even. At 5, $5\mid B_1$ and $5\mid N_1$, leaving $5\mid B_2$. Each introduced factor 2 or 5 persists: at its own fee both factors in the numerator are multiples of that prime; no head uses it. Likewise (2) gives $37\mid B_6,N_6$, hence $37\mid B_7$. The raw gaps 3 and 7 cannot cancel at rows 0 and 5, and $3\nmid B_4$ excludes the extra factor in 6. This proves exact fees and every head coprimality, including at return. CRT gives $370\mid B_7$, $B_7=8\bmod9$, $B_7=2\bmod7$, precisely $Z\bmod Q$.

[EXACT COMPUTATION] **L1.** The 32 representatives modulo 11655 are
```
142 170 737 1150 1465 2032 2627 2690 3005 3922 3985 4300 4517 4832 5525 5812
5840 6127 6820 7135 7352 7667 7730 8647 8962 9025 9620 10187 10502 10915 11482 11510
```
Add 11655 to each for the other 32 modulo $Q$. The count is $1\cdot2\cdot2\cdot8$ before splitting. No prime factor can be dropped from 11655 (test translation by $11655/p$ for each prime divisor). At 142 the labels begin $145,6865,28270072$; $B_7$ has 761 bits. At 2 the direct unused-label check agrees with the exception above.

[PROVED — PAPER] **L2–L5.** All starts in (2) have $b\ge142>7$ and $(b,7)=1$. Since $r_i<7m_i$ strictly, $(N_i-7)m_i<B_i<N_i m_i$. Thus $b<N_0<\cdots<N_6<B_7<N_7$ by (1), including the boundary, with no reuse. The reduced $B_i$ themselves also increase since $N_i\ge145>g_i$. Positivity and the CRT return put $B_7$ in $C$, which is contained in $E$. For each representative $x$ modulo $Q$ put $B_0=x+QT$ and use (1). Equation (3), the divisibility arguments at fixed residues modulo 2, 5, 37 and the table give $N_i\in5+7\mathbb Z[T]$, $B_i\in\mathbb Z[T]$, $(B_7-Z)/Q\in\mathbb Z[T]$ of final degree 128. The split at 2 matters for this coefficient assertion; the value condition did not need parity. Induct at the chart $Z$ for all nonnegative integer parameters. These are infinite subtractions, not periodic rational remainders.

## 2. Exact minima by denominator

[PROVED — PAPER] **A different L2–L4 entry.** For $m=2$, $b=31+543632509980T$, $T\ge0$, the prefix is
$$
 (2,7,1),(7,34,1),(34,109,1),(109,261,9),(29,93,31),(3,10,10),
 (1,6,2),(3,7,1),(7,37,37).
$$
The modulus is $2^2 3^2 5\cdot7^2\cdot17\cdot29\cdot31\cdot37\cdot109$. One finite proof is the dense coefficient check in `chart`: at each step require constant $B_i(0)$ a unit modulo $7m_i$, $B_i(0)+r_i=5m_i\bmod 7m_i$, other coefficients zero modulo $7m_i$, then multiply $B_iN_i$ and divide each coefficient exactly by $g_i$. The final constant is $Z\bmod Q$ and all higher coefficients vanish modulo $Q$. The next unit test proves no extra cancellation. This yields a degree-512 chart, fresh since $31>14$. The first three labels for $2/31$ are $19,89,1545$; the ninth denominator has 1152 bits.

[PROVED — PAPER] **Exact search without constructing doubly exponential denominators.** Before freshness retain the whole rational and last label $L$, initialized to $a-d$. Take the larger of $L+d$ and the rounded-up class label. All smaller unused labels are ineligible. For $h=(b,N)$, the exact fee is $h\gcd(r/h,h)$ since $r/h$ is coprime to $(b/h)(N/h)$. Stop this part only at zero or $b>m\max(d,L)$. Then the next raw gap is $(ma-b)\bmod md$ (least nonnegative; zero means termination). Query the current denominator modulo $md$, then modulo $r$ for (1), and at head one modulo $Q$ for (2).

For a query modulo $q>1$, write each **past fresh** divisor $D_i=x_i u_i$ with $x_i$ supported on primes of $q$, $(u_i,q)=1$; extract by repeated gcd. Start at modulus $q\prod x_i$ with the first fresh denominator represented by $A/J$, $J=1$. At each row divide the working modulus by $x_i$ and reduce
$$
 (A,J)\longmapsto\big(A(A+r_iJ)/x_i,\; J^2u_i\big)
$$
at the new modulus. The old denominator of this representation is a unit at every working prime. The numerator before division is divisible by $x_i$ by integrality of the true step; changing an old representative changes it by a multiple of the old modulus. This proves the update exactly and the last inverse of $J$ yields the query. Modulus one needs no work. Thus every step is decided, not estimated from surviving residues. An exhausted guard raises an error, never a termination or entry.

[EXACT COMPUTATION] **L4 audit.** Exhaust $2\le b<142$, $7\nmid b$, $1\le m<b$, $(m,b)=1$. Listed below are **all** nonterminators. Columns are first fresh head-one hit of $E$ (number of subtractions), its residue modulo $Q$, and first hit of $C$. If already in $C$ these times agree; otherwise the next hit of $C$ is seven later, since the intermediate head-one phases have residues different from 2 modulo 7. A blocked head-one state with $b\le L$ is not an entry. No such state is needed for the witness $2/31$.

| start | $E$ | residue | $C$ |
|---|---:|---:|---:|
|2/31|9|9620|9|
|7/34|1|170|8|
|2/37|6|9620|6|
|11/37|4|22570|11|
|22/41|31|22570|38|
|9/67|7|15640|14|
|2/73|9|9620|9|
|28/73|15|9620|15|
|43/82|30|22570|37|
|29/93|14|22570|21|
|5/96|6|20680|13|
|13/96|7|20680|14|
|30/101|9|13120|16|
|35/111|8|9620|8|
|49/116|22|9620|22|
|7/118|22|9620|22|
|55/123|19|9620|19|
|25/141|14|4300|21|
|28/141|15|4300|22|

The longest terminating input took 538 choices ($106/107$); among units the maximum was 30 ($1/83$), and $1/2$ took 27. Below denominator 31 all 241 admissible inputs terminate (271 through 31 minus the 30 with denominator 31).

[PROVED — PAPER] **Three distinct comparisons.** (i) For the prescribed word at time zero, the head must already be 1, and the minimum is 142. (ii) For eventual entry in $C$, the minimum is 142 among units, 31 overall. (iii) Even allowing nontermination unrelated to $C$, the same respective minima follow **only** because the complementary finite search proved termination, not merely failure to recognize this trap. $1/9620$ minimizes the original chart itself, a different question.

## 3. Finite Preimage Basin Expansion theorem

[PROVED — PAPER] **L1 pullback of an L3 trap.** Work in fresh charts $b>dm$. At each of finitely many target heads $n$, take a finite union of classes $y\bmod M$; refine so $\operatorname{rad}(nd)\mid M$ and $(y,nd)=1$. A return trap need not be invariant at every individual step. First hits below refer to the indicated section, not all intermediate phases.

Fix a predecessor head $m$. For each $g$ with
$$
 r=gn<dm,\quad (r,m)=1,\quad (g,d)=1,\quad (ma-r,d)=1,
$$
put $L=\operatorname{lcm}(d,gM)$. The complete one-step pullback consists of
$$
 N\equiv a\bmod d,\qquad F(N)=mN^2-rN-gy\equiv0\bmod gM,\qquad
 b=mN-r>dm. \tag{4}
$$
Each solution modulo $L$ gives one distinct class modulo $mL$ before merging. Indeed $(m,b)=1$, $b'=bN/g=y\bmod M$ is integral and reduced at $n$, and (1) proves exactness. Conversely every entry satisfies (4). For any additional lower bound at the target trim finitely many initial elements, since $b'$ grows strictly with $b$. Iteration, splitting overlapping classes at common moduli and subtracting earlier hits give all first-hit layers. A fixed initial head has finitely many forward row choices at each finite horizon since $r<dm$. Thus the unrestricted finite-entry set there is an effectively enumerable union of progressions, not necessarily one finite list. For full-set starts with $m<b\le dm$ there are finitely many exceptions per head: run the exact initial rule to termination or freshness, retaining any earlier actual section hit. For $C$ a fresh hit already has $b>7$. This describes the full basin, not just the preimages following rotations of $W$.

**L2 inheritance.** If the destination has integral progression charts, a fixed finite pullback to one such chart inherits a polynomial prefix after finite refinement. On the source progression write the labels, class indices, denominators and final chart index as rational polynomials using (1). They take integer values there. Split the progression parameter into classes modulo a common coefficient denominator. Taylor expansion at each nonnegative representative now has integral nonconstant coefficients after this dilation, and the constants were integral already. Attach the destination certificate. No L2 assertion about an arbitrary pointwise L3 system is needed.

**Exact local multiplicities.** Multiply the local counts by CRT. At $p$ use precision $s=v_p(gM)$ and intersect with $N=a\bmod p^{v_p(d)}$ at the larger precision. In lifting a root $z$ from $p^i$ to $p^{i+1}$, $i\ge1$, the allowed next digits satisfy
$$
 F(z)/p^i+(2mz-r)t=0\bmod p.
$$
Hence there is one, zero or $p$ children before intersection; the first level is the actual quadratic modulo $p$. At $p\mid m$ the derivative is $-r$ modulo $p$, a unit: exactly one polynomial root at every positive precision. For odd $p\nmid m$ use the bijection $X=2mN-r$, $X^2=\Delta=r^2+4mgy\bmod p^s$. If $p^s\mid\Delta$ the count is $p^{\lfloor s/2\rfloor}$; otherwise odd valuation gives none and valuation $2t<s$ gives $2p^t$ for a square unit part, zero otherwise. Divide out $p^{2t}$ and lift the two simple unit roots, leaving $t$ free digits. At 2 the digit rule works without an invertible 2. In particular if $p\mid n$ then $v_p(g)=2v_p(b)$ by (1), including zero; an odd positive fee valuation cannot accompany the same next-head prime. With $p\mid g$, $p\nmid n$ only $2v_p(b)\ge v_p(g)$ is required by the fee. This explains both singular branching and disappearing branches.

[EXACT COMPUTATION] **L1 example.** At heads $1,\ldots,10$ only 7 can precede $C$ directly: the residue clock of §4 forces $7\mid m$. For $m=7$ the nonempty $(g,\# N\bmod gQ)$ in (4) are
$$
 (1,24),(10,60),(18,48),(19,24),(37,444),(45,120),(46,24).
$$
Counting just the last-row fee 37 of $W$ misses six types already here.

[PROVED — PAPER] **When expansion stops.** In the congruence space take one copy of the profinite integers $\widehat{\mathbb Z}=\prod_p\mathbb Z_p$ per head, restricted to the required units, with equality/termination sent to a cemetery state. For each fixed finite set of allowed heads kill jumps outside it. Finite first-hit tests are clopen by (4), or by (1) forward. The union $B$ of finite hits is open. On a fixed starting head, a uniform finite bound on first-hit times is equivalent to **closedness there** of $B$: a closed subset of the compact chart is compact, and the increasing open cover by bounded horizons then has a finite subcover. The converse is immediate. This equivalence also holds with unrestricted intermediate heads by finite branching. Empty interiors of the boundary are not a stopping criterion. Unbounded delay is equivalent to a nonhitting profinite start each of whose neighborhoods contains finite hits: take a limit of starts with first-hit times tending to infinity, or use clopenness at every finite horizon. Every nonempty finite cylinder contains arbitrarily large ordinary starts. This is a topological criterion, not a general halting algorithm. On a finite-head domain, equality of two consecutive **whole-domain** cumulative pullbacks is a decidable fixed-point test and forces permanent stability by the predecessor recursion. A gap at just one starting head does not.

**No global stopping over all heads.** For any target class above, choose a unit $N_0\bmod M$ compatible with $N_0=a\bmod d$ (e.g. enlarge $M$ to include $d$ and use CRT). Set $g=1$, $r=n$, and choose arbitrarily large
$$
 m=(y+nN_0)N_0^{-2}\pmod M.
$$
Then $(m,n)=1$, $mN_0-n$ is a unit modulo $d$, and (4) works for all large lifts of $N_0$. The new head can exceed every trap head and every head used so far. Repeat on the resulting class, refining moduli as needed. This builds first-hit layers of every depth for any nonempty finite-head section, in particular $C$. The heads vary; this does not prove unbounded delay at a **fixed** initial head. In the head-$\le10$ restricted (5,7) system §5 will instead give finite saturation.

## 4. Structural results for arbitrary moduli

[PROVED — PAPER] **Clock and a forced outside prime (L1, L4).** In the unit case put $j=-am/b\bmod d$. Since every subtraction is $a^{-1}\bmod d$, $j'=j+1$, $(m,d)=(j,d)$ and $b'=ba/g\bmod d$. A repeating gap list recovers $m,r$ from each reduced gap $r/m$, and $g$ from the next head; $b=ma-r\bmod d$. Thus its period $\ell$ is a multiple of $d$ and $\prod g_i=a^\ell\bmod d$. At $j=-1$ the head is coprime to $d$ but **cannot equal 1**: that would be the fresh equality choice. At $j=0$ it is a multiple of $d$. So every $d$ fresh infinite rows use at least one head with a prime outside $d$, at least $d-\varphi(d)+1$ heads greater than one, and a head at least $d$. This blocks any all-modulus-prime head construction, even with switching. For prime $d$ there is only one nonunit position per lap; for composite $d$ the complete gcd profile, not just that position, is forced. Consecutive heads are coprime by (1).

**Head one.** For $d=2$ the sole unit label class always terminates there when fresh. For $d\ge3$ the distinct units $1,-1$ allow a mismatch. For every odd $d\ge3$, $(a,b)=(2,1\bmod d)$ at head one gives $r=1$ then $b'=b(b+1)=2\bmod d$ and equality, provided fresh with $b>d$ or at the initial full set with $b>1$. For $(2,3)$ this covers the only mismatch, so all infinite tails avoid head one. In fact their heads at the two unit positions are both at least 2, and at the remaining position at least 3. No such assertion applies to every transient: $19/20$ selects $2,5,8,11,32,353,124256$ and passes through $1/4,1/8$ with the ordinary next choices 5 and 8 respectively blocked.

[PROVED — PAPER] **Conjugacy, restriction and projection (L1–L5 with the stated hypotheses).**

* Common factor. Let $h=(a,d)$, $A=a/h$, $D=d/h$, allowing the zero class with its positive labels. Multiplying the remainder by $h$ and dividing every label by $h$ conjugates the entire unused-label process to $(A,D)$, including equality and blocked steps. The reduced denominator of $hx$ is $b/(b,h)$, precisely the one in Graham's gcd test with $D$. In the other direction $x\mapsto x/h$ always gives an admissible scaled witness. If $hx\ge1$ in the first direction, an infinite path eventually has a fresh remainder in $(0,1)$ and can restart there with the full set. Its denominator stays a unit modulo $D$. Thus the pairwise **L5 assertions are equivalent**, not only one-way implications. For $D=1$ the fresh ordinary gap is strictly below $m$ and the head decreases to termination. Reduction of the scaled states uses $\gcd(m,h)$ when scaling down the value $m/b$ by $h$; fixed-head phase charts therefore rescale by rational constants with only finite congruence refinements. This supplies infinite composite families, not infinitely many new primitive primes.
* Change of spacing. For $a'\equiv a\pmod d$, an infinite path for $(a,d)$ replays unchanged in $(a',kd)$ **iff every chosen label belongs to that subclass**, with the new initial gcd test required separately for an L5 witness. A smaller eligible unused subclass label would already have won in the larger set. In reverse the exact extra condition is that no intervening eligible unused coarse label exists. On an entirely fresh replay it is precisely $s_i<d$ at each nonterminal row; equality would terminate earlier. More generally a positive rational label dilation $c$ with remainder divided by $c$ replays a fresh path for a new spacing $D'$ exactly when all $cN_i$ are integral in its class and $0<cs_i<D'$ throughout, with admissible input checked separately. These tests follow by scaling the cells; no automatic transfer by congruence of $a'$ alone.
* For unchanged labels the possible spacings divide $\gcd_{i>0}(N_i-N_0)$. For a periodic word with unit target class and admissible denominator they must also divide its period. For a whole polynomial chart, testing a label congruence for all integer inputs is a finite forward-difference test (§6); the coefficientwise version tests all coefficients. In particular $W$ admits no strict unit-spacing lift from 7. A spacing-3 period-six word can have only 6 as a strict unit multiple. The following proof realizes that possibility.

[PROVED — PAPER] **Positive base and switches.** Use Pauzner's six rows $(m,r)=(i,i+1)$ for $i=1,\ldots,6$ with fees $1,1,1,1,1,7$. In denominator coordinates the following arrows at spacing 6 suffice. Each row of the table is one lap, and entries before the last are centers at the respective depths. Formula (3) checks every arrow; require $z+r=m\bmod p^{v_p(6m)}$ and unit $z$ whenever that exponent is positive.

|$p$|centers including end|depths including end|
|---|---|---|
|2|3,15,7,15,3,15,1|2,4,3,4,2,4,3|
|2|1,3,1,7,1,11,7|2,4,3,4,2,4,3|
|3|2,8,8,2,8,8,2|1,2,2,1,2,2,1|
|5|4,24,24,24,24,4,7|1,2,2,2,2,1,2|
|5|7,13,4,19,14,1,4|2,2,2,2,2,1,1|
|7|0,0,0,0,0,0,0|1,1,1,1,1,1,1|

Both dyadic arrows switch after reducing the output modulo 4. At 5 the arrows interchange $4\bmod5$ and $7\bmod25$. The latter loses a digit: on it all derivative numerators are units and the only cost is one. Its normalized map is onto by the unit secant argument of §6. Requiring every lap to gain or preserve precision is wrong. These product charts contain 119 and have two-lap integral returns. The gaps are at most 2, hence project to spacing 3, not to 2 (at 119 even the first choice changes). Consequently for **every** $h\ge1$ there are L4 witnesses $1/(119h)$ for $(h,3h),(h,6h)$ and $2/(31h)$ for $(5h,7h)$, with reduction understood. This refutes L5 for these pairs. No general claim of transfer to $(a,kd)$ with unchanged numerator follows.

## 5. All-period classification under a head bound

[PROVED — PAPER] **Outer graph theorem (L1 necessary even at L4).** Fix a cap $H$ and positive finite prime precisions $k_p\ge\max(1,v_p(d))$ at the primes used. Start at clock $j=1$, which every infinite tail reaches within $d$ rows. A vertex stores $(j,m,(S_p))$ with $S_p$ a set of residues of $b\bmod p^{k_p}$. Start with all masks full at every unit-modulo-$d$ head up to the cap; omit head one throughout for (2,3) by §4. Enumerate $n\le H$ and $g\ge1$, $r=gn<dm$, with
$$
 (n,d)=(j+1,d),\quad (m,r)=(g,d)=(ma-r,d)=1,\quad
 j(ma-r)+am=0\bmod d.
$$
At each $p$, put $e=v_p(mg)$, $k=k_p$. Lift the mask to all residues $b\bmod p^{k+e}$, require
$$
 b=ma-r\bmod p^{v_p(md)},\quad
 p\mid md\Rightarrow p\nmid b,\qquad
 p^e\mid b(b+r),\quad p\mid nd\Rightarrow p\nmid f(b).
$$
Use the reduced values $f(b)\bmod p^k$ as the next mask; reject the edge if any is empty. These lifts cover the input tests since $k+e\ge v_p(md)$. Even at an external used prime $p\nmid d$, $k=k_p\ge1$ ensures that $f(b)\bmod p^k$ decides the output unit test $p\mid nd\Rightarrow p\nmid f(b)$. The successor clock is $j+1$. Keep every reachable vertex, then delete sinks recursively, then sources recursively. An actual infinite path remains after the sink pass, and a suffix remains after the source pass: deleting a source can remove only an initial position of any still-present path. The number removed bounds the delay. The final graph need not consist solely of disjoint cycles. Replacing a set of exact images by its mask can add paths, never remove a genuine one.

**Limit of this test.** At fixed $H$, use all primes dividing $d$ or some possible $mg$ and take unbounded common precision. A nonempty live graph at every such precision is equivalent to some infinite **profinite** legal path. For any fixed horizon take a sufficiently high-precision path. Trace witnesses in the masks backwards from a final residue; consecutive representatives agree modulo $p^k$ at each joint. Starting with the first representative, honest forward evaluation loses at most $\sum e_i$ digits, so large $k$ guarantees all finitely many tests. The word is shared across places. Finite branching and compactness now give an infinite path (take nested finite-horizon conditions in the product of word space and local charts). The reverse follows by projection. This is not a positive finite test for an integer.

[EXACT COMPUTATION] **Graph audit.** Use depths $(6,4,2,2,1,1,1)$ at $(2,3,5,7,11,13,17)$, retaining primes at most $H$ or dividing $d$. Counts are vertices, directed labeled edges, vertices after deleting sinks, vertices after also deleting sources. In each nonempty case the set of all length $\ell+1$ blocks of triples in the final graph is **exactly** the rotations of the indicated length $\ell$ word with first triple repeated. This checks overlap, not just a list of allowed individual edges.

|$(a,d)$|$H$|vertices|edges|live|final|forced tail|
|---|---:|---:|---:|---:|---:|---|
|(1,2)|16|2378|2635|299|112|$O$|
|(1,3)|9|261|263|74|18|Pauzner|
|(2,3)|18|1894|1949|0|0|none|
|(1,4)|17|5012|5173|0|0|none|
|(3,4)|17|5499|5743|0|0|none|
|(1,5)|10|661|696|0|0|none|
|(2,5)|10|666|680|0|0|none|
|(3,5)|10|412|415|0|0|none|
|(4,5)|10|421|417|0|0|none|
|(1,7)|10|1651|1773|0|0|none|
|(2,7)|10|820|853|0|0|none|
|(3,7)|10|1017|1066|0|0|none|
|(4,7)|10|1058|1093|0|0|none|
|(5,7)|10|1152|1209|270|133|$W$|
|(6,7)|10|779|806|0|0|none|

[PROVED — PAPER] **Consequences of the finite audit.** Every block in a surviving tail satisfies $\text{row}_{i+\ell}=\text{row}_i$, hence the tail is a rotation as claimed. A zero row in the final-count column implies **every** infinite integer orbit must exceed $H$ infinitely often, even if it never repeats. In particular an infinite (2,3) fresh path needs heads at least 19 infinitely often without using head one. For (1,3) the least possible eventual head cap is 6 by the positive chart and forced word. For (5,7) it is 7. Specifically, eventual entry into $C$ is equivalent to infinite continuation with eventual cap 10: one direction follows from $W$, the other by taking a phase-zero $W$ in the forced tail and applying §1. If the cap holds from a fresh start, allow at most 6 rows to clock 1, $270-133$ source deletions, at most 6 to phase zero and 7 to return: **156 rows suffice** to hit $C$. Thus the restricted pullback stabilizes. For odd greedy the only candidate under cap 16 has unit fees and heads
$$
 O=(8,11,16,13,16,11,8,13),\qquad r_i=m_{i+1}
$$
cyclically. The graph is an outer bound; this last line is not an existence assertion at L4.

## 6. Precision across phases and primes

[PROVED — PAPER] **Exact multi-stage calculus (L2 versus L3).** For a fixed legal alphabet of triples with $D_i=m_i g_i$, test primes dividing any $dD_i$ and include terminal-head primes and chart moduli. At a single prime write $v=v_p$, $v(0)=+\infty$. For a source ball $z+p^h\mathbb Z_p$, form $P_0=z+p^hT$, $P_{i+1}=f_i(P_i)$, $z_i=P_i(0)$, $e_i=v(D_i)$, $w_i=v(2z_i+r_i)$. Let $h_i$ be the minimum nonconstant coefficient valuation, and $H_i$ the minimum valuation of $P_i(t)-z_i$ on $\mathbb Z_p$. Then
$$
 h_i=h+\sum_{j<i}\big(\min(h_j,w_j)-e_j\big),\qquad
 H_i=\min_{1\le j\le 2^i}v(\Delta^j P_i(0)),\quad
 \Delta P(T)=P(T+1)-P(T).
 \tag{5}
$$
Indeed the new variation is $(P_i-z_i)(2z_i+r_i+P_i-z_i)/D_i$. The minimum coefficient valuation is additive on products by reduction after removing the minima. The two terms in the second factor occupy disjoint degrees. For values use the Newton basis $\binom Tj$, integral on nonnegative integers and hence on $\mathbb Z_p$; differences in turn are integral combinations of values. This proves both equalities, even at a tie. Never add independent pointwise bonuses after rounding an intermediate image to a ball.

For every row set $\lambda_i=v(m_i d)$. Test the center integral, congruent to $m_i a-r_i$ at depth $\lambda_i$, a unit if $\lambda_i>0$, and $H_i\ge\lambda_i$. Also test the terminal integral and reduction requirements, or land in an already tested target chart $y+p^k\mathbb Z_p$ by $v(z_n-y)\ge k$, $H_n\ge k$. These tests are necessary and sufficient for the pointwise arrow. Replace $H$ by $h$ for the corresponding **coefficientwise** conditions. For a cycle of unrefined arrows the sums of guaranteed depth changes must be nonnegative at **each** prime: the required depth changes telescope. For pointwise arrows add $H_n-h_n$ once per whole arrow. This balance alone is not sufficient; center alignment and intermediate tests are essential. For a ball with $h>w$ the normalized map to depth $h+w-e$ is affine of unit slope modulo $p$ with all higher coefficients divisible by $p$. Its secant is a unit, hence it permutes every finite residue ring and is onto the indicated ball. This proves the expanding-branch assertion in §4.

**Critical block theorem at modulus primes.** Suppose $p^q\parallel d$ and there are no excess costs, i.e. $v_p(m_i)\le q$ in the block under study. Use consecutive clock phases $j=1,2,\ldots,p^q$ modulo $p^q$, and put $t(j)=\min(q,v_p(j))$. On local legal rows
$$
 e_i=t(j),\qquad \min(w_i,q)=t(j-1),
$$
since $g_i$ is a unit and $(2b+r)/b=1+mN/b=1-j\bmod p^q$. Start the block at depth $q$ and the forced residue $ma-r$. The following lower depths can be used **before** each row:
$$
 h(j)=2q-t(j-1),\qquad h(p^q+1)=q.
$$
Indeed $h(j)\ge q+t(j)=\lambda_i$ since consecutive integers cannot both be divisible by $p$, and (3) propagates at least $h(j+1)$. So for a word consistent with the clock, checking one center through the block, including its end residue for the next block, is necessary and sufficient at this prime. Any center failure applies to all lifts, by induction to the first failure. A pass sends the entire starting ball into the prescribed next ball coefficientwise. For a cyclic list apply this at every such block, rotating at each prime independently. At an intermediate phase use the propagated center and depth there; the next block resets the depth. This gives simultaneous local cyclic charts by CRT even when the critical phases differ. Here a practical test is to run each block on the canonical least nonnegative lift of its forced first residue and use the displayed depths at each step. The assertion costs no search through unbounded powers of $p$ and holds for arbitrarily many laps.

With excess costs the exact truncated conservation still holds over a complete period:
$$
 \sum_i\min(q,w_i)=\sum_i\min(q,e_i)=\sum_{s=1}^q\ell/p^s,\qquad
 \sum_i(w_i-e_i)=\sum_i((w_i-q)_+-(e_i-q)_+).
$$
The second expression is derivative balance, not guaranteed finite-depth closure. At a prime dividing fees but neither $d$ nor any cyclic head, the zero ball of depth $\max_i v_p(g_i)$ is always enough: $b$ and $b+r$ both supply the fee digits where needed. Thus for any cyclic word passing the no-excess block tests everywhere on $d$, only **external head primes** still require a nontrivial local trapping analysis.

[PROVED — PAPER] **Synchronized switching criterion (L3).** For a fixed periodic schedule, a single progression returning after a power exists iff each relevant prime has a self-arrow after some positive whole number of periods, with the tested initial phase. Take an lcm of lengths, iterate, then use CRT. Conversely project and use density of the large integer lifts and continuity. The coefficient statement concerns progression charts: affine rescaling by a local unit and integral translation preserve integral coefficients. For a clopen trapping union on a fixed schedule replace the self-arrow by finitely many balls per place whose finite subdivisions map to the union. Necessity follows from compactness and continuity, sufficiency by taking products, since the schedule is common. A mere open ball of forever-valid starts need not have a specified return; the corresponding exact test requires the **same** source at each prime to pass all prefix tests.

For adaptive changes of word, take finitely many states recording heads and controller modes, finitely many legal row blocks per state, congruence guards and finite prime support. A proposed action must give the actual greedy rows. At depths $\mathbf k=(k_p)$ use **product cells** with state. Refine each source sufficiently to decide every guard, intermediate test and target cell for each action: depth $K_p+\max_{\rm blocks}\sum e_i$ suffices with $K_p$ dominating all cell, guard and intermediate test depths at that prime (include any guards at intermediate stages). This follows by the secant identity while the two inputs stay integral. Start with all admissible cells (split unit tests first). Delete a cell if some refined piece has no legal action into the current union, repeating to stability. For a prescribed deterministic controller allow only its chosen action. For a synthesizable finite congruence controller, choose an action separately on each surviving refined piece.

A nonempty kernel for **some** $\mathbf k$ is necessary and sufficient for a nonempty clopen trap of this kind. Sufficiency uses the finite lookup just constructed. Conversely express any such compact open trap and initial state tests at common finite depths; its cells cannot be deleted by this procedure. The iteration at fixed depths is finite, not a uniform depth bound. If occupation of a specified state is required, test that state in the kernel. Reading digits to choose a piece is not precision regenerated by the map. The existential choice must be the **same action at all places**: allowed actions $\{A\}$ and $\{B\}$ at two places have empty intersection even though each projection is nonempty. The outer graph of §5 instead follows possible images; its surviving vertices are not this universal-coverage kernel.

## 7. External expansion, Odd Greedy and integer realization

[PROVED — PAPER] **Alternating-prime obstruction (arbitrary lengths, L1 to L3).** Let odd $p\nmid d$ divide exactly every other head on a tail. Group an incoming and outgoing row around each such head. On the incoming row let $v_p(g)=2u$; by (1) $v_p(b)=u$, and $v_p(2b+r)=u$ because $p$ is odd and $v_p(r)>2u$. The cost is $2u$. At the outgoing head write $v_p(m)=s\ge1$; $p\nmid r g$, $b=-r\bmod p^s$ and $w=0$, costing $s$. On a shell component modulo $p^{u+1}$ the incoming map is onto a depth-one ball and loses $u$ digits. For a prescribed output residue at most two such components are possible: substituting $b=p^u t$ reduces the map to a unit times $t^2$ modulo $p$. The outgoing row on its forced disk loses $s$ digits and is onto depth zero. Hence the fraction of $\mathbb Z_p$ admitted by $k$ specified pairs is at most
$$
 \prod_{j=1}^k 2p^{-u_j-s_j}\le (2/p)^k.
$$
This follows by pulling any target residue balls back under the unit-normalized bijections, starting at the end. Therefore no fixed such infinite schedule supports an open disk. Even a switching language with $o((p/2)^k)$ distinct length-$k$ pair lists has no open disk from that phase, by the union bound. In particular a periodic odd word with a common odd prime on all its odd heads cannot have an open certificate, regardless of fee sizes. A finite prefix cannot turn this fixed-schedule obstruction into a ball: a nonconstant polynomial maps some smaller subball onto a ball by taking a noncritical center and a sufficiently small radius.

**What is special at 2.** Odd labels, denominators and fees force opposite successive head parities. The head-one restart is unavailable, and every odd head on the fresh infinite tail has an external prime. The fee product on an $\ell$-cycle is $\prod s_i<2^\ell$, by telescoping the heads. For even heads divisible by 4 the preceding raw gap is divisible by 4, hence $w=1$ on the preceding odd-head row, and $w=0$ at the even head. If all even heads on a tail have order at least two, every such pair loses at least one derivative digit. In fact, on each odd-input residue modulo 4 the first row increases depth from 2 to 3, isometrically after normalization. The second needs depth $1+v_2(m_{\rm even})$ for its exact label, then loses $v_2(m_{\rm even})$. Consequently, if such higher orders ($\ge3$) occur infinitely often, **no fixed-schedule open ball survives at 2**. Indeed a full ball at depth at least 2, if entirely legal, has a full-ball image losing at least one depth per pair until depth 1. At depth 1 both mod-4 halves must pass; their first full depth-3 images cannot fit a depth-4 or finer label test. At order 2 each legal half maps onto all odds, so one stays at depth 1 until the next higher order causes failure.

There is a genuine boundary case. If every even head has order exactly 2, the local pointwise test from an odd-head phase is just
$$
             5(mg)^{-1}=4-r_{\rm next}\pmod8
$$
at each pair: for odd $b$, $b(b+r)=5\bmod8$ and $mg$ is odd. Whenever the test passes, each mod-4 half maps onto all odds. For example the abstract unit-fee cyclic heads $(7,12,17,12)$ satisfy both tests ($3,5\bmod8$), so are clopen locally at 2 despite negative derivative balance. They fail the open test at 3 by the alternating-prime obstruction. Thus pointwise local closure does not imply a coefficientwise single-disk return or simultaneous closure. In the all-orders-at-least-two case no unrefined coefficientwise cyclic depth budget works. An even head of order one instead allows $w\ge2$ on the preceding row, including genuine near-critical recovery. These facts do not justify a general odd termination inference.

[EXACT COMPUTATION] **The forced odd word $O$: local branches.** Number phases $0,\ldots,7$. At prime 13 cut into four-row blocks starting at 0 and 4. The admissible first residues are respectively $\{4,11\}$ and $\{6,9\}$. At prime 11 use starts 2 and 6; the **simple** allowed first residues are $\{4,5\}$ and $\{1,3,6,8\}$ respectively (no need to use a critical branch). To check, for the first three rows evaluate $b\gets b(b+r)/m\bmod p$, then require $b=-r\bmod p$ on the last row. On the listed branches all four $2b+r$ are units; at 13 all allowed residues are listed. At 2 start at odd-head phases $1,3,5,7$ and write the adjacent heads as $m,R,n$ with $R=16,16,8,8$ respectively. The initial odd residues $u\bmod R$ solving
$$
 u(u+R)=m(R-n)\bmod 2R
$$
are $\{7,9\}$ for $R=16$ and $\{1,7\}$ for $R=8$. These are finite residue checks in `odd_filter`.

[PROVED — PAPER] **L1 compact paths, no L3 for $O$.** Each listed odd-prime branch maps a depth-one disk onto $\mathbb Z_p$ losing one digit after four rows, with exact labels and head units at that place. At 2 a listed disk of depth $v_2(R)$ maps first onto the forced label disk of depth $v_2(R)+1$ and then onto all odds. This uses (5) with $w=1,0$ in the two rows and accounts for the odd-label digit. At each place choose periodically one listed branch per block. The inverse composition for a whole period on the block's ambient space is a strict contraction (each inverse restores at least one digit), hence has a unique fixed point by successive iteration. Rotate these local periodic paths to the same phase. Other primes have no tests or denominators to clear. This supplies coherent product paths, and by CRT arbitrarily long ordinary fresh prefixes. It does not supply a single ordinary start on all those cylinders.

At 13 the surviving fraction for $k$ blocks from phase 0 is exactly $(2/13)^k$ by the two disjoint bijective branches. Hence no open disk survives this word, independently of how the signs are read. For the odd cap 16 even an adaptive clopen trap staying under the cap is impossible: §5 forces $O$ after a uniformly bounded transient. On a nonempty subcell one can fix that finite prefix and rotation, whose nonconstant 13-adic polynomial image contains a subball, a contradiction. This excludes integral progression return certificates in that scope, not isolated integer starts. Here the even heads have orders 3 and 4, so the dyadic obstruction applies independently as well.

**L4 obstruction on the same integer.** Even an eventually periodic 13-branch itinerary is impossible for a genuine infinite $O$ start: align the period with the block phase. Two starts reading the same infinite itinerary coincide by inverse contraction. Thus two later ordinary denominators at the same phase would be equal in $\mathbb Z_{13}$, hence equal as integers, contradicting strict growth at a repeated head. Periodically chosen local branches therefore give an explicit coherent nonliftable itinerary, not an exclusion of all irregular itineraries.

[PROVED — PAPER] **Exact diagonal criterion.** For a prescribed infinite word with initial head $m$, or a finitely branching controller with clopen finite tests, let $A_n$ be the least ordinary $b>dm$ in the first-$n$ survivor classes with all input conditions, $+\infty$ if empty. Compute these classes by the finite congruence tests with all relevant primes. Then an L4 fresh start exists iff $\sup_n A_n<\infty$: the sets are nested, so their bounded integer minima stabilize and the stabilized integer survives every horizon. Equivalently there must be lifts of uniformly bounded ordinary height, not just compatible local residues. An L3 trap in admissible charts supplies this immediately by CRT and freshness, as does a nonempty integral L2 progression return with exact cells and reductions. A rational polynomial identity, unrelated local schedules or merely nonempty survivor sets at every horizon do not give that bound. A small full-set transient is checked separately by (1) with the unused rule.

## 8. Verification and scope

[EXACT COMPUTATION] From the lab root, assertions enabled, standard library and integer arithmetic only:

    python3 -B theory-exploration/round8/r8-G/verify_r8_g.py

Exit **0**, last line `[EXACT COMPUTATION] PASS`. The checks reconstruct both entry certificates, the one-step residue counts in (4), the six-row switching arrows, every finite outer graph and the odd local branch lists. The exhaustive denominator audit uses exact modular transport, not a bit-length cutoff. No Lean build is claimed.

[PROVED — PAPER] **What changes relative to R7-G.** The open seven-row return now has an exact input test and a complete small-denominator classification. The backward theorem covers unrestricted head changes; the bounded graph proves forced tails without guessing periods. The modulus-prime block reset and external-prime bounds separate two sources of precision. Common-factor normalization propagates both positive and negative pairwise results without confusing them with primitive lifts.

[OPEN] No unrestricted termination decision here for (2,3), either unit class mod 4, any unit class mod 5, the five other unit classes mod 7, or Odd Greedy. Nor is there a proof here of new primitive counterexamples for infinitely many primes, a decision of fixed-unit-head saturation for $C$ without a head cap, or an ordinary infinite realization of $O$ with aperiodic signs. The finite audits give no deadline for escape from all larger head ranges.

## Post-Audit Revision Log (R8-RT-G)

- **G1.** Required $k_p\ge\max(1,v_p(d))$ so the output unit test is visible modulo $p$ even at used primes outside $d$.
