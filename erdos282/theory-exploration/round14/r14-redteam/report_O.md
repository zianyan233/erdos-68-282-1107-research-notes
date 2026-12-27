SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Task 088 · R14-RT-O · Independent hostile audit

## 1. Decision

**Overall: FIXABLE.** All three main mathematical results **STAND**. One unqualified restatement of the first prefix model is literally false at 2. The corrected statement is already in the detailed theorem. No weakening of the separator, carry law or radical bound is needed.

| Section | Verdict | What survives |
|---|---|---|
| O1, R20–108, 479–481 | **STAND** | Exact locations, transition carries and a barrier to a counting argument. No infinite hit or miss. |
| O2, R110–223, 468–477 | **STAND** | On the stipulated reconstructed integer tail, P iff the phase-four period-one exterior product stabilizes modulo 2197. This recognizes U versus P; it does **not** exclude ordinary O. |
| O3, R225–464, 483–498 | **FIXABLE** | Ordinary-tail results, the two existence constructions with their stated overlap bound, and the 197 switch stand. Restore “outside 2” in the no-reuse shorthand. |

R denotes physical lines in the audited report; V denotes the original verifier; T denotes the new independent verifier. Verdicts apply to implications with their hypotheses, not to existence of their infinite inputs. I used the named O targets, earlier-round definitions and published statements, not another Round 14 track.

## 2. Frozen targets (SHA-256)

Relative to the workspace root:

| Path | Digest |
|---|---|
| theory-exploration/round14/r14-O/report.md | 56b30d1fe33528170140c1f3144c4941a4fe948031a7c7f77f6c684832f34c5d |
| theory-exploration/round14/r14-O/verify_r14_o.py | 73259628ccf9031be340df0fda3ed9811757ae9ebe8b41a1bb352f58718675c0 |

## 3. Probe results and independent derivations

### 3.1 O2 first: quantify the dichotomy before testing the product

**Domain and entry — STAND (R10–14, 37–60, 114–121).** Fix the lap orientation, a positive, growing sequence of *integers* with the eight specified quadratic transitions, legal pair units, and a fixed admissible finite exclusion set W and divisor-closed period list containing 1. No changing W, arbitrary rational seed, or arbitrary sequence of separate finite starts. Use a phase-zero cut as in R37. At a four-row start the first three 13-divisors are units. Direct evaluation gives:

| start | continuing paths mod 13 through the fourth input | caught starts | rejected starts |
|---|---|---|---|
| 0 | (4 or 11, 1, 11, 10) | 0,2,5,10 | 1,3,6,7,8,9,12 |
| 4 | (6 or 9, 8, 1, 5) | 0,2,5,10 | 1,3,4,7,8,11,12 |

At a rejected fourth input neither factor supplies 13. In a continuing block the final division can still output a multiple of 13: this is **next** fork capture. In a caught block the input is already zero mod 13 before the map with gap 13, so the 13-head has order at least two. Departure loses one. Once positive at a block start, order cannot go back to zero. This covers an initial nonunit, a zero arising at either early row, or any finite delay. An isolated 13-head input of order one is **not** this situation: e.g. phase 3 input 13 exits to 29, a unit. It cannot arise from the preceding integral entering map. If given a different starting cut, first advance to the aligned tail; do not classify from such a lone head.

If never caught, all inputs and successive ratios are 13-units. Integrality of the ratios at the other head primes follows the same way, and away from the heads directly from the label formula. Thus U gives actual odd labels and unit fees; ordinary unit-fee O forces U by persistence to the next 13-head. P is not another ordinary O branch.

**Late P at every depth — STAND (R39–47, 119, 177, 211).** With $y=b/(13a)$ the update is $y\mapsto y+13(a/a')y^2$. From a captured block start these are integral maps at 13. At phase zero the lap reduces to first $y+16y^2$, then $y+8y^2$. Iteration from 1 through 12 gives exactly 5,4,5,1,4,2,2,3,3,2,2,4 laps to zero. A different phase reaches the aligned lap after a partial lap. Equivalently rotate the two nonidentity maps. Thus post-head order $w=1$ is transient, not a reason to assume the late congruence immediately. For $h=v_{13}(y)=w-1\ge1$ every multiplier of y is 1 mod 13; h stays fixed. All eight phases have $v_{13}(b)=1+h+v_{13}(a)$.

For **any** positive shift s in laps, summing increments gives $v_{13}(b_{i+8s}-b_i)\ge1+v_{13}(a_i)+2h$. In fact the lap in y has quadratic coefficient $2439/22$, a unit, so the exact order adds $v_{13}(s)$: for a map tangent to identity mod 13 at y and displacement $\delta$ of order $l\ge2$, the first j displacements are $j\delta\bmod13^{l+1}$. Summing the increments through 13 steps gives $13\delta\bmod13^{l+2}$ by Taylor expansion (linear correction contains $\sum_{j=0}^{12}j$, quadratic errors have order at least $2l$). Iterate and take the prime-to-13 part. Only the lower bound for one lap is necessary. At phase four $X=b_i,Y=b_{i+8}$, the numerator of $C-1$ is $11(Y-X)-X^2$ of order at least three, denominator $(X+11)^2$ a unit. Hence late P has $C=1\bmod2197$, including arbitrarily deep or late capture. T134–181 tests all phases, transient failure, delays up to 40 and shifts 1,2,13,26,169,2197. These are checks, not the proof for unbounded parameters.

**Transport and factorization — STAND (R125–153).** In $x=b/a$ a step adds $(a/a')x^2$. The eight ratios sum to $2439/286$; conversion to b divides the lap quadratic coefficient by the initial head. Thus displacement has an exact double zero at zero for every positive iterate s. Reflection $z=-b-r$ has the same first image, so $P_i^s(z)=P_i^s(b)$. Writing $Y=P_i^s(b)$, divide
$$
 F_i(Y)-F_i(b)=(Y-b)(Y+b+r)/a_i
$$
by $F_i(b)^2$ to recover (9) and $C=(11/16)q_{i+1,1}/q_{i,1}$. No division by zero or requirement that q be integral. Real normalized states strictly increase off zero, so nonzero periodic points have no real intermediate state. At each nonreal state the derivative modulus strictly exceeds the ratio of absolute imaginary parts (even if the real part of the derivative vanishes). Telescope around the cycle: multiplier modulus exceeds one, including for iterates. All other displacement roots are simple. Exact period partitions the nonzero roots; monic division over the rationals gives (10), degree 254 for s=1 and at least $256^s-2-\sum_{j\le s/2}256^j>2$ for s>1.

Off W, degrees, nonzero constants, cleared pairwise Bézout identities and critical nonreturns survive reduction. The reflected root has least period s: a smaller period would divide s and give two different factors vanishing. Its displacement has **exact** order f because the leading coefficient, other factors and reflected input are units. It avoids zero and every critical state. Since b and its reflection are distinct predecessors of the same image, only the reflected one can be periodic. Including phase, first entry is the next cut, period $8s$. Comparing the return with the reflected point and then propagating uses only unit secants, so f persists at every subsequent cut. A prior zero or label mark would have been absorbing. This proves disjointness by entry time and period, not by assuming independent primes. All statements concern the specified finite list, with fixed exclusions; no uniformity as s grows is needed.

**Removing W — STAND (R149–151, 169–177).** The leading coefficient is supported on the head primes. At period one $C=11\,\mathrm{lc}(P_4)E_{4,1}(-X-11)$, so off W its positive powers are exactly A. At 2, $X+11$ has order 4 by oddness of the label, while the numerator is odd. At 11, $X,Y=9\bmod11$, so the order is one. At any other fixed excluded $p\ne13$, an eventual zero or a hit of $X+11=0\bmod p$ leads to a unit value thereafter. Otherwise the finite orbit eventually cycles. A numerator zero there gives $P_4(x)=J_4(x)$ and $P_4(J_4(x))=P_4(x)$, so the cycle is the fixed critical residue. Its disk contracts by at least one digit per lap by the first secant. The limiting denominator is a unit and the limiting numerator cannot vanish: that would make the rational critical point fixed over characteristic zero. Thus the valuation stabilizes, not necessarily at zero. T329–383 finds such critical residues at 43 and 269 below 400. Positivity removes any sign ambiguity. Finitely many stabilizations give one orbit-dependent rational 13-unit c in (12). On P the exterior residue is eventually $c^{-1}$, not necessarily 1.

**U after stripping any 13-power — STAND (R119, 179–207).** At phase four the only inputs mod 13 are 6 and 9; equality gives 2 and a flip gives 0 for C. These are not yet residues of A. If A stabilizes, $d=cA\bmod2197$ is a fixed unit. For every late edge with order $h_k=0,1,2$ the stripped value must match d through $3-h_k$ digits. For $h_k\ge3$ the test is empty. I allowed *every* such edge; no upper bound for a flip is used.

T66–85, 188–244 invert the simple disks by their slopes and realize edges by actual five-symbol lifts, not by assuming a symbolic adjacency rule. Independently classifying the entire cube at both phases gives eight survivors each. The phase-four cube, in symbol order, is:

|symbols|6,4,6|6,4,9|6,11,6|6,11,9|9,4,6|9,4,9|9,11,6|9,11,9|
|---|---|---|---|---|---|---|---|---|
|input|1215|2060|838|2190|971|126|1348|2193|

The 32 realized edges split **16,8,4,4** at orders 0,1,2,≥3. For each of 2028 d's I computed positive-length reachability, then kept edges reachable from cycles and able to reach cycles. This also catches bridges, which looking only for simple cycles might miss. Only these remain:

|d|all remaining edges|
|---|---|
|678|1215 → 1215|
|1276|838 → 838|
|2030|126 → 126|
|2056|126 → 1348 → 2060 → 126|
|2108|2193 → 2193|

No bridges or branching survive. In contrast, checking the first digit alone permits all eight edges with both outer digits 6, leaving the intervening digit free. On an infinite rightward path discard the finitely occurring edges after their last occurrences. Every remaining edge has both recurrent neighbors, so the table forces eventual lap period 1 or 3. Equal future symbol streams force equality of the integers: each shared simple block loses exactly one digit of input difference, hence arbitrarily many shared blocks imply divisibility by arbitrarily high powers. Positive real growth forbids equality. Periodic 13-adic streams alone would not give that contradiction.

This proves **P iff eventual constancy** and infinitely many distinct exterior prime powers nontrivial modulo 2197 on U by disjointness. It does not prove that any growing integer tail exists or that all such products stabilize. No other phase is silently substituted: e.g. using the same expression at phase zero on equal residues 4 and 11 gives 10 and 4 mod 13, not 2. Reindexing back to phase four is harmless. Replacing period one by a larger shift, even a fixed one, would change both the exact-period factor and the graph. The all-s transport and P estimates do not prove that different separator.

**Runs and shared restrictions — STAND (R121, 153–165, 207–223, 470–477).** At most 32 simultaneous pruning rounds suffice. With a run of m edges, removing 32 at each end leaves at least $m-64$ core edges if $m>67$. Comparison l laps apart, $l=1$ or 3, shares at least $2(m-64-l)$ symbols. This bounds that many digits by the valuation of the nonzero fixed displacement polynomial at the shifted cut. Applying (11) as checked in §5 below, with height ratio tending to $2^{256}$ (32 laps, not rows), gives $m=o(H_{8k+4})$. There is no effective absolute bound, and this is false on P.

Finite exterior congruences can be preserved one digit beyond exact order while changing the 13 address by CRT. I recovered both starts at R474–475, the shared numerator residue 1651 mod $127^2$, and orders 0 then 1 for the displacement at cuts 4 and 5. The critical displacements and 2439 are units at 127. I also stripped the entire exterior product independently from the monic reflected polynomial and (8) using a covering W, not just the shared prime. The two reported numbers 1 and 743 are C residues, not asserted A residues. R121,207,520 reject using common properties as a discriminator: those properties are proved on **both** hypothetical branches, with actual finite common tests. This is not an unconditional counterexample consisting of two infinite ordinary orbits, nor a proof that no additional argument could force stabilization.

### 3.2 O1: absolute placement and the height comparison

**Rows and reconstruction — STAND (R24–37).** The increasing reciprocal threshold and harmonic divergence give a late skip past all used labels; then $x'=x+x^2/(r/a)>x+r/a$ for $x>3$. Zero gap terminates, as does head one with an odd denominator. Coprimality of a and r gives $\gcd(r,bn)=\gcd(r,b^2)$ by multiplying by a. Multiplying $g_i a_{i+1}<2a_i$ bounds head and cumulative fee logs. The exact height error is $-\log(a_i g_i)+\log(1+r_i/b_i)$, hence $O(i+1)$, bounded for bounded heads. Summing with weights $2^{-i-1}$ gives (2), and $x'>x^2/2$ makes the leading coefficient positive. The specified O transitions have fee one. Even if reading O just as a head pattern, the only extra odd fee allowed by size is 3 at $13\to8$; it would give $b' = b(b+24)/39=7\bmod8$ for odd b, incompatible with the next $8\to11$ requiring $b'=5\bmod8$.

The small-representative example uses **all** sufficiently late cuts. Clearing the divisions gives a multiple of $M_i^2$; the two bounds give absolute value at most $(16/100+1/10000)M_i^2+O(M_i)$, hence zero eventually. A negative valuation of $Z_i/d$ doubles or worsens, impossible with fixed d. Precision against the pair grows, whereas a nonzero high-precision difference must lose 10 bits and two 11-digits per lap. Thus the recovered integers coincide locally, are nonzero, and eventually positive with $x>3$ by the fixed lower increment. A single successful scan is insufficient.

**Disks — STAND (R51–60; V79–102, 202–239).** T88–131 exhausts both odd-prime charts including exits on all next lifts. At 11 the initial choices are 2,9; the phase-2 choices 4,5 both give 9 at phase four; the phase-6 simple inputs are 1,3,6,8. Singular 10 always exits to 7, illegal next. At 2 the first division requires $b+11=8\bmod16$. For odd input to $(a,R,c)$ the odd-output equation is $x(x+R)=a(R-c)\bmod2R$, giving disks 1,7 mod 8 and 7,9 mod 16. Within a disk the first numerator has order one, the next zero; the initial guard loses three bits. The four pair losses total $3+3+2+2=10$; the two 11-blocks lose one digit each. Unit secants before the final odd-prime division give exactly one lost digit there. At each output precision injectivity plus matching counts on the selected disk proves surjectivity to the ring or the odd residues, not across arbitrary singular disks. Guard rows account for $16\cdot11=176$.

**Centers and carries — STAND (R64–90, 479–481).** For $m_p=2^{4+10k},11^{1+2k},13^j$ each idempotent is 1 in its component and 0 elsewhere, hence mutually orthogonal with sum 1 modulo M. Drop modulus one. Solving first for the pair gives $C=w+Ld$, $0\le d<13^j$; subtracting $B=w+Lq^*$ gives exactly R70 including signed lifts. Subtract M at the upper half for the stated centered convention; the displacement class of d minus $q^*$ is modulo an odd number. Counting admissible translations gives the difference of floors, including an endpoint equal to C.

For child residue increment $13^j f$, subtract the **integer** carry $(C-z)/13^j$ before multiplying by $L^{-1}\bmod13$; the least t has $0\le t<13$. Base-13 summation is then exact. Pair refinement moves w by $Lh$, $h=q^*\bmod A$. Equating representatives gives $Ad'+h=d+13^j u$ with $0\le u<A$ by the ranges. Thus the rectangle relation is equality of two numbers in $[0,13A)$, not just congruence. At the moving cut each of the eight output differences equals the preceding one times the row secant. The denominator product is $16\cdot169A$; dividing by the new lattice step leaves exactly the numerator product over 16. Within the guards the four dyadic orders one cancel 16 and all other tested orders vanish. Signed lifts obey the same congruences. No such 13-unit claim crosses capture.

T255–326 checks all idempotent components and both carry routes in 124 centers. The two child locations are 17808862127330701 and 63081551245; the latter's carry has 8305 bits, residue 155096 mod 1000003. Tests include minimum $k=1,j=2$, both signs and all words at two depths. V118–131 alone checks some relations only modulo the step or via a range; the independent test enforces the full rectangle.

**Counts and saturation — STAND (R94–108, 481).** Conditional on an available class, stride after the j losses is a unit at 13; any fixed coprime exterior stride preserves this. At further depth m there are $2^m$ continuations and $2^h13^{m-h-1}$ times 4 or 7 captures or rejections first selected after h successes. They sum to $13^m$; capture mass tends to $4/11$. Each individual progression has interval discrepancy less than one in lattice-point counts, not small relative error for one point.

Once $L>B$, $q^*=0$ forever. A zero d stays zero. For $e<j$ divide by $13^e$: multiplication by $A^{-1}$ fixes the first nonzero digit. Since $A=27\bmod169$, binomial expansion at a prime-to-13 power preserves order one and each 13th power adds exactly one. Thus the order is $13^{j-e-1}$, exactly the size of that coset, including 1 when $e=j-1$. T295–303 checks every four-symbol target. The case $5802$ versus $12985\bmod13^4$ has $e=0$, hence 2197 distinct indices. These are rotations of a fixed integer's discrepancies, not 2197 legal laps. One multiplier drives all depths.

The distance floor is $L13^e$ for a wrong word, zero for the correct one. $M>B$ selects at most one nonnegative representative at that height, not necessarily a match; it is not the same test as $L>B$. Subtracting $\log M$ from the bounded-head height law and advancing eight steps gives $256H_i-\log M+\log(169A)+O(1)$ for the new log ratio. The integer carry is the floor of the ratio, **not** of its logarithm. Counts below resolution and a nonmixing coset above it cannot force the true address to miss.

### 3.3 O3: ordinary high tails

**Exact identities — STAND (R227–250).** At $E=v_p(b)>0$, $v_p(n)\ge\min(E,v_p(r))$ gives $g\mid n^2$. Substitute $b=an-r$ into $b'=bn/g=a'n'-r'$ to obtain the first equality of (14); multiplying by $ag$ and reducing mod r gives the second. If label order differs from E, the smaller is the gap order and the output retains at least E. A drop therefore costs $2E-E'\ge2(E-E')$. At unit b a label prime divides neither r nor g. For a derivative start $Vb'-U=4ag b'+r^2=D^2$; the next error multiplies by $Vb+U+rV$. Squaring the transported congruence in (14) proves (15) without dividing by a fee. A common-power constraint determines a residue only if the coefficient is invertible. A product of independent constraints of length at least the gap interval gives at most one candidate, not existence or a first hit.

**Nonzero small form — STAND (R254–276).** Write $m=2^{j-i}$, $Z_i=b_i+\theta r_i$ with $\theta=1,1/2$ and analogous $\eta$. Iterating logs gives the first sum in R267 with weight $2^{-h-1}$; the initial shift has weight −1 and the endpoint $1/m$. For distinct same-row slots the linear coefficient is $\eta-\theta$, for a label followed by any later slot it is $-1/2$. For an earlier derivative the quadratic difference from the first row is $-r_i^2/(8b_i^2)$. The next row supplies $a_i g_i r_{i+1}/b_i^2$ times $\eta/2$ for distance one and $1/4$ otherwise. Thus the cleared integer numerator is $-r_i^2$ mod $a_i>1$, nonzero. Later terms start at fourth order; the first two expansion errors are $O(e^{CN}/b_i^3)$ in the cancelling case. Indeed $x_{i+2}>x_i^4/8$, the remaining weights sum to at most a constant, and the head/fee logs are $O(N)$ on the block. These bounds are uniform for a fixed trajectory. The smallest nonzero main term dominates; $m\le2^{N/8}$ cannot defeat $b_i=\exp(\lambda 2^i+O(i+1))$. Exponentiation proves both halves of (16), not just smallness.

**Matveev reduction, exception and overlap — STAND (R278–306, 345, 508).** External constants are checked in §5. For $Z=k_X X$ the factors are $a_i$ and $1/2$, not 2. After deletions the coefficient height is bounded by
$$
 O(N)+\log U'+O(Nm)+m(O(N)+\log U)=O(2^{3N/4}).
$$
Each exponent has magnitude at most $(\log Y+m\log X)/\log2=O(2^J)$, so $\log B=O(N)$. Remove zero exponents and base 1, include the remaining coefficient to exponent one. (16) rules out an empty form. A single rational power also works directly by comparing with the base or inverse. With l remaining primes, log comparison of (16) and R286 subtracts $(3/4)N\log2$ from $N\log2$; absorb $(l+1)^5$ and the constant per term into an exponential, losing only $O(\log N)$ besides that. This is (17).

For $W'=\sum\log p$, $l!\le e^{W'}$ yields $l=O(W'/\log W')$. Concavity after replacing $\max(1,\log p)$ by a constant times $\log p$ gives $l\log(CW'/l)$, increasing up to this bound for large $W'$. First $W'\gg N$, then in the range $W'\le N^2$ substitution gives $W'\gg N\log N/\log\log N$; beyond it the conclusion is automatic. Two offending positions could each choose **their own** bad deletion, contradicting this pair bound. Hence at most one position fails the universal assertion, not one per deletion or per slot type.

The same-row gcd divides the gap by $2an-D=r$. An earlier label divides a later denominator times intervening fees, costing $O(N)$ log gcd per pair. For an earlier derivative the cleared defects are nonzero: the first critical image has negative order at a prime of its head, at most −3 if dyadic; subsequent orders double or worsen, so it cannot reach a shifted zero or critical input. The doubled log norm bounds either defect by $O((h+1)2^{t-h})$ in log size. Split earlier derivatives at $i/2$, paying their own sizes before the split; geometric summation gives (19) since $i/2\le9N/16$ and $J-i\le N/8$. Any surviving prime order exceeds its sum at the other positions. This proves disjoint **dominant** supports, not global novelty.

**Fees, protection and next digit — STAND (R310–360).** For $p^e\parallel B$ with total fee exponent $F<2e$, the drop inequality inductively keeps $2E_j\ge2e-F_{<j}>0$. Therefore $f_j<2E_j$ for $j<T$ and $v_p(r_j)=f_j$. The exact increment $b_j^2/(a_j r_j)$ has order at least $2e-F$. This proves (20) simultaneously up to and including T; $F\ge2e$ leaves no condition and $K=1$ is vacuous. Subtract labels and clear only unit denominators to obtain (21); a nonzero determinant has magnitude below $2a_ua_v$. Equality of reduced ratios identifies the pair. T418–446 tests 6455 windows, including interior times. For start $2/11$, $b_2=2079$, $g_3=3$; from cut 2 to 4 the undepleted $2079^2$ fails, its quotient by 3 works.

For $B_i=V_X/\gcd(V_X,g_i)$ the birth divisibility follows from $b_{i+1}=b_i n_i/g_i$. Removing $\gcd(B_i,G)$ as well leaves a divisor supported on K. Total deleted log is $o(2^{5N/8})$ because $\log G=O(T+1)$; apply (18), not an estimate on raw size. The square modulus loses at most $\log G$ in addition to twice the earlier losses. Its log is $2H_i+o(2^N)$, larger than the two future head logs $O(T+1)$. This protects bases from **heads**, not small payments. For the longer horizon the block diameter $\epsilon N/4$ plus deletion exponent $(1-\epsilon/2)N$ leaves $\epsilon N/4$ in (17). The same whole-prefix overlap and fees fit, with one exception per subinterval. Neither horizon supplies fixed survivors forever in the unbounded case.

For primes avoiding all relevant gaps, orders stay e, $x_t-x_l$ has order at least $2e$ and the change of the square costs at least $3e\ge2e+1$. Summation gives (23); division by the exact order $2e$ and CRT gives (24). The sum is positive, its denominator a unit at each retained prime. Equal ratios transfer the test to labels; otherwise first enforce the size test for the low modulus.

**Bounded-high — STAND (R364–376).** Delete primes of $2b_0$ and those at most $2H$; the total radical cost is fixed by disjointness. Remaining primes cannot occur in heads, gaps or fees. Label births are fresh relative to earlier labels, persist at full order and prevent later marks; an earlier derivative is different. Pooling order N labels at $J+1$ gives $\log D_*\gg NR_N$. The positive sum after multiplication by $L=\mathrm{lcm}(1,\ldots,2H)$ is an integer at most $LH(v-u)$ divisible by $D_*$ on return. This gives (25), not a return deadline. The finite alphabet only forces low-pair repetitions. Multiplying the denominator updates yields (26), charging each retained birth once.

**Escaping or merely unbounded — STAND (R380–393).** Only $a_i\to\infty$ gives finitely many uses of each fixed pair by this argument. The fee list through $T'=o(NR_N)$ costs $O(T'+1)$ total log radical, so only $o(N)$ disjoint supports can lose half the lower bound. At a remaining label prime an old denominator or first later gap would incur an excluded fee. This is not an exponential no-gap window. Including every head and gap costs $O((T''+1)^2)$, hence works for $T''=o(\sqrt{NR_N})$; adding short derivative defects multiplies this cost by at most $O(2^L)$. Such windows can cover the block since $R_N/N\to\infty$. In the pooled no-payment window the positive numerator is bounded by the product in R388, log $O((v-u+1)(v+1))$, too small for a joint return on the shorter horizon. Use the pool through at least the time being tested. The budget in R393 is an upper bound, not a compulsory payment. No uniform last repetition, bounded head-prime set, or periodicity is assumed here.

### 3.4 O3: countermodels and switch

**Placement and lifting — STAND (R399–433).** The even and odd supports are disjoint. In (28), multiples of 60 preserve the required unit residues at 11 and 13; at a divisible head one uses zero. Odd heads match mod 8, even ones vanish there. The two odd neighbors multiply to −1 mod 3, while the even heads are squares mod 17 because 2 is a square there and the 3-exponent is even. In particular one must **not** assume $16\mid K_0$; it is unnecessary. For each type unique factorization makes the log step ratio irrational. Pigeonhole yields a nonzero arbitrarily small signed step on the circle from a positive multiple. Its finite multiples form the required net, and sufficiently distant targets allow a nonnegative second coefficient. The bounded placement uses a common interval of ratio below 2. The growing construction only advances stages after passing the next finite thresholds, with step bounded below and approaching $\log2$ from below. Both give positive greedy gaps below twice the head.

Odd blocks at 11 and 13 retain the simple residues, terminal head of order h requiring h division digits. At 3 and 17 the two-row test reduces to $x^2=-ac\bmod p$, simple and nonzero by the neighbor checks and $-1$ square mod 17. The initial 3-head uses $-r$; at 2 the initial odd-output disk is $a-r\bmod2^{h+1}$. In an odd-start pair the term $B(x-a)$ vanishes mod $2^{h+1}$; $-ac=1\bmod8$, and changing x by $2^{j-1}$ for $j\ge3$ toggles bit j of its square. The selected $2^h$ disk loses $h-1$ bits, the odd disks lose h digits. Unit odd secants or the dyadic orders 1,0 give onto maps at every finite precision. Inverting successively with prescribed next units and nesting suffices. Reserving one extra digit plus all divisor losses and bounded look-ahead costs $O((T+1)^2)$ in log modulus. CRT then gives one positive seed per prefix, with ordinary labels, reducedness and fee one, not one seed for every length.

**Avoidance and counting — STAND with the dyadic qualification (R401–409, 437–457).** Summing the two nonzero derivative-defect log bounds over all pairs costs $O(2^T)$ since $\sum(h+1)2^{-h}$ converges. Set the exterior bad primes to zero at the seed; they stay unmarked. Other repeated odd marks are impossible by the defects, absorption after a label, and the one-row gcd. Active odd derivatives are units. At 2 the derivative order is exactly one at every odd phase and zero at every even phase, so the whole-product gcd divides 2. T500–525 constructs additional four-row starts in both profiles, preserving only an active address and imposing zero modulo the stripped defects. It checks every whole-product gcd.

For a cleared nonconstant slot polynomial, translate to nonzero constant c. Evaluation at $cMt$ divided by c is integral, 1 mod M and unbounded in absolute value, hence yields a prime outside any finite list. A label mark avoiding the defects through its birth cannot conflict with an earlier slot and absorbs forever afterwards. Exempt its prime from later zero prescriptions. Every fixed finite initial list eventually fits the $2^T$ log budget, so the number retained tends to infinity. This does not reserve all future primes at every stage.

With $L=2^T$, the CRT stride has log $O(L)$ and the proposed interval supplies order $e^L$ seeds. Slot sizes have log $O(L^2)$ and each slot increases strictly with seed. A bad radical with s primes satisfies $s!\le e^{L/100}$, whence $s\le4L/(100\log L)$ eventually. There are at most $L^3$ exponent choices per prime, so counting the cofactor, radical and powers costs at most $\exp((.25+.01+.12)L)$. Even after multiplying by $2(T+1)$ this is $o(e^L)$. Thus the **same** start avoids every bad deletion for every slot. The strict lower bound dominates the required block bound, and the extra overlap costs at most $\log2$.

The second model instead reserves both kinds of standard witness through prescribed horizons. A defect through $H(i)$ excludes a second mark there, and for $N\le i\le J$, $J\le\lfloor9i/8\rfloor$. Its large log prevents deleting the witness within the given allowance. That model need not have the first model's overlap bound, growth bound on starts or absence of later derivative returns. In the sequence quotient (R409,459–464) the identities are eventually componentwise. Summable normalized log errors give $\log b_i(T)=2^i(\log b_0(T)+O(1))$. Starts escape; a uniform bounded subsequence would give an infinite ordinary start by determinism. No counterexample to ordinary HighExclusion follows.

**Finite high replays and 197 — STAND (R483–498; V269–428, 437–444).** The profiles are direct finite tests, not asserted to have the full exponent pattern (28). T449–497 starts again from the two seeds, recomputes greedy subtraction as fractions, checks all witness primes for primality and uniqueness, full-order next digits and all distinct shifted pairs in eight rows. Five private primes have product above $2^{32}10^5$; a deleted divisor can remove at most its own size from that squarefree product. This does not test (27) asymptotically.

At 197 I evaluated the offsets even mod $197^2$ using nonzero placement parameters. Since $197\cdot196\mid K_0$, all offsets disappear there except the prescribed $2^{60u}$. The transitions (input, u, output) are (93,0,165), (165,0,195), (195,17,195), (195,13,165); none has a zero label or denominator. Only the first has a mark, at phase zero, exactly one digit since $2\cdot93+11=197\bmod197^2$. This unique mark allows the CRT exemption. Induction gives first aligned return to 165 after $8(w+2)$ rows from cut 8 for every integer $w\ge0$, or none under indefinite holds. T528–567 includes waits 0,1,2,197,10000 and a wrong switch. The conclusion denies a uniform prefix deadline for this particular return, not periodic-orbit bounds or (25).

### 3.5 Verifier reliability and blind spots

**STAND at finite scope (R503–510, 521–543).** The original command V431–444 ran successfully with assertions and matched all nine stdout lines. T570–610 separately traces the hash-pinned program, captures stdout/stderr and compares the transcript. All 17 named functions were called and all 67 distinct assert lines executed. The only unhit statement on this run was V9, the deliberately unreachable optimized-mode error when assertions are enabled. No dead mathematical routine found. This is statement evidence, **not** all-branch coverage.

- V79–102,202–239 test forks and lag but not arbitrary late entry, every phase of y or all shifts. V162–192 does assert the entire core dictionary. The independent test uses five-symbol preimages and transitive closure, not the author's pruning loop.
- V242–266 asserts 127 entry and only the second C digit mod 13 at V265, printing the full value. It does not compute the general exterior product or prove stabilization of excluded valuations. T329–383 verifies both exact C residues and independently strips W in these cases.
- V105–159 uses one rotation and three perturbed lifts, not an infinite guarded run. V335–387 checks selected short identities and first-label witnesses. V390–413 checks endpoint congruences for the initial denominator, not all bases and intermediate cuts. V416–428 checks mod 197, not exact depth two arithmetic. The supplements above address these gaps. Neither script verifies a Diophantine theorem by sampling.
- The main residue, exterior, carry, fee and switch tests run before executing the original program. Only its two high profiles' concrete heads, seeds and prime groups are taken as witness data and revalidated; no original arithmetic function is called as a correctness oracle.

## 4. Complete adverse findings

**F1 — FIXABLE, O3 R457, read with R402,431,441.** “The first model has no slot reuses on its entire stage” needs **“outside 2.”** Likewise keep the final derivative clause of R402 within its preceding odd-prime qualification. At every odd phase, b is odd and the gap is divisible by 8, so $D=2b+r=2\bmod4$. Already $D_1,D_3$ share 2. Both eight-row replays have this mark at 1,3,5,7. Replace the shorthand with: “Different slots in the first family have disjoint odd support; overlap against the remaining product divides 2.” The detailed theorem and deletion estimate already allow this. No change to (27), the fixed-witness distinction or the ordinary results.

**DOWNGRADE: none. BROKEN: none. No other FIXABLE findings.** In particular, absence of an ordinary infinite start is not a defect in a prefix construction; failure to test an asymptotic assertion in Python is not an invalid paper proof.

## 5. External inputs, ES ban and six-tier accounting

**Fixed-form input — STAND (R157–165, 223, 506).** I checked [Schlickewei 1976, p. 86, Satz 1.1](https://gdz.sub.uni-goettingen.de/iiif/image/gdz:PPN243919689_0288:00000090/full/1000,/0/default.jpg) and [Bilu, Astérisque 317, p. 4, Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5). Do not substitute the literal first theorem of the 1976 paper: it concerns simultaneous conjugate-root data with independence of 1 and the targets at each place, primitive coordinates and nonzero denominator. The general fixed-form version used in R506 is explicitly Bilu 2.3 (credited there to [53,54]); it requires independence **of forms at each place**, not independence of the targets across places. The citation chain works via that stated formulation.

Use the finite primes W and infinity with $|p|_p=1/p$ and fixed extensions. At each place the two forms have determinant one; coefficients are algebraic. With $(X,1)\in\mathbb Z^2$, sup height X, the infinite product factor is X. At a positive maximum choose $(X_1-\beta X_2,X_2)$, otherwise coordinates with product at most 1. Precision sum above $(1+\epsilon)\log X$ gives the strict product bound $<X^{-\epsilon}$. Finitely many rational proper subspaces intersect this affine slice in finitely many points. There are finitely many form selections for each fixed depth; exact zeros are finite exceptions.

In a pullback of length l, repeated ramification would require two critical hits. The negative-order obstruction proved above precludes that, so multiplicity is at most $2\deg f$. At each prime only one distinct root can exceed the fixed separation bound; all other contributions and leading coefficients cost $O_l(1)$, also for a singleton root. With eight possible phases, the resulting limsup divided by current height is at most $2\deg(f)2^{-l}$. Take the depth limit **after** the height limit. This proves (11); it is ineffective, not a moving-target result.

**Squarefree growth — STAND (R165,507).** [Bérczes–Evertse–Győry 2013, p. 730, Thm 2.2, (2.5)–(2.6)](https://publi.math.unideb.hu/paper/1797/download/10_5486_PMD_2013_5748.pdf#page=4) applies with $K=\mathbb Q$, $S=\{\infty\}$, $d=s=|D_K|=Q_S=1$ in the source notation. The cleared polynomial has degree $n=d_s\ge3$, nonzero discriminant, integral coefficients and fixed clearing supported on W. Its nonzero value is $uY^2$ with signed nonzero squarefree u and integer Y. The source's joint height is $\widehat h=\log\max(1,|u|,\|f\|_\infty)$ and its specialized bound on both heights is $(4n)^{212n^4}\exp(50n^4\widehat h)$. Thus $\log H_i\ll_s1+\log|u|$; deleting W costs only a fixed radical. Since $\log H_i\sim i\log2$, the squarefree log is $\gg_s i$. Separately (11) gives $\log A=(d_s+o(1))H_i$. These hold for each fixed period and on both tails, not uniformly for changing degree.

**Logarithmic forms — STAND (R284–294,345,508).** [Matveev II, Corollary 2.3, (2.4)–(2.6)](https://www.mathnet.ru/links/11696330cc866d273c92c771a63da235/im314_eng.pdf#page=4) permits the unweighted maximum exponent from (1.4); do not apply the independence-requiring Theorem 2.1 directly. The exact multiplicative form in [Luca–Oyono 2013, p. 3, Theorem 2](https://math.colgate.edu/~integers/n33/n33.pdf#page=3) for nonzero product-minus-one has
$$
 -\log|\Lambda| < 1.4\,30^{t+3}t^{4.5}D^2(1+\log D)(1+\log B)\prod_{j=1}^t A_j.
$$
Here D=1, all remaining bases positive rational, exponents nonzero integers, $B\ge\max(3,\max|b_j|)$ (3 is safe extra slack). $A_j=\max(1,h(\gamma_j))$ covers $D h$, absolute real log and 0.16. The coefficient need not be independent of the primes. Nonvanishing was checked before factorization. For comparison, the real additive corollary permits the first constant $(e/2)30^{t+3}t^{4.5}$; for $|\Lambda|<1/2$, $|\log(1+\Lambda)|\le2|\Lambda|$ and the slack to 1.4 absorbs $\log2$ here. Thus the R286 coarse bound is justified with no hidden dependence on the number of primes.

**Zero ES reliance — STAND (R18, 502–510; V1–444).** R18 and R510 are disclaimers only. No EffectiveSubspace.lean call, imported consequence, effective exceptional cutoff, varying family estimate or conditional step was used. V imports only itertools and math and has no project dependency. I checked the elementary charts, growth, critical defects and high-word arguments without importing older conditional mass bounds. The older O12 reservation, arrival weight and $3/2$ survivor update agree with R18; its minimizing rule is not a property of the actual seed. The graph separator needs none of the three non-elementary inputs.

**Answers and tiers (R8–18, 512–521).** A: alternative (c), absolute positioning and a barrier, ordinary realization **OPEN**. F: the stated phase-four period-one separator **proved on paper** with finite certificate; universal stabilization **OPEN**. G: bounded-high and escape to infinity **both OPEN**. The retention restrictions and finite/sequence countermodels do not prove or disprove an ordinary infinite high trajectory.

|Tier|Independent verdict|
|---|---|
|1|STAND — no resolution of odd greedy.|
|2|STAND — neither O nor either high branch closed.|
|3|STAND — conditional family exclusions, early-return restrictions and prefix constructions only; keep F1's dyadic exception.|
|4|STAND — necessary carry, residue, fee, protection and next-digit laws under their specified hypotheses.|
|5|STAND — equivalence on the stipulated domain. Shared properties are not a U-specific test; the payment counterexample is in the finite/sequence model, not an ordinary infinite orbit.|
|6|STAND — finite replays and graph evidence only. No formal proof or external acceptance follows.|

No tier promotion is warranted. No claim of independent existence is hidden in the U/P equivalence.

## 6. Reproduction

From the workspace root, assertions enabled. Exit status **0**; stderr **empty**.

~~~sh
python3 -B theory-exploration/round14/r14-redteam/verify_r14_rt_o.py
~~~

Exact stdout:

~~~text
Charts: 13 forks 2/4/7 twice, 11 singular exits {7}, dyadic disks OK
P: 8 phases; delayed forks through 40; w=1 transient; shifts through 2197 OK
U: 8 states / 32 realized edges / 2028 units; cycle-to-cycle cores [678, 1276, 2030, 2056, 2108]
Edge orders (3 means >=3): [16, 8, 4, 4]
O2: both 127^1 replays, full exterior extraction; critical primes <400 [43, 269]
O1: 124 CRT centers; both carry orders; 100 signed lap tests; rotation 2197 OK
O3: fee windows 6455 negative controls {'extra': (2, 11, 0, 1), 'fee': (2, 11, 2, 4)}
197: switch incl. depth one; waits 0,1,2,197,10000; wrong-offset control OK
Author trace: functions 17 assert lines 67 only guard may be unhit
Fresh defect-zero prefixes: 2 x 4 rows; whole-product overlaps divide 2
Author stdout exact; both seeds rechecked, 160 private primes; repeated 2 in D1,D3,D5,D7
PASS: finite checks only; no infinite ordinary orbit inferred.
~~~
