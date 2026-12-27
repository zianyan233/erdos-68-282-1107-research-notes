<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# Task 015 · Independent Round 2 red-team audit

**[EXACT COMPUTATION] The replacement ray is not sharp.** On Phase 3 + original T-A1 + all three new cofactor rows, the exact maximum of $r/S$ at $j=0$ is **$4528343/110782159$**. With the two-error refinement included it is **$69781/1722983$**. Both exceed $1/31$ by more than 25% of $1/31$. Neither changes the full-cone maximum $659/9521$. These are optima of menus of upper bounds, not counts of words.

**[PROVED — PAPER] The substantive claims survive in their stated domains.** The most useful correction is to the interpretation of O's opening bound: it is not seed-uniform. Its bridge delays can actually be strengthened from 34/52 to **37/53**. A's neighborhood saving is real; B's estimates do not give the required diagonal count; T's inverse theorem survives the pinned-last-edge challenge, but its witnesses need not be greedy.

**[OPEN] Recommendation:** archive T as an obstruction theory. Do not fund a generalization based solely on more signs. Neither version of #282 is decided by these results.

References A, B, O and T below mean the numbered lines of the corresponding sibling `r2-*/report.md`. A tag governs its paragraph and associated displays or its entire table row. A verdict on a stronger reading is explicitly distinguished from the author's actual assertion. Paper arguments, finite exact calculations and inherited hypotheses are separate; no new Lean build was performed.

## Verdict ledger

| Source lines | Verdict | Reason |
|---|---|---|
| A 28–90, 96–146 | PASS | [PROVED — PAPER] The splice gives local units; primitive Gaussian directions are separated even when the base pair has content. The determinant bound uses a difference of two positive slopes, not their sum. |
| A 150–204 | PASS | [PROVED — PAPER] Every missing ratio is primitive and locked after splitting. The rational fallback is weaker but still saves at F. |
| A 195–204 as an independent new approximation principle | REDUNDANT/TRIVIAL | [PROVED — PAPER] The spacing principle is already in 03:391–398. The quotient being fixed and the order of reconstruction differ. |
| A 207–313 | PASS | [EXACT COMPUTATION] The weighted margin is $-5588543/36$; the worst certified tube slack after reserving $y/20$ is $174553/36$. |
| A 317–360, 499–504 | PASS | [EXACT COMPUTATION] Both old witnesses fail, the three stated survivors pass. Sharpness of the small illustrative replacement would be false; A does not claim it. |
| A 364–395, 400–449 | PASS | [PROVED — PAPER] The prefix attaches at the correct count and positive-sum maximum. The changed guard is necessary for the reported small-clearer certificate. |
| A 485–497 as additional progress | REDUNDANT/TRIVIAL | [PROVED — PAPER] Same dense family as T-C:242; valid obstruction at cap one only. |
| B 14–70 | PASS | [PROVED — PAPER] The free terminal outputs distinguish three endpoint tests. The singular 11-input is killed by an obligatory next block. |
| B 74–129 | PASS | [PROVED — PAPER] Positive growth and every-depth restarts, not inverse uniqueness, give the coefficient. At index 5 the final 13-unit costs one extra digit. |
| B 133–191 | PASS | [PROVED — PAPER] The nearest-grid term has squared sum at most $6Rd/M$; the harmonic term fits the same norm with a logarithm. |
| B 195–269 | PASS | [PROVED — PAPER] Entire extension is for the inverse of a normalized past, not an individual inverse branch. Disjoint delayed splits suffice. |
| B 273–336 | PASS | [PROVED — PAPER] Polynomial stripping prevents a constant limit under the specified coefficient condition. Pairs have an extra affine-unit case. |
| B 340–384 | PASS | [PROVED — PAPER] The fourth moment controls different conditional digit sets; the losses at any one small conductor are negligible in the claimed range. |
| B 388–410 | PASS | [PROVED — PAPER] Exact window union and monotone pullback, not a product of independent tests. |
| B 388–395 as an independent escape estimate | REDUNDANT/TRIVIAL | [PROVED — PAPER] Concatenation contributes no second membership restriction at infinite depth. |
| O 18–47, 51–79 | PASS | [PROVED — PAPER] Last-cover assignment works even after drops; the moving horizon is for a fixed path. |
| O 6, 41 if read with an absolute seed-independent error | OVERCLAIMED | [PROVED — PAPER] Finite repeated-squaring choices based at 9 leave only the prime 3, for arbitrarily many steps. The proof itself exhibits the seed dependence. |
| O 83–131 | PASS | [PROVED — PAPER] The clock at 3 uses the divided coordinate; the two landing bounds are conservative, not sharpness results. |
| O 135–173, 206–218 | PASS | [PROVED — PAPER] Ties and finite shadows are compatible with termination. A shared fee sequence does not preserve the heads. |
| O 177–202 | PASS | [PROVED — PAPER] Coprimality gives the exact stripped denominator, and the scaled tails approach the rational grid point strictly from above. |
| T 22–75 | PASS | [PROVED — PAPER] Cross terms have symmetric height product. The forward cut turns a pair into a pin, not the reverse. |
| T 79–108 | PASS | [PROVED — PAPER] The last label is free in a reduced progression; its own two cofactors are already independent of that label. |
| T 110 as a new residue-symbol realization theorem | REDUNDANT/TRIVIAL | [PROVED — PAPER] Classical symmetric residue-matrix freedom plus the incidence space of the line graph. This does not subsume the exact-loss statement. |
| T 114–127 | PASS | [PROVED — PAPER] Proper subsystems have different witnesses, and the auxiliary modulus precedes the choice of path length. Connectedness cannot simply be removed. |
| T 131–152, 156–175 | PASS | [PROVED — PAPER] The escaping cofactor carries a necessary sign. The 13-obligation is conditional on a single occurrence; the 17-obligation is unconditional for finite completions. |
| T 177–186 as a completed disproof | GAP/FLAW | [OPEN] Neither the return bound nor the cofactor exclusion is proved. The source correctly presents a conditional route, not a disproof. |

## A · Joint count and exact menu audit

### Lifts, constants, and recovery

[PROVED — PAPER] A:96–110. If $2\mid M$, both coordinates are odd and their norm is 2 modulo 4, impossible. At an odd divisor prime of $M$, neither inertness nor simultaneous divisibility by both split factors is possible, since either would force the rational prime to divide both coordinates. Thus the full required doubled valuation lies on one side. Selecting half the required order gives $N\beta=M$ with no rational prime dividing $\beta$. This includes powers and $M=1$. There is no global coprimality requirement on $X,Y$.

[PROVED — PAPER] A:112–136. Multiply one lift by the conjugate of the other. With $Q=N\eta$, $D=M_1'M_2'$, the real part is $Q(d^2-f^2)>0$ and $d^2+f^2=D$, hence $2d^2>D$. The imaginary part has magnitude $2Q|df|$. Both slopes lie in $[0,8\,2^{q-p}]$ because each smaller base has at most three dyadic factors. Their difference is at most the same 8 times the scale, not 16. Since $X_1'X_2'\le QD$,
\[
 |f|\le4\,2^{q-p}D/|d|<4\sqrt{2D}\,2^{q-p}
 <8\sqrt 2\,2^{m+q-p}<16\,2^{m+q-p}.
\]
At the inclusive boundary $p-q-m=4$ this is strictly less than one. Primitive parallel vectors differ by sign only, which the square removes. Choose a deterministic largest-coordinate pivot, including ties. In either chart the product of absolute pivots lies in $[2^{m-1},2^{m+1})$. Thus diameter is $O(2^{q-p})$ and distinct spacing is at least $2^{-m-1}$. This proves the claimed $O(1+2^{m+q-p})$, axes included.

[PROVED — PAPER] A:138–166. The nonzero cofactor has modulus $\asymp2^{p-m}$, so the disk count is $O(2^{2(p-m)})$ even at the small end of an occupied box. For specified norm $Q$, split exponent allocation costs at most $4\tau(Q)$; ramified and inert exponents introduce no extra allocations. In V this disk exponent is exactly $a_2$. The direction and cofactor fix the two bases as **values**. Factoring these products costs a fixed power of the divisor function at polynomial height; no independent summation over $K$ remains.

[PROVED — PAPER] A:50–60, 167–193; 03:38–62, 225–265, 430–449. Write $e_1=EKt,e_2=DWt$, $v_1=JRW,u_2=JHK$. Minimality means $p\mid M_i\Rightarrow p^2\nmid A_i$, not numerator coprimality. It gives $(e_i,u_iv_i)=1$ and $(u_i,v_i)=1$. In particular $J,W$ are disjoint since $W\mid e_2,J\mid u_2$; both are prime to $V$. Thus $(KV,J)=(tV,W)=1$ by $e_1$ and the disjoint moduli. Also $(E,u)=1$ by $e_1$, and $(K,D)=(t,H)=1$ by $e_2,u_2$. For each rotation the table gives a unit at each lock: the square of the remaining ratio equals minus the square of that unit.

| Fixed modulus; bases split | Remaining ratio | First lock | Second lock |
|---|---|---|---|
| [PROVED — PAPER] $V: DWt,JHK$ | $E/u$ | $DW/(KV)$ at $J^2$ | $HJ/(tV)$ at $W^2$ |
| [PROVED — PAPER] $W: EtV,HuJ$ | $K/D$ | $uW/(EV)$ at $J^2$ | $Wt/(JH)$ at $V^2$ |
| [PROVED — PAPER] $J: EKV,DuW$ | $t/H$ | $uJ/(EV)$ at $W^2$ | $JK/(DW)$ at $V^2$ |

[PROVED — PAPER] Each denominator and numerator is a unit by the same two step conditions. The large/small base ratios are terminal/second, terminal/first and second/first, respectively. All exceed one. Modulus one costs one class. At the other two coprime moduli, unit roots and CRT cost divisor-many classes. A distinct primitive ratio in the same class has nonzero cross determinant divisible by their squared product. For $E/u$ this gives spacing $\gg (JW)^2 2^{-2u}$ over length $O(2^{b-u})$; the other rows follow from the table with numerator-plus-denominator costs $c+a,z+h$. Once these values are recovered, $q_V$ is known even in the rotated counts. Reject nonintegrality, split $R^2\mid e_1^2+u^2q_V>0$, force $A_1$, and pay for $L$ once. Further tests only delete tuples. Neither a local-to-global converse nor probabilistic independence is being used.

[PROVED — PAPER] A:195–204. At fixed $q_V$, $(x,V)=1$ and rationalization gives a one-sided interval of length $O(2^{2U-P-y})$ for $x/V$. Spacing $\gg2^{-2y}$ yields the extra $[y+2U-P]_+$; the positive square root fixes $T$. **Provenance:** 03:345–368 fixes the smaller base for P2; 03:391–398 uses reverse spacing at $\sqrt{A_1}$; 03:430–449 already locks the last ratio. 04:295–310, 360–365 and 05:428–452, 568–577 hold $y_0$ fixed and then sum it. The row constructors in `scripts/lp_phase2.py:16–44` and `scripts/lp_phase3.py:16–71` add no all-smaller-base cofactor count or corresponding $\sqrt{q_V}$ reconstruction. The **rows** are absent in this corpus; the tools behind them are not new. A feasible older ray cut by even the weaker bound rules out its being implicit as a logical consequence of the old menu.

### F, square exception and tube

[EXACT COMPUTATION] A:214–275. At both endpoints $(P,U,g-y)=(3957074,584334,568690)$, $B-l=2562871$, $a_2=2306048$. The two positive parts vanish, so $C=l+a_2-B=-256823$; the rational surcharge is 15644, leaving $-241179$. With $(\mathcal E,\mu)=(3941430,6745480)$, $\lambda=8167205/9$, $D_0=3657085/3$, the new weighted value is $-5588543/36$ versus the old $2390207/12$. The equality control $(5,13,910)$ has $(A_1,q_W,q_V)=(9,1325,29)$ and $d=1$. The displayed cubic’s gradient multiples have rank 15 already modulo 101 by evaluation, sufficient in characteristic zero.

[PROVED — PAPER] Each occupied label-cell has a tuple, and each tuple selects just one label-cell with the common half-open convention. Charging every tuple dominates the weighted incidence sum; this is not a pointwise cell cap. For $A_1=s^2$, positivity gives $sJRW>e_1$ and integer $d=sJRW-e_1\ge1$. Thus $q_Vu^2=d(2e_1+d)\ge2e_1+1$, incompatible with a growing positive $e-a_2-2u$. It does not exclude bounded examples.

[EXACT COMPUTATION] A:279–313. Subtracting $1000\|f\|_1$ from the smaller endpoint value gives, in order for $\mathcal E,43\mu-70\mathcal E,2\mathcal E-\mu,D_0,g-y,2(j+w)-b-u,3y-n$,
\[
3926430,\ 13417540,\ 1115380,\ 3646585/3,\ 561690,\ 3951074,\ 801869.
\]
For $e-a_2-2u,-C-y/12,-C-D_0/12-y/20$ the results are $245823,26471/2,174553/36$. All are strictly positive with the full norm, without dropping the fixed coordinate.

[PROVED — PAPER] The second and third margins select $(10\mathcal E-\mu)/36$ over both competing widths by cross multiplication. Homogeneity covers the entire closed tube, not only the endpoints. The cost $N^{1/600}$ consumes less than $3y/600$ in logs, leaving $9y/200>y/25$ in the weaker weighted bound, with slack for constants and polylogarithms.

### Five levels and the extra optimization

[EXACT COMPUTATION] A:317–355. All five proposed vectors pass the previous rows and both forms of T-A1. In the stated order the recomputed $(R_V,R_W,R_J)$ ceilings are
\[
(-540383,4966413,6956885),\quad(-2,22,28),\quad(1,21,25),\quad
(20633,71533,41627),\quad(11866729,92787881,79095035).
\]
Thus the first two are removed and the latter three survive. In particular the first excluded witness also violates the rational bound: its surcharge is $995236-836316=158920$, insufficient to admit $381463$.

[EXACT COMPUTATION] **Independent branch certificates.** All menus below contain Phase 3 and $R_V,R_W,R_J$. “Both” retains the original and two-error disjunctions. Coordinates are $(j,w,y,k,a,b,c,u,h,z,l,r)$.

| T-A1 | Slice | Maximum $r/S$ | Nodes / leaves |
|---|---|---:|---:|
| [EXACT COMPUTATION] Original | $j=0$ | $4528343/110782159$ | 270 / 226 |
| [EXACT COMPUTATION] Both | $j=0$ | $69781/1722983$ | 376 / 321 |
| [EXACT COMPUTATION] Original | full | $659/9521$ | 113 / 91 |
| [EXACT COMPUTATION] Both | full | $659/9521$ | 132 / 106 |

[EXACT COMPUTATION] The maximizing slice rays, respectively, are
~~~
(0,46396159,64386000,0,0,0,9266250,408566,0,50182841,6890325,4528343)
(0,717335,1005648,0,0,0,144730,0,0,791137,148751,69781)
~~~
[EXACT COMPUTATION] Both bind V and original T-A1. The first violates the extended OR by $1912565/2$; the second binds it. The full witness is A:327. No search for new rows was used. The updated slice $\sigma_3$ values are $106253816/110782159$ and $1653202/1722983$.

[PROVED — PAPER] Certificate logic: clear each row by its own positive denominator. For objective $c$, normalization $D$, each pruned node verifies a nonnegative row combination with $\sum d_iL_i+vD-c\ge0$ coefficientwise. Here $r\ge0$ is harmless because independent positive witnesses exist, and mandatory for the threshold problem. The bound follows for all nonnegative points without dividing by a zero scale. If the relaxation can beat the incumbent, either its point passes every disjunction and improves the incumbent or every child of a violated disjunction is visited. The dual inequality and feasible witness, not the pivot heuristic, certify equality. This audits the specified homogeneous menus; transfer of inherited rows to actual counts uses their original hypotheses.

[EXACT COMPUTATION] A:400–449. The seven determinant checks $s_i\lambda'+it'\ge10$ hold at $3/2,70/43,2$ with $s=(45,36,29,23,19,16,14)$. Affinity between knots and nondecrease thereafter suffice. The old small ray violates the extended OR by $651438/29$. With the extended T-A1 replacing the original, maximizing $4n-B$ at $n\le1$ gives $\min B/n=57347611/166029510$, 97 nodes / 87 leaves, maximum coefficient slack on $r$ of $7095/53$. The small ray also passes the original and all three new rows, so adding them cannot raise this minimum.

[PROVED — PAPER] A:364–395; T-C:132–168, 185–212. First the ray, then the tube, have negative excess. Third and fourth, the slice and full cone do not. Fifth, terminal counting is not prescribed-seed reachability. For the lifted test, $m_{i+1}\le2m_i$ gives the lower edge $2^{1-R}$. Set $m_1=C_{\rm count}=1$ and use $R-3$ transfers with $p_i=q_i=0$, $s_i=1/2$, $X_i=m_i-1/2$. Then $m_{i+1}=2m_i-1/2$ gives $H'=(2^{R-3}+1)/2$. Prefix spacing follows from $X_{i+1}=2X_i$ there. At the join $X_{\rm prev}=H'/2-1/4$ while $X_{\rm first}>3H'/4$, and the incoming suffix deficit is $<H'/4<m_{\rm prev}$. No join is needed at $R=3$.

[EXACT COMPUTATION] On the unscaled small ray, $3w=2(c+y)$, $4w>3B$, $3(c+y)<2n$, and both $a_1+a_2,c+a_2\ge B$. The verifier checks all transfers and prices for $3\le R\le80$.

[PROVED — PAPER] Each prefix pays at least one in the adjacent-Pell price from $2s_i$ alone. The scaled suffix permits $C'=H'$ because its relative $r=0$; this pays the original one, not conversely. Thus $n=H'/\theta_*$ gives the claimed upper edge. Dividing by $3(2/3)^R$ gives at most $(16\theta_*/3)(3/4)^R$, already $<1$ at 3 and decreasing. This obstruction is specific to the named rows and spaced prefix comparison.


## B · Arithmetic, dispersion and analytic proof stress tests

### Endpoints and restarts

[PROVED — PAPER] B:14–35. With $r=gc$ and $d=(b+r)/a$, integrality and oddness of $d$, $b'=bd/g$ integral and $(c,b')=1$ give $\gcd(r,bd)=g$ exactly. They do not follow merely from $F(b)$ integral. With $s=r/a\in(0,2)$, $y'=yd/s>d$ for $y>2$. Once a fresh choice is made that late, no earlier deletion can matter. The remainder must tend to zero or an eventual tail of eligible consecutive odds has divergent reciprocal sum. If deletion blocks the ordinary minimum forever, monotonicity similarly forces consecutive odds. Thus one may restart arbitrarily late at the requisite phase. Only on the cancellation-one cycle do acquired primes persist automatically. The test at $g>1$ must remain (1).

[EXACT COMPUTATION] B:16, 37–54, 323–334. Re-enumerating the odd dividing blocks and their derivatives gives exactly the displayed regular sets in both tables. The critical 10 at $(11,6)$ gives 7 at phase 2 on every lift; the critical 5 for index 2 gives 14 at phase 4. These fail a compulsory following block. For the raw first word the local masses multiply to $221/104412$; the ambiguous dyadic even cases $(1,3),(3,2)$ give respectively 512 lifts at residues $\{0,2\}$ and $\{0,2,4,6\}$ each modulo 8 at phase 7, and $(1,2)$ gives none. The third formal digit from 3533 is even despite entry to the invariant lattice.

[PROVED — PAPER] For the imported raw density (track-B:53–99), a negative valuation cannot be repaired. At odd primes a zero just before a division has already received a second prime factor from the preceding row; the resulting trap persists. The exceptional 11-digit enters a trap, unlike the unit test. At 2 the even valuation evolves as $2m-e$ below $e$, at least $m+1$ at equality, and $m$ above it. With the finite exceptional counts, the phase masses satisfy $u_s=3/32+u_{s+2}/4$ at 1,3 and $u_s=1/8+u_{s+2}/2$ at 5,7, initial mass $u_1/4$. At 11 the masses satisfy $u_0=(1+2u_2)/11,u_2=(4+2u_6)/11,u_6=(5+4u_2)/11$; at 13, $13u=4+2u$. The regular-only remainder shrinks geometrically, so finite inner/outer cylinder approximations and CRT justify the density, not mere closedness. Large negative integers go positive in one row and positive real reciprocals grow.

[PROVED — PAPER] B:50–70. Simple odd blocks after $x=x_*+pt$ have a unit linear coefficient and higher coefficients in $p\mathbb Z_p$, hence are bijective onto the output by successive digits. At 2 the initial class is $13\bmod16$; in odd coordinates the normalized pair derivative loses one valuation before division by $2^e$, so the extra widths are $3,3,2,2$. Substituting $x=x_*+2^e t$ and dividing the output difference by two leaves an odd linear term and even higher terms. Row 7 is unpaired at the end. Thus the bit count is $4+10N-2$ and the choice count $2^{4N-1}$. At 11 the initial, phase-2 and phase-6 block counts are $1,N,N-1$; at 13 there are $2N$ binary blocks. The free outputs permit infinite local extensions at the stated precision. The last dyadic choices differ in the first odd-coordinate bit; fibers above an occupied penultimate precision have sizes $1,2,2$ at the three primes, all proper. A smaller period would generate the forbidden shift by one penultimate unit in some projection. This proves least modulus for the residue predicate (not for an archimedean cutoff).

[EXACT COMPUTATION] With $P=2^{10}11^2 13^2$, $Q_N=4P^N$, $H_N=512^N/4$, $H_N/Q_N=40898^{-N}/16$. At depths 1–3 the independently built local lists give totals 128, 65536, 33554432; first two minima 121229 and 24292165005. The first returns to 5 modulo 16; the second fails strict units at 11. Extending by a dyadic pair keeps two of four lifts. Strict endpoint units instead leave seven extra 11-lifts and twelve 13-lifts, hence $84H_N$ classes at **least** modulus $143Q_N$. This is not the extra-pair endpoint.

[PROVED — PAPER] B:74–129. Monicity under $U\mapsto U(U+rC)$ proves that $C\mapsto qC^2$ gives the least coefficient denominator, not the least legality period. Above $\max(2a_0,\max q_i)$, all positive row inputs increase. Dividing the logarithmic recurrence by successive powers of two leaves a convergent correction between zero and $\max r_i/b$ and a periodic denominator contribution $\log C/(D-1)$, $D=2^L$. Positivity follows from $C^{1/(D-1)}\le\max q_i<b$. At return $m$ the remaining correction is at most $\max r_i/b_m$ after rescaling. Thus $\log b_m=\lambda D^m+O(1)$ with **start-dependent** $\lambda>0$. Every forward restart passes every depth, not only $N-m$. Strict increase gives distinct integers without any global inverse theorem; shrinking $\kappa$ below $\log P$ gives distinct residues for the first word. The number in the window is $\log N/(L\log2)+O_{b,\kappa}(1)$. A strict liminf deficit for one fixed positive $\kappa$ suffices, not an equality or the same estimate on moving words. A nonminimal sampling period counts only that subsequence.

[PROVED — PAPER] Index 5: $x\equiv3\bmod4$ is restored by odd $y$; $3\mid y$ requires $x\equiv0,2\bmod3$ and propagates to the return. At 43 the two inputs are $\pm6$; at 13 the first input is 9, inter-division inputs $\pm2$, and the final $y$ must be nonzero. The simple branches surject, and every final restriction is proper. Hence $Q_N^{(5)}=4\cdot3\cdot13^{N+1}43^N=156\cdot559^N$, $H_N^{(5)}=2\cdot12\cdot2^{N-1}2^N=12\cdot4^N$. The raw scale triples but legality does not consume a 3-digit each turn.

[EXACT COMPUTATION] All six coefficient denominators and gap conditions agree. Direct local tests and actual least-odd replays of every index-5 class at depths 1–3 give 48, 192, 768 classes. No infinite integer is inferred.

### Theorem 1

[PROVED — PAPER] B:133–170. Completing at $M$ gives the stated geometric kernel since $|I|\le M$. For $a=0$ the zero mode is separate, and a reduced conductor $d>1$ has no zero grid point. For $a\ne0$, extend to the full grid for each $d$, **including 1**. All but one nearest point cost $O((d/M)\log(2M))$ by ordering distances (a tied second point is harmless). Multiplication by $d$ permutes the nonzero residues modulo $R$. With $u=Rd/M<1$, the nearest squared sum is at most $4u^2\le4u$. For $u\ge1$, it is at most $2\lfloor u\rfloor+2u^2/\lfloor u\rfloor\le6u$. The harmonic part has norm $\ll\sqrt R(d/M)\log(2M)$, dominated at the square-root scale. Triangle inequality over conductors uses exactly
\[
 \sum_{d\mid p^k}d^{-\delta}(d/M)^{1/2}
 =M^{-\delta}\sum_{i=0}^k p^{-i(1/2-\delta)}.
\]
The strict upper endpoint $\delta<1/2$ matters. Parseval gives $\sqrt{RJ}$ for the second indicator; inversion divides by $R$. The zero-mode error fits since $J/R\le\sqrt J$. Empty $T$ is trivial; the normalized first law presumes $H>0$.

[PROVED — PAPER] B:172–191; track-B:210–254. In the inherited 13-input, reflection negates the first derivative and leaves the second unchanged. At a last difference, the preceding normalized derivatives acquire opposite relative increments; their difference has a nonzero factor $2\kappa_s$ modulo 13. Conditioning on the first letter handles an empty preceding history. With common suffix length $l$, agreement costs $O(2^{-l})$ and collision $O(2^{-\max(0,m-l-2)})$, giving $O((m+1)2^{-m})$. Pairing digits gives differences $7,3$ with first derivative 12, hence $7\cdot12/3=2\bmod13$. Hölder handles carries and translated laws. With $k=3m+O(1)$ this gives $(B_{33}/4)^{m/2}$ in the 66th power up to polynomial cost. Truncation to a complete prefix covers smaller conductors.

[EXACT COMPUTATION] The relative derivative digits are 7 and 11. Binomial orthogonality gives $B_{33}=562385637059379684769356452933629117185/2^{128}$. With $\alpha=\log_{13}2$, $\delta=\log(4/B_{33})/(396\log13)$, positive rational atanh sums with geometric remainders give
\[
 \alpha-3\delta/4<269586/10^6<269602/10^6<(\alpha-\delta)/(1-\delta).
\]
[PROVED — PAPER] Indeed balancing $X^{-\rho(1-\beta)}$ and $X^{-\delta+\rho\beta/2}$ sets $\rho=\delta/(1-\beta/2)$; $\beta=2/5$ yields the stated gain. For $\kappa\le2\log13$ both depths fit, allowing bounded rounding. The comparison is against the **same input** solo transfer; the retained exponent is positive.

### Theorems 2 and 3

[PROVED — PAPER] B:195–227. A restricted integral series with affine unit reduction has an inverse by contraction after isolating its linear part. Normalizing a composition at zero cancels the constant and linear scaling of an older map. Every nonlinear term costs another $p^t$ for an inner suffix of precision $t$, proving (9) in coefficient norm. Finitely many bounded words and diagonal extraction of arbitrarily long common inner suffixes therefore give compact closure. In the infinite case, for each suffix $J$ extract an older limit $K$. On $|z|_p\le p^t$, $K(J(0))+K'(J(0))J'(0)z$ lies in the unit disk. Composing $K^{-1}$ there with the polynomial undoing $J$ gives the inverse on the original disk. These extensions agree coefficientwise by uniqueness there; unbounded $t$ gives an entire series. This argument would fail with merely local analytic forward maps.

[PROVED — PAPER] B:231–245. A translation period gives shrinking periods $p^jA$, hence zero derivative, impossible in characteristic zero. The slope map is injective. Expanding at the fixed point of any nontranslation yields a nonzero degree forcing its slope to be torsion. The principal unit subgroups $1+p\mathbb Z_p$ (odd) and $1+4\mathbb Z_2$ are torsion-free by the binomial valuation formula. Thus at most $p-1$, respectively 2, symmetries exist. More disjoint words than this cannot all have proportional derivatives: integration would give distinct affine symmetries of the **same** entire forward composition. No random choice of guard has yet been conditioned on.

[PROVED — PAPER] A nonzero ratio derivative cannot vanish on the infinite continuation attractor. Near a nonzero derivative the divided difference, including the diagonal, has fixed valuation $b$. Unit-series inversion and divided differences are continuous in coefficient norm; an error strictly smaller than $p^{-b}$ preserves it. Finite subcover of histories times schedules bounds both $b$ and continuation length. Padding shrinks the ball. Choose the guard longer than that bound on $b$, **after** obtaining the uniform bound; (9) then handles even different older histories. Normalization leaves only a unit constant, and the common suffix cancels in the derivative ratio and scales argument distance. This proves (10) without a circular guard choice.

[PROVED — PAPER] B:249–269. The last differing successful slot has common suffix precision at most $w/2$, so a collision restricts the independent middle point to depth at least $w/2-O(1)$. A ball of depth $a$ fixes at least $\lfloor a/E\rfloor$ complete letters. Convexity permits coupling two independent conditional histories under the same reveal; averaging $2^{-\#\mathrm{successes}}$ is exponentially small. This proves (11). Taylor's residual has valuation $\ge u+2v\ge n'$. For delayed splits the shifted boundaries telescope: initial $d_1$ fixed digits plus widths $e_i-d_i+d_{i+1}$ sum to $w$, with $1\le\text{width}\le2E-1$. Earlier letters are recovered at the preceding boundary; the added next digits are common conditional on the current letter. A pair attaining the minimum valuation gives a unit difference after shifting. Hence every nontrivial digit character has a uniform strict contraction over the finitely many possible digit laws. Conditioning on all lower digits fixes carries, not the next choices. Orthogonality gives (12), including the skipped-digit factor. Jensen followed by Cauchy–Schwarz costs at most $p^E$ more for the lifted frequency. Taking a sufficiently high fixed moment beats the collision constant.

[PROVED — PAPER] B:273–298. Subtraction of constants and division by the exact precision gives (14). Modulo each $p^l$ the compact normalized histories and unit multipliers have finite images; their additive span is finite even for unbounded chain length. If a limit vanished, diagonalize inverse maps and coefficients, padding by zeroes. The $K$ condition leaves a finite nonzero coefficient. For fixed $i$, multiply by $p^{t_i}$ **before** changing to $z=J_i(y)$: the older tail then has integral normalized coefficients in $z$. Extract its limit and apply the identity principle on the fixed image ball. Every nonconstant coefficient of $P_i$ would have norm at most one. Smallness on a ball alone would not prove this.

[PROVED — PAPER] For $r_f=\|f\|$, the branch derivative gives $r_f\ge p^e$. A normalized constant reduction excludes integral zeros; linear reduction gives injectivity by unit divided differences. Two distinct inverse images of zero rule out both. After dropping the constant of $P$, normalize $P(f)$ by the maximum $|c_l|_p r_f^l$. The highest maximizing $l$ supplies a unique highest reduced degree, at least two. Multiplication by $p^e$ and addition of a linear term therefore create a nonlinear term after the first nonzero coefficient and subsequently increase its norm by at least $r_f^2/p^e\ge p$. Contradiction. For endpoint pairs either the terminal coefficient is a unit or the older unit leaves an affine-unit reduction, even at arbitrary gap. There is no assertion for arbitrarily long unconstrained resonant chains.

[PROVED — PAPER] B:300–319. For a compact family without constants, each phase derivative has some nonzero Taylor coefficient of order $d$ at each center. The corresponding divided difference has valuation $c$ on a product neighborhood, including repeated nodes. A finite cover suffices. For $d>0$, $d+1$ points in distinct depth-$a$ balls with $a=\lfloor(l-c-1)/d\rfloor$ would make every interpolation summand have valuation $\ge l-d(a-1)>c$; $d=0$ is immediate. The ball mass bound gives exponentially small exceptional probability. At prefix precision $s\ge R/2$ within $O(E)$ of half, the quadratic error vanishes and outside this exception the residual conductor exponent is $\ge R/4-O(E)$. An extra integral affine-reduction output isometry goes **outside** every guard. Estimate (9) still applies; no entire inverse for that extra map is required. This proves the uniform use of (8), not uniformity for arbitrary set-theoretic permutations.

[PROVED — PAPER] In (15), for frequency indices $h,k$ at the two stated moduli, the effective exponents are $l-v_p(h)$ and $l-v_p(k)$ for nonzero indices. Large $R$ uses (13) and the product of interval Fourier norms. At small $R$ both indices are multiples of $p^{\lfloor l/2\rfloor}$; summing $1/|h|$ over nonzero such signed representatives gains this inverse factor, with an analogous estimate on the other axis. The zero pair alone gives the displayed volume. This is absolute error, not relative control of a very small box.

[EXACT COMPUTATION] An independent alternating example uses $f_s(z)=z(z-s)/(3s^2)$ for $s=1,3$. On the two balls $z=0, s\bmod 3s$ the scaled equations are $3t^2\pm t$. The code checks inverse distances, delayed splits and 26 nonzero initial coefficient patterns through five polynomial strips. These are stress tests, not proofs of uniform decay.

### Theorems 4 and 5

[EXACT COMPUTATION] B:349–373. Ordered two-sum energies are $6/16$ and $36/256$ for the indicated binary sets and $\{1,3,6,8\}\bmod11$. The $7N$ binary and $N-1$ four-way splits give $(3/4)^{9N-2}/H$. The projection ratios per missing turn are $1/64,8/121,4/169$, and $(121/8)^{31}>(4/3)^{288}$.

[PROVED — PAPER] In each binary digit the difference is a unit at modulus at least four, so the three sums have multiplicities $1,2,1$. Conditional offsets and carries can differ across all four samples; Fourier Hölder bounds the match probability by the geometric mean, not by assuming identical conditional laws. CRT and orthogonality give (18). The Fejér diagonal contributes $B/H$. Projection uniformity gives discarded energy at prime $p$ equal to $(Q/H)r_p^{N-u}$, not a product of the three losses. Union bound with $u=\lfloor N/32\rfloor$ and the strict power comparison leaves at least $B/(2H)$ eventually, excluding zero. Centering gives $|D_I|\ge X/2$. Interpolating $\sum |z|\ge(\sum |z|^2)^{3/2}/(\sum |z|^4)^{1/2}$ and using $B\ge Q/(8X)$ yields the factor $1/(2\cdot16^{3/2})=1/128$ in (17). No signed lower bound follows. For B:382 the conductor cutoff removes at most $\tau(Q)D$ modes; bounding the rest by decay in the same second-moment argument gives $D^\delta/(32A)$ as claimed.

[PROVED — PAPER] B:388–410. For $N\ge1$ the linked windows cover exactly turns $0,\ldots,N+m-1$; equality of the trajectories on overlaps is deterministic. Consequently the conditional CRT fraction is the ratio of depth densities $40898^{-m}$. Positivity and monotonicity reduce the window to its final upper endpoint. The row errors $\log T_i(x)-2\log x$ are uniformly bounded above the cutoff; division by $D^m$ sums a bounded geometric series. This proves (20), including uniformity in $m$ when the inverse stays above cutoff. Otherwise the count is empty. The one-orbit contribution is $\log_D N-m+O(1)$ only in the diverging regime $N/D^m\to\infty$.


## O · Chronology, forced primes and adaptive square tails

### Why the inventory works, and where it fails uniformly

[PROVED — PAPER] O:18–47. At a fresh positive step $g_i a_{i+1}<2a_i$; multiplying gives $G<2^m a_0/a_m$ for $m>0$ only. For denominator and choice orders $e,f$, unequal orders leave $t=\max(e,f)$ after cancellation: if $e=0<f$, even a nonunit numerator cannot change the zero order of the difference. A tie leaves $t\le e$ and costs $2e-t\ge2(e-t)_+$. Thus selecting the last source supplying at least the final exponent works: if the exponent ever fell below that level from its assigned cut onward, no subsequent source could restore it. Assigning whole powers gives pairwise coprimality and $d_j\mid\gcd(b_j,\ldots,b_m)$. The product of the complementary source factors equals $G$ by telescoping. Summing twice the positive drops up to the first minimum for each prime proves $(b_u/C)^2\mid\prod_{u\le i<v}g_i$ simultaneously, even for different minimizing times.

[PROVED — PAPER] O:6,41. From $n_0\ge5$, $n_{i+1}>n_i(n_i-2)/2>n_i^2/4$, hence $\log n_i\ge\log4+2^i\log(n_0/4)$. An empty contribution implies $n_i\le G$. The number of exceptions is therefore at most $1+\max(0,\log_2((m\log2+\log a_0)/\log(n_0/4)))$ for $m\ge1$, sufficient for a fixed start. **Counterexample to uniformity:** for each $m$, sum the reciprocals of $9,9^2,9^4,\ldots,9^{2^m}$. After a digit $n$ the tail is at most $1/(n^2-1)<2/(n(n-2))$, so the displayed distinct odd choices are greedy. After $m$ positive steps just one reciprocal remains and its denominator is a pure power of 3. Even fixing $n_0=9$ does not suffice for an absolute error term. This is not a counterexample on one infinite path.

[PROVED — PAPER] O:51–68. The maximum denominator exponent is bounded by the maximum source exponent. For every repeated base, total minus maximum is positive and at most its order in $G$. Discard one maximizing owner for each small or repeated base; ties do not require discarding every owner. The product lost outside these indices divides $G$. A unique prime power enters in full and cannot tie thereafter. For $Y=m/(\log m)^2$, the bound is at most
\[
 \frac{m}{(\log m)^2}+\frac{m\log2+\log a_0}{\log m-2\log\log m}
 =(\log2+o(1))m/\log m.
\]
Take $m=\lceil2N(\log(2N))^\beta\rceil+1$ so source $i+1$ and the last requested choice are included. For $N\le i<2N$ the exceptional count is at most $(2\log2+o(1))N/(\log N)^{1-\beta}$; the relative loss is at most $(m\log2+\log a_0)/(2^N\log(n_0/4))$. Dyadic summation, bounding an incomplete last block by its full block and all indices below $\sqrt X$ by $\sqrt X$, gives density one. This argument gives no endpoint $\beta=1$. Even a single good set for all fixed $\beta<1$ follows by using a horizon $i\log i/\log\log i$ for large $i$, whose exceptional proportion is $O(1/\log\log i)$. Nothing implies permanent survival.

[PROVED — PAPER] O:74–79. Substitute $b=An-gB$ and $bn=g(Bn'-hC)$; this yields the first identity and $b(b+gB)=Ag(Bn'-hC)$. Completing the square proves the second, including a possibly zero discriminant. This is a necessity, not a way to choose a landing independently.

### Index 5 and stronger delays

[EXACT COMPUTATION] O:83–108. The two discriminants are $-16104,-6263$. The roots of $-3$ at 43 and 13 are $\{13,30\}$ and $\{6,7\}$. Full-field iteration, with $P=b(b+43)(b(b+43)+2028)$ and $Q=26^2\cdot129$, gives successive sizes through the singleton zero:
  
| Prime | Image sizes |
|---|---|
| [EXACT COMPUTATION] 5 | 5, 2, 1 |
| [EXACT COMPUTATION] 11 | 11, 5, 3, 2, 1 |
| [EXACT COMPUTATION] 29 | 29, 11, 6, 5, 4, 3, 2, 1 |
| [EXACT COMPUTATION] 41 | 41, 16, 12, 9, 6, 5, 4, 3, 2, 1 |

[PROVED — PAPER] The denominators of the return map are units in all four fields, so this applies even to the worst legal residue. At 3 the first turn puts $b$ in $3\mathbb Z$; in coordinate $z=b/3$ the reduction is $z(z+1)$, giving zero within two more turns. Since $P(b)-Qb=b^2(b^2+86b+3877)$, the divided coordinate has integral coefficients and quadratic coefficient $3877/(26^2\cdot43)$, a 3-unit. The other four quadratic coefficients are units as well.

[PROVED — PAPER] O:110–118. For a positive point of order $e\ge1$, the first displacement has order $2e>e$, stabilizing $e$. Every iterate is $\mathrm{id}+E$ with $E\in z^2\mathbb Z_p[z]$. If $d=v_p(E(z))\ge2$, expanding repeatedly modulo $p^{d+2}$ kills quadratic errors since $2d\ge d+2$ and kills the second derivative-product iteration since $p\mid E'(z)$. The correction $\binom p2 E'(z)E(z)$ vanishes at this precision even for $p=3$. The term $pE(z)$ has order exactly $d+1$; a prime-to-$p$ multiplier preserves $d$. This proves $2e+v_p(r)$, not the same formula in the unscaled 3-coordinate.

[EXACT COMPUTATION] O:120–125. $H=588555$, $H^2=346396988025$. Comparing $26\cdot2^\ell$ strictly against $H^2$ or $H^2(H/3)$ gives first possible exponents 34 and 52. The clock tests include positive orders 1–3 and multipliers through $2p^2$ at every prime.

[PROVED — PAPER] **Stronger audit bound.** Use the **first** cut at which all five bases have been encountered collectively. Its head must contain a newly encountered base, hence is at least 3. All fees and denominators are odd, so $a_{i+1}\equiv a_i-1\bmod2$; from 26 the landing is even at even distance. Thus it is at least 6 for even $\ell$, 3 for odd $\ell$. At 35, $26\cdot2^{35}=893353197568<3H^2=1039190964075$; doubling excludes 36 too. For a simultaneous landing, $H/3=196185$ is odd and divides the head; at 52 the head is at least $2H/3$, and $26\cdot2^{52}=117093590311632896<135915786191369250=2H^3/3$. Hence **at least 37 and 53 edges**, respectively. These are lower bounds, not claims of attainability; the argument does not require the continuation to remain periodic.

[PROVED — PAPER] O:129–131. For $L=P-QX$, set $(p,x,z)=(13,113,13),(43,123,1)$. Given $zp^k\mid L(x)$, divide the Taylor congruence by $zp^k$. The quadratic remainder vanishes modulo $p$ because $k\ge2$ and $v_p(z)\le1$. The digit coefficient is $L'(x)/z$, not necessarily $L'(x)$ itself. The extra 13 in the fixed congruence offsets the second 13 in $Q$; the actual two-step map loses at most one digit per prime by its factorization. Thus $K+1$ initial digits leave two before the last turn and one after. The odd and 3 conditions persist, and reduced outputs certify exactly the claimed fees.

[EXACT COMPUTATION] The derivative units are 7 and 41. CRT gives 798826915100096307 and 2124490080715827776682046299 at depths 5 and 9; the first gives six turns and then 23 at fee one. Modular replay with sufficient remaining precision also passes depth 32. The two O:141–144 odd cascades terminate in 13 and 9 subtractions. On the two O:168–171 square traces the 20-step debt sequences agree, including complete loss at step 13 and regeneration at 14 for the first.

[PROVED — PAPER] O:156–162, 206–218. At a positive 3-tie, cancel $3^E$ first and inspect $au^2-B$; away from a tie the larger pole survives. After an overbid the unit is $-1$ modulo 3, lower hits have no effect and two equal hits can erase it. For the shadows $h_j\equiv1\bmod mB$, and pairwise coprimality follows from the product recurrence. In $U^2\delta$ the numerator before division by $B$ is $tU^2-\sum_j(U/h_j)^2$, divisible by $mB$; at any prime of $h_j$ just its own negative term survives. The old reduced denominators are coprime to $U$ by construction. Thus the new common-cut denominators are exactly multiplied by $U^2$, preserving fees but not literal heads. Deterministic generation from length and fixed seed is no complexity lower bound.

### Adaptive construction

[PROVED — PAPER] O:179–192. The anchors are coprime 3-units. The last residue exists by lifting from 1 with derivative $4r$ a unit. For each squarefree divisor of $M$, the requested progression of $u$ divisible by that divisor is one class by CRT. The open interval has length $M/((i+2)3^e)$; after the $3^{2e}$ progression, inclusion-exclusion costs at most $2^{w+1}$ in endpoint error. Since $\varphi(M)/M\ge2^{-w}$, positivity follows from $M>2\cdot4^w(i+2)3^{3e}$. There are only six primes below 17, so $4^w\le4^6\sqrt M$. At $i=1$, $2^{64}>2\cdot4^6\cdot3\cdot27$; subsequent right-side ratios are at most $27\cdot4/3=36<2^{32}$. Also $u>M/(2\cdot3^e)>2^{64}$ by the same growth comparison. This closes the induction $M_{i-1}\ge2^{64(i+1)}$ before choosing the next root.

[PROVED — PAPER] The anchor pair clears $4x^3$ by powers $448>386$; for the next pair $2^{256}>16(2^{224}+1)$ suffices. Later $M_i^2/x_i^3>M_{i-1}/3^{2e}>16$. Consequently every $y^2>4x^3$ and later reciprocal squares shrink at least geometrically, leaving after $x$ a tail $<1/(2x^3)$ inside its strict greedy cell. Non-three bases occur in exactly one root and survive with full denominator exponent. The congruence $2r^2+1=0$ gives $1+1+r^{-2}=0\bmod3^{2j}$; one or two remaining terms are nonzero modulo 3. Hence the denominator at a complete cut is exactly $M_{3j}^2$, and the rational truncation debt is $0\to2j\to2j\to0$. There is no 3-adic inference about the infinite real sum.

[EXACT COMPUTATION] The largest-admissible rule through three blocks gives debt levels $0,0,0,2,2,0,4,4,0,6,6,0$; all greedy inequalities and complete-cut denominators pass.

[PROVED — PAPER] O:196–200. With $M=M_{3j}$, $x=x_{3j+1}<M$, the interval forces $x/M\to1$, not merely comparability. Then $M^2(X-S_j)>1$ and the tail beyond $(M/x)^2$ is $O(M^2/x^3)=o(1)$. A rational $X=A/B$ would put every value in $B^{-1}\mathbb Z$, impossible strictly between 1 and $1+1/B$. The construction is a valid irrational example, not a rational counterexample.


## T · What reciprocity does and does not buy

### No circularity in the forward obstruction

[PROVED — PAPER] T:22–46. The incidence, heights, cofactors and normalized target are input data, not tests on the desired error. In particular $a=B^2x$ must be integral locally, not globally, and a pin must have a nonzero square there. For a pair the target is integral at its prime. If loss is below $2h_p$, multiply the error by $p^{2h_p}$ and reduce modulo $p$. At a pair the ratio of the two units squares to $-1$, so its character is $(-1)^{(p-1)/4}=\chi_p(2)$, also the character of their product. At a pin the unit square root of $a$ is $\pm(B/p^{h_p})/U_{pi}$ modulo $p$; both choices have the same character. These force $s_p=+1$. The contrapositive gives full loss; reversing it is invalid.

[PROVED — PAPER] T:48–58. Each unordered row pair contributes
\[
 (\chi_p(q)\chi_q(p))^{h_ph_q|I_p\cap I_q|}=1.
\]
This is true for even, unequal or repeated heights; weighting only one direction would fail. Pin normalization contributes one further paired factor to exponent $h_ph_q$ regardless of incidence. Only the stated boundary factors remain. A negative product therefore forces an odd-height full loss. Distinct negative groups multiply their guarantees only for disjoint prime sets and the **same error**; unrelated truncations cannot pool their denominators.

[PROVED — PAPER] T:62–75. The simplified pin sign is $\eta_p(p^{2h_p}x)\chi_p(U_{pi})$ since the two normalization characters square away. In a forward deletion an intact pin is unaffected by integral terms. Removing one member of a pair changes the normalized target to $-U_{pi}^{-2}$ modulo $p$, a nonzero square with quartic sign $\chi_p(2)\chi_p(U_{pi})$. Multiplying by the remaining unit character restores exactly the old pair sign. In reverse this is the pin-to-pair transition **when the actual deleted term is restored**, not when an arbitrary site is added. Products over survivors give (T); only last-site groups can flip it. The one-pair example on arbitrarily separated sites refutes any count of negative cuts as independent losses.

[EXACT COMPUTATION] The independent checker recomputes signs and reduced errors from scratch at every cut of 8,748 mixed systems, varying four heights from 1 to 3, with two pins and two overlapping pairs. Of these 4,448 start negative. The five short-path losses in T:124 all occur. At roots 65 and 13 the two signs are positive but the error denominator is 13. At $7,14,21$ the sum is $1/36$, refuting a two-site argument applied after dropping a third site.

### Inverse spectrum: last-edge attack

[PROVED — PAPER] T:79–108. With all pins cleared and $C_0=-1$, necessity follows because the remaining rows all have height one and their full losses are 2. For sufficiency order the line graph from the leaves of a rooted spanning tree toward a designated loss-2 edge. Every other edge has a later neighbor. A pin closes when its site's last label is assigned, and an earlier edge closes when its last adjacent label is assigned. This is triangular, not an assumption of simultaneous solvability.

[PROVED — PAPER] For a pin $p^h\parallel d_i$, clearing by $B^2$ and reducing modulo $p^{2h}$ yields $A G_i^2=(B/d_i)^2$. Lift either square root of $A$ and divide by the previous labels, all units. At an earlier edge $q$, the two cofactor squares sum to $u^2z^2+v^2$: simplicity ensures the closing neighbor $z$ enters exactly once, not on both sides. The two roots modulo $q$ lift simply. Use a lifted root for loss 0, add $q$ for loss 1 (derivative a unit), or use a nonroot unit for loss 2; even at 5 two units remain. No later nonneighbor changes those tests.

[PROVED — PAPER] **The proposed contradiction at the final edge fails.** It may close pins at both ends and several adjacent edges at once. These prescriptions are at distinct prime powers, none sharing factors with $8L$ because labels were chosen prime to $L$ and pins are odd with $(B,L)=1$. First merge the compatible classes modulo 8 and $L$ modulo their **lcm**; do not assume those two moduli coprime. All requirements give one reduced class. Both endpoint cofactors divide out the new label and are fixed before its choice. Dirichlet therefore permits the final prime above the sum of their squares, all previous labels and any imposed lower bound. Its own loss is then exactly 2. For a single edge there are no earlier-edge tests and the same argument applies. The construction works for either sign when a 2 is requested; only the negative sign gives the exclusion. No real-size upper bound can be added by this argument.

[EXACT COMPUTATION] Independent adversarial instance: sites with pin factors $25,13,17$, first label 41, last label $p$, $B=25\cdot13\cdot17$, $x=t^2/B^2$ where $41t\equiv221\bmod625$ and $t\equiv1\bmod169,289$. Set $L=12$, $p\equiv1\bmod12$, $p\equiv5\bmod8$. Both last pins close simultaneously. For earlier losses 0, 1, 2 the checker finds primes **3270906949, 36431992309, 13253225893**, respectively. Each exceeds $(13\cdot41)^2+17^2=284378$, has last loss 2, clears all pins and gives exactly $41^{\ell}p^2$ as reduced error denominator. This exercises a noncoprime auxiliary/8 merge as well as mixed pin heights.

### Subsystems, known results and transfer

[PROVED — PAPER] T:110–120. At $4/25$, the initial pin has $\eta_5(4)=-1$, all class-1 edges contribute $+1$. Joint cancellation is impossible. For any omitted constraint use its edge as the designated 2 and set every other loss to zero. The edge stays in the word; it is its **test**, not the prime, that is omitted. The resulting error denominator is exactly its square. Choosing $m-1\equiv3/25\bmod L$ after fixing $L$ prime to 5 and taking all labels 1 modulo $L$ gives $1/25+(m-1)\equiv4/25\bmod L$. There is no one fixed $m$ asserted for all $L$. On the disconnected example the $q,q$ contribution is integral at both 5 and $p$; deleting it leaves the negative first component unable to clear both rows. Thus $(0,2)$ fails even though the global sign alone permits it.

[PROVED — PAPER] **Duplication boundary.** Cross-term cancellation is precisely quadratic reciprocity with the supplementary law for 2. The adjustable symmetric signs in T:110 fall under [Dummit, Dummit and Kisilevsky, Theorem 1](https://arxiv.org/pdf/1512.06480); an adjacent-symbol flip is an ordinary two-vertex incidence vector, and paths generate the even subspace. The fixed pin and mod-8 prescriptions use the same CRT/progression technique. These facts are not evidence for a new reciprocity law. The extra conclusion here is about prescribed valuations modulo varying **prime squares**, not merely symbols. [Martin and Shi](https://arxiv.org/abs/2107.05076) start with a fixed finite multiset of allowable denominators. [Colliot-Thélène and Xu](https://arxiv.org/abs/0712.1957) address integral points with a local-global obstruction on schemes. T builds neither a common adelic point nor a Brauer class on a fixed model; different omissions give different integer witnesses. The archived [polynomial probe note](../../../../math-sprint-20261215/sync-erdos282-square-greedy-notes/updates/2026-12-22/squareclass-gap-and-probe-obstructions/polynomial-probe-obstruction.md) already uses the two-cofactor divisibility, not an inverse classification of the error exponents.

[OPEN] I found no identification of the **combined** pinned loss-spectrum theorem with the results compared above. This is a scoped comparison, not a global priority certificate. The argument's dependence on classical tools does not by itself make the inverse conclusion redundant.

[PROVED — PAPER] T:131–152. At a prime dividing the escaping multiplier $u$, the shift numerator survives precisely under the coprimality hypotheses; at an old denominator prime the old numerator survives. In the square example the three congruences kill the 13, $p$ and $q$ rows in the **difference**, leaving $u^2$ as its exact denominator. The pin's normalized numerator is 1. Therefore $\chi_q(u)=\chi_p(2)\chi_q(2)$, negative for the given opposite classes, **not** for every split pair. On the odd side $u=1+30M$ gives $(u^2-1)/(15M)=2(u+1)$ prime to $u$. Neither move preserves the original rational boundary.

[EXACT COMPUTATION] For $p=677,q=136696793$ the three stated shifts $j=0,1,3$ are terminal greedy words with $\chi_q(u)=-1$ and denominator $1521u^2$. At $j=2$, $3\mid u$ and the latter denominator equality fails even though the character still passes. In the positive-sign control $2/41^2=1/29^2+1/1189^2$ both the pin and pair signs in the boundary product are negative; omitting the pin requires keeping 41 in a cofactor.

[PROVED — PAPER] T:156–175. If $k\ge4$ and its predecessor was unused, the positive post-cut error is below $(k-1)^{-2}-k^{-2}<k^{-2}$. Its reduced denominator then exceeds $k^2$. A leak supported entirely on the last site's incident edges divides $k^2$ in the clean model, impossible for that positive error. Even a single leak elsewhere cannot suffice when $k$ is largest. If the predecessor was deleted, this particular proof is unavailable. Unrestricted progressions do not enforce the real greedy cells or their order.

[EXACT COMPUTATION] Starting at $2/289$ gives $13,32,194,2856$ and $r=12143/207523155280896$; $13^2r=12\bmod13$, $17^2r=6\bmod17$, with $\eta_{13}(12)=-1$ and $\chi_{17}(6)=-1$. Through step 24, the multiples of 13 occur at step 1 only and those of 17 at steps 4 and 22. These are finite observations, not exclusions of returns.

[PROVED — PAPER] With no later multiple the corresponding pole cannot occur; a unique multiple would have exact exponent one because its pole cannot cancel. At 17 this would force $6u^2=1\bmod17$, impossible. At 13 the single-occurrence branch is possible locally but supplies the negative quartic sign. For any eligible component selection away from the residual denominator, zero error forces all row signs positive, so moving that pin factor to the other side gives exactly T:(3), retaining **every** remaining cofactor. The missing steps are control of repeat visits and escapes through other factors, lower tiers or three-site collisions. Odd Greedy has first powers and fee dynamics, not these inverse squares.

## Round 3 decision

[OPEN] **Rank by leverage toward #282, not general mathematical breadth: O, A, B, T.** For Odd: O first for unrestricted high paths, B first only for a specified periodic survivor. For Square: A first for quantitative exclusion, O next for testing constructions, T third as a necessary-condition filter. B has the broadest analytic theorem here but the most explicit mismatch between a power bound and a logarithmic target. A and T have no demonstrated Odd transfer; B has no demonstrated Square transfer.

1. **[OPEN] Odd priority — couple inventory to future heads.** Seek an upper bound on how long the actual forced numerators can avoid the large isolated factors, or a lower bound on the erasures required by a high corridor that exceeds the telescoping budget. Test against both the high terminating cascades and an index-5 segment of arbitrary finite length. Reject any criterion met merely by collecting unused primes forever.
2. **[OPEN] Square priority — share arithmetic across the join.** Require one relation using the actual incoming numerator and clearer on both sides of a nonterminal cut. A first falsification test is whether it excludes the explicit lifted attachment for unbounded length, not whether it improves F again. A second is whether the surviving threshold can compete with the prefix exponent while respecting the dense cap-one family.
3. **[OPEN] Periodic side project — retain phases or use arithmetic.** Target one low cycle and one fixed center with a signed estimate below the one-orbit threshold or a direct exclusion of the diagonal integer. Stop if the proof takes termwise absolute values on the central band or treats forward windows as independent. A further small reduction of the solo power is not this objective.
4. **[OPEN] Archive T; no standalone xhigh extension.** Reopen only with a mechanism bounding shared cofactor residues or repeated prime-power visits on a fixed greedy suffix. A successful proposal must survive the pinned last edge, moving-seed shadows and the third-site counterexample. More free labels or a higher-character analogue without a size or return constraint does not address the failure.

## Reproduction and scope

[EXACT COMPUTATION] Run from the lab root, with assertions enabled:

~~~sh
python3 -B theory-exploration/round2/r2-redteam/verify_r2_redteam.py
~~~

[EXACT COMPUTATION] The standalone verifier reconstructs the rows and exact dual certificates, checks 9,607 Gaussian lifts and 9,401 increasing greedy triples, enumerates local fibers and rational bounds, tests the index-5 lifts and adaptive truncations, and recomputes signs and reduced denominators. It uses standard-library integer and rational arithmetic only, has no project imports, and does not read track code or write data. The run completed with exit status **0**. Nodes and leaves describe this certificate search, not invariants of the feasible set.

[PROVED — PAPER] Infinite statements above rely on the displayed arguments, not extrapolation from finite tests. Earlier row theorems are inputs to the menu audit; no claim of re-formalizing them, reproducing every ancillary regression in four other scripts or proving external priority is made.

