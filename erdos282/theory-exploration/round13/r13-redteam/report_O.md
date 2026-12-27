SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R13-RT-O · Task 082 · Independent hostile audit

**Overall: FIXABLE as written; the principal theorems and guarded 64-bit exclusion STAND.** No BROKEN principal claim or required mathematical DOWNGRADE found. Two local corrections: specify a **maximal** common run at report line 117; narrow the singular-reduction comment at verifier line 237. In particular, **zero of the 62 period-four examples** in the supplied transcript test transport on a noncritical cycle. This is a coverage defect, not a counterexample to the theorem with its exceptional set. I separately tested transport at 157. Neither B nor F is resolved. Unconditional uses of ES: **zero**.

Line references R and V are one-based in the two audited r13-O files, not this report. SHA-256 at intake:

- R, report.md: 5e2a285c18420bd109a6047677dc061e4731e5f75be654f084c526d1c706b4e7
- V, verify_r13_o.py: dce5ba1be5be3d754f91c4600fca16fa43bfaaf501838a8fabcdb3460eb7c7b8

I used the cited chart/scan, D1 and D3–4 passages of R12-O, O12 and its moduli in R12-F, and C1–2 in R11-O. No other red-team document was consulted. The proof checks below are independent of the numerical tests. STAND means valid at the stated scope, FIXABLE a localized correction, DOWNGRADE a necessary weakening of evidence or conclusion, BROKEN a failed claim without such a repair.

## 1. Reconstruction and capture (Probe 1)

**R24–50.** A skipped odd label is below the then threshold; the increasing used labels just before a fresh skip are below it as well. Infinitely many skips follow since an eventual consecutive tail would diverge. After restart $x'=x+x^2/(r/a)>x+2>n$ for $x>3$. Multiplying $bn$ by the unit $a\bmod r$ gives $b^2\bmod r$. Telescoping $g_i a_{i+1}<2a_i$ bounds all individual log costs by $O(i+1)$. Thus $H_{i+1}-2H_i=\log(1+r_i/b_i)-\log(a_i g_i)=O(i+1)$; the tail of the normalized series costs $O((i+1)2^{-i})$, and $\log(x_i/2)\ge2^i\log(x_0/2)>0$. Bounded heads bound fees and the errors.

I took O with the prescribed gaps (R11-O 258, R12-O 29). Even if only its heads were specified, the one apparent loophole is an odd fee 3 on $13\to8$: $24<26$. All other larger odd fees violate the gap bound. No allowed fee removes 13, so on an infinite orbit the inputs are 13-units. Propagating the twelve possible phase-4 units through heads 16,11,8 gives phase-7 residues
$7,0,7,11,0,5,6,6,5,0,11,7$ modulo 13. None is $-24=2\bmod13$. Hence that loophole cannot recur or even occur on the specified infinite word. With unit fees every active prime in a label or denominator persists to a forbidden head.

The independent residue search finds at 13 the starts $(4,11),(6,9)$; at 11 the guard $(2,9)$ maps to 6, then starts $(4,5),(1,3,6,8)$. The one nonsimple input 10 at phase 6 gives exit 7 for all eleven lifts mod 121. This kills it at the next block, not merely because it is singular. At 2 the guard is 13 mod 16. The pairs at $R=8,16$ have disks $(1,7),(7,9)$ respectively. Same-disk secants at odd primes lose just the terminal divisor; at 2, $x+y+R$ has order 1 for congruent odds mod 4, and the next numerator is odd. The first guard loses three bits. Counting lifts gives bijections at every output precision (onto odds at 2). An odd terminal output is free in the sense of an odd **prime**: it need not be a unit until another disk or an exit is prescribed. Do not impose a hidden terminal-unit restriction in the minimum search.

**R54–63.** Only R12-O 52–78, specifically its (4), is needed as scanner output. $M_{i+1}=M_i^2$; substituting the congruences into the cleared equation gives divisibility by $M_i^2$. The size divided by $M_i^2$ is below $16/100+1/(10^4D_*^2)+16/(100M_i)<1$ late. A negative rational valuation evolves as $2v-v_p(a_i)$, impossible indefinitely with denominator dividing $D_*$. Removing $D_*$ costs only fixed precision. A nonzero discrepancy at either tested prime loses exactly 10 or 2 digits per lap once close, contradicting precision tending to infinity. Nonzero integers give increments at least $1/256$ in $b/a$ even before positivity. Conversely choose $C\log22>\lambda$: the shifted nonnegative input is negligible even after any fixed stencil divisor. No 13-coordinate was inferred from a finite prefix. At a 13-head a unit can become a nonunit on departure; a nonunit away from a head gains at least one digit entering and loses only one leaving. Restart at phase zero as stated. In U, integrality and unit inputs supply the label divisions, oddness and unit fees. In P these conclusions do not follow.

**R67–93, (3)–(4).** A lap in $x=b/a$ is tangent to the identity with quadratic coefficient $\sum a_i/a_{i+1}=2439/286$. Conversion back divides that coefficient by $a_i$; iteration multiplies it by $s$. The coefficients are integral off S, giving the stated congruence, globally mod $b_i$ in U. Put $B=b_i$, $C=b_{i+8s}=B+B^2q_{i,s}$. Then $C/B=\prod n_t$ by transport and $b_{i+8(s+t)}=C+C^2q_{i+8s,t}$ gives the second identity even without integral labels.

In $y=b/(13a)$ all row coefficients $13a/r$ are 13-integral; the only nonidentity reductions are at 2 and 6 (phase indices). The twelve first-zero times from phase zero are **5,4,5,1,4,2,2,3,3,2,2,4**. Once $h=v_{13}(y)>0$, the factor multiplying $y$ is a unit at every step; $w=1+h$ cannot remain 1. The lap quadratic coefficient $2439/22$ is a unit in every rotation. Thus $v(\delta)=2h$ and the derivative is 1 mod 13.

For any such iterate $G$, let $\delta=G(y)-y$, $l=v(\delta)\ge2$, $z_j=G^j(y)-y$. Then $z_j\equiv j\delta\bmod13^{l+1}$ and
$$
z_{j+1}-z_j=\delta+(G'(y)-1)z_j+O_{13}(13^{2l}).
$$
Here the last term denotes divisibility: $2l\ge l+2$ **including equality at 2**. The substitution error in the linear term has order at least $l+2$ and $\sum_{j=0}^{12}j=78=6\cdot13$. Hence $z_{13}\equiv13\delta\bmod13^{l+2}$. The new iterate still has derivative 1 mod 13; repeat for $13^k$, then a prime-to-13 multiplier preserves order. Subtracting $2(1+e_i+h)$ after adding $1+e_i$ to $2h+v(s)$ proves (4) simultaneously on the late tail. A 169-lap integrality test would miss P. In U one lost digit per shared 13 symbol and then a unit difference gives the exact common length; infinite agreement would force equality of two growing integers.

The two seeds 63081551245 and 362129395029389 differ by $134\cdot176\cdot123904^2$, share the verified guarded two-lap pair class, and have eight integral quadratic steps. The second starts at order 3, is nonunit at the first 13-head, and gives reduced denominator 13 with numerator 3 mod 13, against denominator 1 for the first.

**R97–104.** At high precision the secant losses repeat on cyclic rotations (four even head losses totaling 14 bits offset by four one-bit gains; two divisions at each odd prime). Even the raw partial-lap loss is covered by the stated margin together with the remaining lap budget: the signed excess over one full lap is at most four bits. Thus $u>s\ell_p+8$ keeps all secants on their disks. In the quotient difference only the endpoint term has valuation $u-s\ell_p<u$; $X^2$ is a unit. Perturbing $q$ by $m$ or $Bm$ preserves the indicated low data but not the true endpoint. The one-lap degree after deflation is 254. Actual scanner precision plus size leaves at most one endpoint. The refutation concerns a descent from division **alone**, not all arguments using quotients.

## 2. Reflected factors (Probe 2)

**R111–117, (5).** With $P=P_i^s$, subtract $F_i(X)$ from $F_i(P)$ and factor $(P-X)(P+X+r_i)/a_i$. Divide by $F_i(X)^2$ in the rational function field. Since $PJ_i=P$ and the displacement at zero has a double zero, the result extends as a polynomial even at $0,-r_i$. The extra factor's order at a unit orbit is the difference of quotient orders, not necessarily nonnegative.

**FIXABLE, R117.** Read “the following $l$ agree” as “the following **exactly** $l$ agree before a mismatch.” Reflection exchanges the two first residues and gives identical successors. If agreement is only guaranteed for $l$ symbols, one has **at least** $1+l$. For instance $129809\bmod13^6$ reads $(4,9,11,9,11,6)$. Comparing a one-lap shift gives two, not just one, agreements after the flip. The numerator is $131820\bmod13^4$ of order 3, not 2. This is a local example extendible to finite ordinary replays, not an infinite seed.

**R119–126, (6).** A real orbit in normalized coordinates strictly increases on each nonzero step; hitting zero cannot close a nonzero cycle. An intermediate real value cannot lead back to nonreal $z$. The inverse branches are
$$
(-r_i\pm\sqrt{r_i^2+4a_i w})/2.
$$
The principal cut pulls back to $(-\infty,-r_i^2/(4a_i)]$, strictly negative. The imaginary part of the radicand is $4a_i\operatorname{Im}w\ne0$ off the real axis. Both roots are nonreal; each sign maps an entire half-plane into one half-plane by continuity. Choose signs along the reversed cycle. The composed inverse is a holomorphic self-map of the starting half-plane fixing $z$, so all powers are holomorphic on a neighborhood of the same closed disk of radius $\rho<|\operatorname{Im}z|$. Choose $R$ exceeding the disk's outer modulus and every $a_i+r_i$. For $|X|>R$, $|F_i(X)|\ge |X|(|X|-r_i)/a_i>|X|$. Thus **every** inverse image of a point of modulus at most $R$ is bounded by $R$, uniformly in depth.

Multiplier 1 would give a tangent-to-identity inverse with a first nonlinear coefficient $c\ne0$ of order $k$ (else the forward polynomial is the identity). Iteration gives $mc$ but Cauchy's bound is $R/\rho^k$ for every $m$. Simplicity requires only multiplier different from 1 for the iterate under consideration; a root of unity also fails on a further iterate. The double zero at 0 was removed exactly. Galois invariance or monic division now gives rational squarefree least-period factors. $d_1=254,d_2=65280$; for $s>1$ the proper sum is at most $(256^{\lfloor s/2\rfloor+1}-256)/255$, leaving more than 2.

**R130–143.** Use a single finite divisor-closed list over all phases. Clear coefficients, leading and constant units, Bézout identities and all critical displacements as stated. If $p^f\parallel A_{i,s}$, $z=-b_i-r_i$ is nonzero of least lap period $s$: any smaller period divides $s$ and contradicts disjoint reduction. Its displacement order is $f$ since the other factors and $z$ are units. The cycle avoids zero and every critical input, else one excluded displacement vanishes. $b_i\ne z$ modulo $p$; both map to the same successor but only one can be its cyclic predecessor. A previous cycle entry would already make $b_i$ periodic. Hence first entry is exactly $i+1$ and phase forces row period $8s$. Push the difference **starting from the reflected point**, not from the nonperiodic input. Every secant is a unit, preserving $f$ forever. At depth $f$ a smaller return would reduce to one mod $p$. An earlier zero denominator or label would persist; $D_i=0\bmod p$ would identify the preimages, and later criticality is excluded. This proves disjointness across times and periods, not exclusion of earlier derivatives.

**R145–159, (7)–(9).** In [Bilu, Astérisque 317, Thm 2.3, p. 4](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5), take $(X,1)\in\mathbb Z^2$, sup norm $X$, coordinate forms at infinity and at unused finite places, and $(X_1-\beta X_2,X_2)$ at each chosen finite place. Determinants are 1, coefficients algebraic, absolute values extended with $|p|_p=p^{-1}$. Count precision as $v_p^+\log p$. The product is at most $X e^{-\sum\mathrm{precision}}$. Excess above $(1+\epsilon)\log X$ puts the vector in finitely many proper subspaces, each meeting this affine slice at most once. Exact root hits are finite too. There are finitely many maximizing tuples **at fixed depth**.

For a critical hit at row $j$, take any $p\mid a_j$. Since $(a_j,r_j)=1$, the critical output $-r_j^2/(4a_jg_j)$ has negative valuation, at most $-3$ for 2. Subsequent orders evolve as $2v-v_p(ag)$, never reaching another critical input (order at least $-1$ for 2, nonnegative otherwise). Thus a pullback root has multiplicity at most two before including multiplicity in $A$. Fixed-depth bounded alphabets give a finite menu; apart from the closest distinct root, all precision costs are bounded by pairwise separations and fixed coefficients. The limsup in (8) is at most $2\deg(A)2^{-k}$ since $H_{i-k}/H_i\to2^{-k}$. Take $k\to\infty$ **after** this limsup. Subtracting the finite W cost from $d_sH_i+O(1)$ proves the first estimate.

In [Bérczes–Evertse–Győry, Thm 2.2, (2.5)–(2.6), p. 730](https://publi.math.unideb.hu/paper/1797/download/10_5486_PMD_2013_5748.pdf#page=4), the field is $\mathbb Q$, degree 1, only infinity, $s=1$, $|D_K|=Q_S=1$, ring $\mathbb Z$. For polynomial degree $d\ge3$ with no multiple root, take integer $X>1$, signed nonzero squarefree twist $u$, and integral $Y$ from the square part. No squarefree-value or irreducibility assumption. The joint height is $\log\max(1,\|f\|_\infty,|u|)$. The estimate is $\log X\le C(d)\exp(50d^4\widehat h)$, giving (9) by one log. Clear fixed denominators of the reflected factors, including their primes in W. Inside W squarefree cost is bounded; outside W parity is unchanged. Since $\log H_i=i\log2+O(1)$ this gives (7), with no uniformity in growing periods. The exterior argument survives P; on a periodic valid word replace $a_i$ in (5) by $a_i g_i$ and remove all divisor primes. It needs the periodic phase, not merely bounded heads.

## 3. Spacing, retention and exhaustion (Probe 3)

**R165–186.** Restoring the lost 13 gives $\prod D/\prod_{\text{first three}}a$ equal to $(12,1)$ and $(2,11)$ on the two pairs of disks. The mod-13 input paths are $(4\text{ or }11,1,11,10)$ and $(6\text{ or }9,8,1,5)$. Each full lap contributes $\pm11$, each extra first half $\pm12$. Since $123904\equiv1,\ 176\equiv7,\ 11^6\equiv-1\bmod13$, take the least absolute residue of $(7\text{ or }3)/(L11^k12^e)$. The two progressions attain that distance by changing the lift index by multiples of 13. Reversing all terminal disks and grouping siblings by projection gave all 4095 parents:

|pair data|next phase|$\sigma$ for $k=0,\dots,5$|
|---|---:|---|
|none|0|6,3,5,4,2,1|
|none|4|3,5,4,2,1,6|
|guarded|0|1,6,3,5,4,2|
|guarded|4|6,3,5,4,2,1|

Strict diameter matters: at equality both children can occur. The counts four and five follow by counting entries strictly larger than the diameter in units of $M$. For rational heights below $\sqrt{M/2}$ a nonzero multiple of $M$ cannot be the determinant since its absolute value is bounded by twice the product of heights. The factor $vv'$ changes the residue, so integer spacing cannot simply be substituted. The representative test uses $j+1$ digits to retain a residue after $j$ divisions, and $M>X$ leaves only a possible index zero. No assertion of existence follows.

**R190–194.** R12-F 176–187, 191–218 uses both moduli, the last symbol every $B$ laps, old-weight multiplication before insertion, and a rational with $u^2+v^2\le M_k/4$. Guard 9 in its initial construction does not enter the bookkeeping; either actual guard works. At fixed $s+k$ each value of $\min(s+1,k)$ occurs at most twice. New weight is $<4\cdot2\cdot2/(128B)=1/(8B)$ per lap. Divide by $(3/2)^h$ after $h$ decisions. The normalized arrivals are summable by grouping $B$ laps, and each entry thereafter contributes a constant until its single death. Truncate the summable tail to get convergence to the sum over immortals, also just before decisions. At a fixed ordinary origin the integer eventually is centered and its rational copy fits; either yields positive limiting mass. Normalized death mass per decision goes to zero. Hence the actual pre-multiplication retention fraction tends to 1; the other child gets at most its complement because denominators are 13-units. This reverses the minimizing rule, not its proof. A positive limit alone need not identify an ordinary joint seed. The refutation is of an inference from uniqueness alone, not an unconditional construction of an immortal ordinary integer.

**R198–209.** C2 gives $M=176\cdot123904\cdot13^3=47910207488$, $t=0,10$ with outputs 6,9 and circular separation $3M$. The seed is above $M/2$ and also above half the one-lap joint modulus. Integer replay gives cuts $(4,6,11,6,12)$ mod 13 every fourth row, $n_{15}=110\bmod121$, and $b_{16}$ has 2043003 bits and is divisible by 11. Removing one 11 changes the row equality while the denominator at 15 remains unchanged (R11-O 311–319).

I generated the classes **backwards**, not by the supplied forward extension loop. For a prescribed exit $y$ solve $x^2+rx-ay=0$ on each internal simple disk with the input modulus multiplied by the head's prime part. At an odd dyadic input with even gap put $x=1+2u$ and divide by four; the resulting monic quadratic has derivative odd and two roots mod 2, giving net one bit returned. The terminal condition is output mod 1 at odd primes and odd at 2. Include the extra row through phase 0 at 2 and through phase 1 at 11. Each simple choice contributes once by uniqueness; no strings are merged. Moduli are $2^{4+10N},11^{1+2N},13^{2N}$.

|N|counts (2,11,13)|least for guard 2|least for guard 9|
|---:|---|---:|---:|
|1|16,16,4|5767181|19365597|
|2|256,128,16|151366810333|63081551245|
|3|4096,1024,64|2237777364276621|3188910117243277|
|4|65536,8192,256|693059503336692715533|27241900084549248349|

For odd product $P$ first interpolate each pair to its least representative $v\ge25$. Every eligible integer on this progression is $v+kP$ with $k\ge0$. Modulo the dyadic modulus $D$, sort $P^{-1}x$ over dyadic classes $x$. The smallest $k$ is the forward circular distance from $P^{-1}v$ to its **inclusive** successor. This includes distance zero and wrap to the first entry. Full one-lap enumeration also checks equality and wrap thresholds. Equivalently V96–111 uses the same circular distance in the entire joint ring. The $16^N,2\cdot8^N,4^N$ classes include both guards equally at 11. The winners pass a separate row-divisibility replay. Thus the fourth minimum exceeds $2^{64}=18446744073709551616$, excluding unsigned phase-zero starts above 24 for infinite O, **not** every unguarded 32-row prefix or a smaller pre-transient seed. Nested nonempty classes give the stated bounded-minima equivalence by eventual constancy.

## 4. Additive HighExclusion (Probe 4a)

**R216–230, (10)–(11).** At $E=v_p(b)>0$, $v_p(n)\ge\min(E,v_p(r))$, so $g\mid n^2$; other primes cost nothing. In $a n^2/g$ replace $an$ by $b+r$ to get $b'+a'n$; add $r'$ for the first equality. Multiplying $b'+r'$ by $ag$ proves the full-gap divisibility. A new label prime from a unit cannot divide $r$ or $g$. If $v_p(n)\ne E$, the gap order is the minimum, leaving denominator order at least $E$. A drop therefore costs $2E-E'\ge2(E-E')$; a next head requires $v_p(r)>2E$. No double billing.

For odd $p\mid D_i$ with unit input, $r_i=-2b_i$ mod $p$, $a_i n_i=-b_i$ mod $p$, so all named factors are units. Initially $Vb_{i+1}-U=D_i^2$ and the cleared update multiplies by $Vb_j+U+r_jV$. Squaring the congruence and applying (10) after multiplying by $V^2$ gives (11), with positive right side. Only invert $a_tg_tV^2$ when a unit. Compatible prime powers combine by CRT, using the strongest per prime; an interval of length less than the modulus gives uniqueness, not existence. R12-O 279–286, 316–325 gives $N_i=U_i+r_iV_i$; substitution gives $(a_i-1)U_i+r_i(a_iV_i-1)>0$. Content transport is not the signed identity.

**R234–261, (12)–(14).** Iterating $b_{t+1}=b_t^2(1+u_t)/(a_tg_t)$ weights $\log(1+u_{i+h})$ by $2^{d-1-h}$. Dividing by $m$ yields (13) including the terminal shift. For $d=0$, first coefficient $\eta-\theta=\pm1/2$; for $d>0,\theta=1$ it is $-1/2$. Otherwise
$$
\tfrac12\log(1+u)-\log(1+u/2)=-u^2/8+O(u^3).
$$
The next term has weight $\eta/2$ if $d=1$, $1/4$ otherwise, multiplying $a_i g_i r_{i+1}b_i^{-2}(1+u_i)^{-1}$. Hence eight times the second coefficient in $1/b_i$ is $-r_i^2+\kappa a_i g_i r_{i+1}$ with $\kappa=4\eta$ or 2 respectively. It is an integer nonzero modulo $a_i$ by coprimality and $a_i>1$.

All head, gap and fee sizes through $J$ are $\le e^{CN}$. For $t\ge i+2$ in the block use increasing $x_t\ge x_{i+2}\ge x_i^4/8$; the geometric sum of the weights is bounded. Thus the tail costs $O(e^{CN}/b_i^4)$ after increasing $C$. The full quadratic remainder $O(e^{CN}/b_i^3)$ divided by the minimum $1/(8b_i^2)$ tends uniformly to zero. The linear cases are easier. Since $H_i\ge(\lambda/2)2^N$ late, multiplying by $m\le2^{N/8}$ and using $|e^z-1|\le2|z|$ near zero allows, e.g., $c_0=\lambda/4$ eventually. Nonvanishing survives exponentiation over the reals.

**R265–289, (15)–(17).** For two bad deletions use exactly $\gamma=k_Y U'/[c_{ij}(k_XU)^m]$ and $e_p=v_p(V')-mv_p(V)$. All bases are positive rational; omit unit cofactor and zero exponents, not arbitrary dependent bases. Height subadditivity gives
$$
h(c_{ij})\ll N(m-1),\qquad
h(\gamma)\ll (1+m)(N+2^{5N/8})=O(2^{3N/4}).
$$
Even with $i=j$ the two scales are correctly distinct. Since $v_p(V)\le\log X/\log2$ and likewise for $V'$, choose $B=\max(3,1,\max|e_p|)$ (empty maximum 0), so $1+\log B=O(1+N)$, **not** $O(2^N)$ as a needed cost.

[Matveev II, Izv. Math. 64 (2000), 1217–1269](https://www.mathnet.ru/eng/im314) is used in the published multiplicative formulation [Luca–Oyono, Integers 13 A33, Thm 2, p. 3](https://math.colgate.edu/~integers/n33/n33.pdf#page=3), not their p-adic Thm 3. Here $D=1$, $D^2(1+\log D)=1$, the cofactor exponent if present is 1, and $A_j=\max(1,h(\gamma_j))$ dominates both absolute real log and 0.16. No independence hypothesis. For $l$ retained primes and $t=l$ or $l+1$, the bound on $-\log|\Lambda|$ is
$$
1.4\cdot30^{t+3}t^{4.5}(1+\log B)\prod A_j.
$$
Zero factors are impossible by (12). For one base orient the rational $r$ by inversion so the exponent is positive: $|r^n-1|\ge|r-1|\ge e^{-h(r)}$ for $r\ne1$. This covers even a lone cofactor. For the general case $t^{4.5}\le(l+1)^5$; absorb $1.4\cdot30^3$, the height and exponent constants and $30^t$ into $C^{l+1}$. Thus
$$
c_0 2^N < -\log|\Lambda|
\le C^{l+1}(l+1)^5(1+N)2^{3N/4}\prod_{p}\max(1,\log p).
$$
Use $(l+1)^5\le32^l$, $C_1=32C$ with $C\ge1$. Taking logs leaves at least $(\log2)N/4-\log(1+N)+\log(c_0/C)$ on the right of (17) as a lower bound for the sum. In particular $l=0$ cannot persist.

For $W=\sum\log p$, bounded $W$ gives a bounded sum. Otherwise $l!\le e^W$, so $(l/2)\log(l/2)\le W$ for $l\ge2$ and $l\ll W/\log W$. Since $\max(1,\log p)\le\log p/\log2$, Jensen gives $l\log(C_2W/l)$ with $C_2=C_1/\log2$. Its derivative in $l$ is $\log(C_2W/l)-1>0$ up to that upper bound for large $W$. This yields $O(W\log\log W/\log W)$. If $W>N^2$ we are done. Otherwise each summand is $O(\log p)$, so first $W\gg N$ and then $\log W\asymp\log N$, giving $W\gg R_N$. But $W<2\delta R_N$; choose $\delta$ smaller than half the lower-bound constant. This proves at most one bad **slot**, allowing an arbitrary deletion per slot. Deleting the whole outside part proves the support corollary by contradiction.

**R293–305.** The gcd against the entire other product divides the product of the pairwise gcds, including multiplicities. Same row: $2a_i n_i-D_i=r_i$. For an earlier label $n_t$ against either later slot, $n_t\mid b_i\prod_{t\le h<i}g_h$ and its gcd cost is bounded by the gap times that fee product. This also covers a current label against **all** future slots. Earlier derivatives against either type give divisors of $U+r_tV$ or $2U+r_tV$ by (11); no inverse required. Neither can vanish by the critical escape already proved. Doubling the log norm with $O(t+1)$ error gives $O((h+1)2^{t-h})$ from origin $h$. Use own sizes for $h<i/2$, the summed defects for $i/2\le h<i$, and from a current derivative to every later slot up to $J$. Thus no same-row, backward or forward pair is missing:
$$
\log U_X\ll N^2+(N+1)(2^{i/2}+2^{J-i})=o(2^{5N/8})
$$
because $i/2\le9N/16$ and $J-i\le N/8$. A positive residual order exceeds the **sum** of all other orders before deletion, so two retained supports cannot intersect.

**R309–319, four consequences.**

1. Each type contributes $\asymp N$ slots with at most one total exception. A list of cost $o(NR_N)$ can strip $\delta R_N/2$ from only $o(N)$ disjoint supports. Dominant does not mean globally new.
2. Let $q=\log N/\log\log N$. The head/gap/fee and short-defect list costs $O((T+1)^2 2^L)$; divided by $NR_N$ this is $O((\log N)^{-4/15}(\log\log N)^{3/5})=o(1)$. Eventually $T\ge J$. Earlier labels or $b_0$ would persist to the retained label and force a forbidden gap divisor. Absorption thereafter excludes another label or derivative through $T$; the defects exclude all short derivative reuses, not a remote earlier derivative.
3. A distance-$k$ defect uses at most $k+O(1)$ alphabet symbols. Cost $\sum_{k\le L}O((2\gamma)^k)=O(N)$ even for $\gamma=1$, over valid blocks only. The avoidance then holds for all future time. For the quartic write $P=F_{i-1}F_{i-2}$ (composition). A repeated root of $P+r_i$ or $2P+r_i$ would pass a critical point at one of these two steps. The resulting negative order stays below that of either target $-r_i,-r_i/2$, including at 2. Clearing denominators and the label scale preserves degree four and separability. In (9) the input is $b_{i-2}$; $\log\log b_{i-2}=i\log2+O(1)$. If $\log a_{i-2}=o(i)$ then the next heads, gaps and fees have log size $o(i)$ by (1). Fixed-length polynomial arithmetic gives the same bound for coefficients and clearers. The signed twist costs at most $\log\operatorname{sf}(X)+o(i)$, so $\log\operatorname{sf}(X)\gg i$. This does not furnish a uniform exponential-head conclusion.
4. The log cost of $2b_0\prod_{t\le T'}g_t$ is $O(T'+1)$ by telescoping. A repeated label prime would persist and force a fee at the current row. After its birth a gap visit forces payment and a head visit requires clearing the order. Hence the positive-fraction recycling family with that deadline fails, without excluding earlier heads or derivatives.

## 5. Dormant prime and ordinary realizations (Probe 4b)

**R324–337.** Applying each quadratic modulo 197 with phase-2 head $16\cdot2^{60u}$ gives:

|input|$u$|output|zero derivative phases|zero input/label|
|---:|---:|---:|---|---|
|93|0|165|0|none|
|165|0|195|none|none|
|195|17|195|none|none|
|195|13|165|none|none|

The cut-8 state cannot recur at a phase-zero cut before the transition back from 195. The lag is $8(1+w+1)$, with arbitrary finite $w$, or no return under perpetual hold. The first depth can be made 1 since $2\cdot93+11=197$ exactly. The word's phase modulo eight is not the schedule state.

**R341–358.** Take positive $K$ divisible by 60 and $197\cdot196$. Euler reduction works for all the powered bases at 197². At 11 and 13, handle a base equal to the modulus by zero, not Euler inversion. The other orders divide 60; odd heads have the required residues mod 8. Adjacent supports are disjoint. For each of finitely many types the two log increments have irrational ratio. A sufficiently fine finite forward rotation net modulo the other increment works for every sufficiently large target interval of fixed width, since the remaining integer multiple is then nonnegative. Include the offset and compulsory first power in the threshold. The bounded choice fixes a single cap independently of the waiting time. In the growing choice every stage passes the next finite threshold by increments bounded below by $(\log2)/2$; increments stay below $\log2$ and converge to it. No common small explicit cap is needed.

At 11 and 13 the pre-terminal maps have unit secants; solve the terminal condition to $p^h$ uniquely on the simple disk. The terminal numerator derivative at $-r$ is $-r$, a unit, giving loss $h$, including the short guard. At 3 and 17 the relevant congruence is $x(x+B)+ac=0\bmod p^h$. At 3 the product $ac=-1$ mod 3, at 17 both neighbors and $-1$ are squares; roots are units with derivative $2x$ mod $p$. The initial 3-head needs $b=-r\bmod3^h$. At 2 the initial class $b=a-r\bmod2^{h+1}$ gives an odd quotient. In a pair $B(x-a)$ vanishes mod $2^{h+1}$, so require $x^2=-ac$ there, possible since $-ac=1\bmod8$. Adding $2^{j-1}$ changes the square by $2^j$ mod $2^{j+1}$ for $j\ge3$. Each disk mod $2^h$ so obtained has net loss $h-1$ by the two secants. Equal finite cardinalities give surjectivity onto the odds. At odd places prescribe the next unit input rather than assuming every exit is a unit.

Thus finite backward choices glue; compactness gives infinite **local** paths. Exterior divisors are units. CRT at finite precision and a large positive representative give ordinary finite prefixes: every label is integral and odd, every head and gap has support in the controlled set, all fees are one, and strict gap and size inequalities force greedy selection. A period-dependent finite-state bound survives; the asserted uniform bound for a particular post-hit cut does not.

**Extra stress test beyond V303–325.** The independent verifier constructs a smaller, separate five-prime alphabet satisfying the required local disks by direct search checks, not by claiming its exponents are multiples of K. It uses $11^{17}17^{288}$ and $13^{71}17^{238}$ at odd phases; even heads $2^i3^j$ use $(162,677),(987,157),(987,157),(574,417)$ in order, substituting $(1235,1),(143,689)$ at phase 2 for hold and return. The common odd 3-exponent parity still makes the product of adjacent even neighbors a square mod 17. The script solves at the actual powers, enforces $2b_0+a_1=197\bmod197^2$, constructs two CRT seeds and checks all 32 rows modulo the active product times the product of the heads, dividing the precision at each step. This proves the ordinary equalities by induction without printing enormous integers. The seed bit lengths are 40847 and 40848; the respective cut lists are $(93,165,195,195,165)$ and $(93,165,195,195,195)$, with derivative hit only at 0. The second replay is finite avoidance, not proof from a sample of permanent dormancy.

## 6. Reliability, evidence boundaries and verdicts (Probe 5)

**V237–260.** The supplied loops remove zero and coincident preimages and check least periods, but do not remove every critical cycle. Recomputing via deflated polynomials (including $0,-r$) and then testing every intermediate derivative gives:

|least lap period|1|2|3|4|
|---|---:|---:|---:|---:|
|raw reflected cases, primes 17–97|140|79|70|62|
|noncritical cycle in those cases|112|64|24|0|
|noncritical cycle, primes 17–199|272|192|48|96|

Thus change “omit singular reductions” to “omit zero and coincident preimages; raw counts do not certify the W exclusions.” At 157, phase 0, reflected residue 31 gives a clean period-four test. I checked critical nonreturn for all phases through four laps at 157, and transported the truncated order mod $p^4$ for two circuits on each clean case using the **exact** negative reflection. These are not counts of primes outside an arbitrary enlarged W or of factors of an infinite ordinary orbit.

### Dependency reliability

|R lines|Input|Reliability and actual use|
|---|---|---|
|149–151, 366|[Schlickewei as given by Bilu, Thm 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5)|Classical published theorem, exposition checked; fixed finite forms only, (8).|
|277–289, 367|[Matveev II](https://www.mathnet.ru/eng/im314); [Luca–Oyono Thm 2](https://math.colgate.edu/~integers/n33/n33.pdf#page=3)|Publication identity and precise published restatement checked; (16) uses the latter, not a claim to have rederived the original theorem.|
|153–157, 316, 368|[Bérczes–Evertse–Győry Thm 2.2](https://publi.math.unideb.hu/paper/1797/download/10_5486_PMD_2013_5748.pdf#page=4)|Published explicit estimate checked with definitions; fixed degree, integer solutions and varying twist allowed.|
|126, 349–356, 369|Complex inversion, Cauchy, elementary lifting and CRT|Direct arguments above; no normal-family or uniform inverse-extension assumption.|
|54–61, 190–198, 230, 305, 341, 370|Internal notes|Models and hypotheses only. R11-O 258–268, 311–319; R12-O 29–40, 52–78, 235–254, 279–325; R12-F 176–218. No authority assigned to uninspected cross-references.|
|18, 319, 371|EffectiveSubspace.lean (ES)|Quarantined. No reliance on its status, date, formal correctness, or moving-list conclusions. No ES computation or unconditional use.|

The only subspace input is qualitative and fixed before taking limits. In §4 the varying prime list goes through the explicit real logarithm estimate, **not** (8); overlap is bounded by integer divisibility. R12-O 252's near-full primitive mass is not recovered. The paper labels mean unconditional implications under their stated orbit hypotheses, not unconditional existence.

### Per-claim disposition

|Exact source lines|Claim / label audited|Verdict|
|---|---|---|
|R8, 16, 18, 384|B and F open, summary scope, conditional material isolated|STAND|
|R10–14, 200–209|Guarded minima, L4 exclusion and nested equivalence, not an unguarded minimum|STAND|
|R24–37|Fresh suffix, (1)–(2), unit model|STAND|
|R39–50|Charts, loss, local onto and finite CRT|STAND|
|R54–63|Quiet-pair reconstruction, converse and U/P|STAND|
|R67–81|Coefficient, congruence, (3)|STAND|
|R83–93|Borderline capture, (4), common length and pair example|STAND|
|R97–104|Exact precision and limited anti-descent refutation|STAND|
|R111–116|Polynomial (5) including removable inputs|STAND|
|R117|Flip order needs exact run length, otherwise lower bound|FIXABLE|
|R119–126|Simple roots for every iterate; actual periods (6)|STAND|
|R130–143|First entrance, exact order and disjointness outside W|STAND|
|R145–159|Fixed-list (8), (9), both estimates (7) and limits|STAND|
|R165–186|All four spacing rows, intervals, determinant, operational test|STAND|
|R190–194|Actual-child retention and distinction from minimizing O12|STAND|
|R198|C2 finite witness and content failure|STAND|
|R216–230|Fee accounting, (10)–(11), D3–D4 defect|STAND|
|R234–261|Uniform nonzero error (12)–(14)|STAND|
|R265–289|Deletion quantifiers, Matveev, radical (15)–(17)|STAND|
|R293–305|All-slot overlap cost and order dominance|STAND|
|R309; R310–315; R316; R317|Consequences 1, 2, 3 and 4 respectively|STAND|
|R319|Scale boundary and stronger conditional statement|STAND|
|R324–337|Switch table, depth and arbitrary delay|STAND|
|R341–356|Placement, all five local lifts and ordinary finite replays|STAND|
|R358|Deadline refutation restricted to specified cut and finite prefixes|STAND|
|R362–371, 373–384|Dependency and six-tier labels within stated scope|STAND|
|R388–405; V1–30, 375–384|Reproduction, finite scope, exact arithmetic|STAND|
|V32–95, 114–150|Local tests, guarded extension, replay of winners|STAND|
|V96–111, 152–200|Circular minimizer, forks, C2|STAND|
|V203–236, 238–260|Finite quotient and period arithmetic, not full entry proof|STAND|
|V237|Singular-reduction comment too broad|FIXABLE|
|V263–300, 303–325, 328–372|Capture, field switch and finite additive controls|STAND|

### Six-tier honesty check

|Tier (R377–382)|Audited ceiling|
|---|---|
|1. Full resolution|OPEN. No resolution of Odd Greedy.|
|2. Full branch|OPEN. No U/P decision or bounded-high/unbounded closure.|
|3. Specific families|Paper exclusions only at the specified scales and deadlines. Local constructions plus finite ordinary replays only.|
|4. Necessary conditions|Paper implications: capture, entry, spacing, retention, additive congruences and radical scheduling. No forced later demand.|
|5. Equivalence|Late one-lap integrality on the reconstructed tail; division alone supplies no independent descent.|
|6. Finite calculation|Exact guarded minima, fork levels, C2, capture, period samples, additive and switch tests. No infinite inference from finite data.|

### Reproduction from workspace root

~~~sh
python3 -B theory-exploration/round13/r13-O/verify_r13_o.py
python3 -B theory-exploration/round13/r13-redteam/verify_r13_rt_o.py
~~~

Both exited **0** with assertions enabled. The supplied run matched R397–404 including 382 comparisons. The independent script uses only standard-library integer and Fraction operations. It additionally checks normalized second-order coefficients for 9836 slot comparisons, 397 nonunit-fee rows, 376 nontrivial joint moduli in (11), all phases for one- and two-lap precision loss, and capture through $13^3$ at $h=1$. Its final line is “R13-RT-O PASS: exact finite checks only”. Neither run proves the analytic, asymptotic or infinite statements.
