SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R14-O · Absolute CRT carries, a reflected-factor separator, and the cost of retention

## 1. Executive verdict

**A — [OPEN]** for an ordinary infinite realization of $O=(8,11,16,13,16,11,8,13)$. **[PROVED — PAPER]** O1 gives alternative **(c)**. Before a seed is determined, one full period of available lifts gives exact continue/capture/reject counts. After it is determined, a false depth-$j$ target agreeing for $e$ symbols runs through exactly $13^{j-e-1}$ absolute lift indices under pair refinement; a true target stays at index zero. There is no mixing between these classes. This includes an exact moving-cut carry, not just the distance between siblings.

**F — [PROVED — PAPER]** The **exterior product itself** separates U from P. For any fixed admissible finite exclusion set and period list containing 1, put
$$
                         R_k=A_{8k+4,1}\pmod {2197}.
$$
On a pair-reconstructed integer tail, **P iff $R_k$ is eventually constant**. Thus U needs infinitely many distinct exterior primes occurring to powers not congruent to 1 modulo $13^3$. This uses the whole reflected product, not its size or its number of primes. **[EXACT COMPUTATION]** The finite part of the proof is an eight-state graph certificate. **[OPEN]** No independent reason for these products to stabilize on all reconstructed tails is established. This is a separator, not an exclusion.

**G — [OPEN]** for both bounded-high and $a_i\to\infty$. **[PROVED — PAPER]** Even with growing heads, large disjoint label radicals have exponentially long protection against **head** recycling after overlap deletion. Protection against even a one-digit **gap** payment is different. On retained bases, label congruences recover the reduced gap ratios exactly and one further digit measures a positive rational sum. Bounded heads give all-time protection and a longer obstruction to joint returns. Neither forces a payment. **[REFUTED]** A demand for recycling from the additive identities and radical bounds alone in the prefix/sequence model of §5: it has exact ordinary integer addition and multiplication at each finite stage and fixed prime witnesses for every standard slot. Its starts escape, which is precisely why this does not refute an ordinary infinite-orbit assertion.

Scope: [R13-O §§1–5](../../round13/r13-O/report.md) is the baseline. From [R12-O](../../round12/r12-O/report.md) the inputs are the elementary charts, integer reconstruction setting and high-head construction; from [R12-F §5](../../round12/r12-F/report.md) only the guarded windows and accounting convention. O12 reserves the last 13-symbol of every $B$th lap, assigns arrivals $1/(128B\min(s+1,k)^2)$ and multiplies old survivors by $3/2$ at a decision. No minimizing choice is imposed on the actual seed and no weight argument is used. **Zero ES input.** The implications below do not assume existence of either kind of infinite integer tail.

## 2. O1 — locating both children relative to a single integer

### 2.1 Common coordinates; captured control before any exclusion test

[PROVED — PAPER] Use a fresh reduced row $a/b$, $b$ odd, $x=b/a>3$, least odd $n\ge x$. This restart suffices: the threshold increases after subtraction, so selected unused odd labels increase. Infinitely many odd labels must be skipped by harmonic divergence. At a late skip the reciprocal exceeds the preceding label. With subscripts suppressed,
$$
 r=an-b,\quad 0<r<2a,\quad g=(r,bn)=(r,b^2),\quad
 a'=r/g,\quad b'=bn/g=\frac{b(b+r)}{ag},\quad D=2b+r.       \tag{1}
$$
Here $(a,r)=1$; multiply $bn$ by $a$ modulo $r$. Head one or zero gap terminates. With $s=r/a$, $x'=x+x^2/s>n=x+s$, so freshness persists. On any such infinite orbit
$$
 a_t\prod_{i<t}g_i<2^t a_0\quad(t>0),\qquad
 H_i=\log b_i=\lambda 2^i+O(i+1),\qquad
 \log n_i,\log D_i=H_i+O(i+1),\quad \lambda>0.               \tag{2}
$$
Multiply the gap inequalities, then sum $2^{-i-1}(H_{i+1}-2H_i)$, whose unscaled increment is $O(i+1)$ by (1), and bound the geometric tail. Positivity follows from $x'>x^2/2$. Errors are bounded for bounded heads. Logs are natural unless indicated.

On $O$, $a_i=O_{i\bmod8},\ r_i=a_{i+1},\ g_i=1$, write $F_i(X)=X(X+r_i)/a_i$. Start at a phase zero after reconstruction: a **single** sequence of positive integers $b_{i+1}=F_i(b_i)$, with legal 2 and 11 coordinates and $b_0>24$. We use this output, not an inference from one isolated scan. The same real estimates hold without integral labels. For instance, in the small-representative reconstruction, if $Z_i\equiv d\widehat b_i\bmod M_i^2$ at the pair with $M_i$ supported there, $M_{i+1}=M_i^2$, both prime exponents growing, $|Z_i|<M_i/(100d)$, fixed positive integer $d$, then $a_idZ_{i+1}-Z_i(Z_i+r_id)$ is a multiple of $M_i^2$ smaller in absolute value: zero. On an infinite such suffix a negative prime order of $Z_i/d$ would at least double in magnitude forever. Agreement of the resulting integers with the pair follows by the high-precision secant losses below, incompatible with growing precision of a nonzero difference. Nonzero integers in the normalized real recurrence eventually have $x>3$ since the increment is at least $1/256$.

**P control.** A positive 13-order at a block start persists, gains at least one entering the 13-head and loses just one leaving it. Capture includes first losing the unit condition much later. Once captured at a block start, $y_i=b_i/(13a_i)$ stays 13-integral:
$$
                 y_{i+1}=y_i+(13a_i/a_{i+1})y_i^2 .
$$
Restart at phase zero. Modulo 13 the only changes in a lap are $y\mapsto y(1+16y)$ and then $y\mapsto y(1+8y)$. For inputs 1 through 12 the numbers of laps to zero are $5,4,5,1,4,2,2,3,3,2,2,4$ [EXACT COMPUTATION]. Thereafter $h=v_{13}(y)\ge1$ is constant by the displayed recurrence. In particular at phase four
$$
          v_{13}(b_i)=h+1,\qquad v_{13}(b_{i+8}-b_i)\ge 1+2h. \tag{3}
$$
All height and pair carry statements not using unit branches remain valid on P; none of them alone excludes U. On U (units forever) the missing divisions for $n_i=b_{i+1}/b_i$ follow at 13 from unit $b_i$ and integer output, and likewise at 2 and 11. All three primes are units in $b_i,n_i$, so (1) really holds. Conversely a prime of a denominator or label at one of these places would persist to a forbidden head on an ordinary unit-fee orbit.

### 2.2 Exact branch inventory including the failures

[EXACT COMPUTATION] At a four-block start reduce the first three maps modulo 13. The fourth input must be either zero (already caught), or $-r$ (allows unit continuation); otherwise the output cannot be integral. The classification of **all** starting digits is

|phase|continue|already in, or entering, P within block|impossible integral block|
|---|---|---|---|
|0|4,11|0,2,5,10|1,3,6,7,8,9,12|
|4|6,9|0,2,5,10|1,3,4,7,8,11,12|

In the capture column a zero before the entering map gives at least order two at the head, hence positive order afterwards for every lift. In the continue column the successor may still be zero modulo 13; test it at the **next** fork. The unit paths inside the blocks are $(4\text{ or }11,1,11,10)$ and $(6\text{ or }9,8,1,5)$. At 11 the short initial inputs are 2 or 9, then four-block starts at phases 2 and 6 have simple inputs $(4,5)$ and $(1,3,6,8)$ respectively. The additional singular 10 at phase 6 exits to 7 on all eleven lifts mod 121, so cannot continue. In particular both phase-2 choices give **9 at phase 4 modulo 11**, also on P. At 2 use $13\bmod16$ first; on odd-start triples $(a,R,c)$ solve $x(x+R)=a(R-c)\bmod 2R$ for odd $x\bmod R$, giving $1,7$ at 8 and $7,9$ at 16.

[PROVED — PAPER] The difference multiplier is $(X+Y+r)/a$. The simple odd disks have unit numerators and lose one digit per block, including the short 11 guard. The odd-start dyadic pair has numerator orders 1 then 0, so loses $v_2(R)-1$ bits; the first guard loses three. The specified congruences ensure the divisions and oddness. Distinct lifts at output precision plus the loss have distinct outputs; counting gives onto the full ring at odd primes, onto odds at 2. Hence there is one residue for each finite symbol prescription. The pair guard includes the initial dyadic row and 11 entrance, then four dyadic pairs and two 11 blocks per lap, including their look-ahead rows.

### 2.3 Absolute centers and the two carry directions

[PROVED — PAPER] Fix a phase-zero cut $i$, write $B=b_i$, $A=2^{10}11^2=123904$, $L_k=176A^k$. Its guarded pair word gives $w_k=[B]_{L_k}$; brackets mean least nonnegative residue. Each legal 13 word $v$ of $j$ symbols gives $z_v\bmod 13^j$ by §2.2, $z_\varnothing=0$. With $M=L_k13^j$, take $(m_2,m_{11},m_{13})=(2^{4+10k},11^{1+2k},13^j)$ and $I_p=(M/m_p)[(M/m_p)^{-1}]_{m_p}$ (omit modulus one). The **integer**, not just its class, is
$$
 C_{k,v}=[I_2 w_k+I_{11}w_k+I_{13} z_v]_M
 =w_k+L_k d_{k,v},\qquad
 d_{k,v}=[(z_v-w_k)L_k^{-1}]_{13^j}.                        \tag{4}
$$
Use $d=0$ for the empty word. The signed center is $C-M\lfloor C/M+1/2\rfloor$. Put $q_k^*=\lfloor B/L_k\rfloor$. The exact displacement from $B$ of **every** representative is $L_k(d_{k,v}-q_k^*+13^j t)$, $t\in\mathbb Z$. Thus the nearest one uses the centered residue of $d-q_k^*$. For $[l,u]$ count by $\lfloor(u-C)/M\rfloor-\lfloor(l-1-C)/M\rfloor$ for integral endpoints. These formulas apply separately to both children.

For a child $v'$ write $z_{v'}=z_v+13^j f$ and $C_{k,v}=z_v+13^j l$. Then
$$
 C_{k,v'}=C_{k,v}+M t,\qquad t=[(f-l)L_k^{-1}]_{13}.
$$
The quotient $l$ is the full integer carry from (4). Over $m$ forks the increment is $M\sum_{h<m}13^h t_h$. In the other direction put $h_k=(w_{k+1}-w_k)/L_k=[q_k^*]_A$. Then
$$
 A d_{k+1,v}+h_k=d_{k,v}+13^j u_{k,v},\quad
 C_{k+1,v}=C_{k,v}+M u_{k,v},\qquad 0\le u_{k,v}<A.         \tag{5}
$$
For a simultaneous refinement the two routes give the **integer** equality
$u_{k,v}+A t_{k+1,v'}=t_{k,v'}+13u_{k,v'}$, where the $t$ index names the child. This follows by evaluating the very same representative in $[0,13AM)$, not by discarding a multiple of that modulus. The actual lift index of $B$ is $(q_k^*-d_{k,v})/13^j$ when this is integral.

**Moving the cut by eight rows.** Let $k\ge1,j\ge2$, and take $C=C_{k,v}$ with the corresponding shifted words at $i+8$. Set $M'=M/(169A)$, $C'$ the least shifted representative (remove one pair lap and two 13 symbols), and $P_i=F_{i+7}\circ\cdots\circ F_i$. For $Y_0=C,\ X_0=C+Mt$ iterate the eight rows. Then
$$
 K=\frac{P_i(C)-C'}{M'}=\left\lfloor P_i(C)/M'\right\rfloor,\qquad
 \frac{P_i(C+Mt)-C'}{M'}
 =K+t\,\frac{\prod_{h<8}(X_h+Y_h+r_{i+h})}{16}.             \tag{6}
$$
The guards ensure the shifted data and integrality, even for a signed lift. Multiply the eight secants and use $\prod a_i=16\cdot169A$ over one lap. The product in the numerator has exactly four factors of 2 counted with order, and no 11 or 13, by the charts (including the last division). Thus this is an exact, generally very large, integer carry with a unit multiplier. Iteration of (6) keeps all the high digits. The 13-unit version cannot be applied *through* a captured block: the P test fails there, not in the growth law.

### 2.4 Sharp precision barrier

[PROVED — PAPER] **Before saturation.** Conditional on a pair class and a depth-$j$ continuing word, $13^m$ successive lifts of its center visit every next $m$-digit class once. Indeed $L_k$ is a 13-unit and the block maps lose exactly the already fixed $j$ digits. Exactly $2^m$ lifts continue for $m$ more decisions. Exactly $4\cdot2^h13^{m-1-h}$ first select capture after $h<m$ additional decisions, and $7\cdot2^h13^{m-1-h}$ first fail there. These are exact counts including delayed capture, not independent random trials on an orbit. In the full 13-adic cylinder the captured fraction tends to $4/11$ and the indefinitely continuing fraction to zero. Even fixing any finite list of compatible exterior residues coprime to $286$ just changes the stride by a 13-unit. On a finite interval each individual depth-$m$ residue count differs from the interval length in lattice points divided by $13^m$ by less than one. The count is not a pointwise estimate when the interval contains one candidate.

**After saturation.** As soon as $L_k>B$, all further pair representatives equal $B$. This does **not** require that $B$ be centered in a smaller joint modulus. For every fixed target $v$ and all $\ell\ge0$,
$$
 C_{k+\ell,v}=B+L_{k+\ell}[A^{-\ell}d_{k,v}]_{13^j}.        \tag{7}
$$
The correct word stays at zero index. If $e=\min(j,v_{13}(z_v-B))<j$, write $d_{k,v}=13^e D$. The index divided by $13^e$ runs **once each** through all residues modulo $13^{j-e}$ congruent to $D\bmod13$ in exactly $13^{j-e-1}$ pair laps. Indeed $A\equiv1+2\cdot13\bmod169$; binomial expansion gives $v_{13}(A^n-1)=1+v_{13}(n)$ for $n>0$ (a 13th power gains one, an exponent prime to 13 gains none). The order equals the number of such units. In particular on a first miss both children have nonzero, fixed leading discrepancies; all deeper wrong words retain them. For a fixed collection of depths the rotations are **coupled** by one multiplier, not a product distribution. Formula (7) is arithmetic for a fixed integer; an actual pair continuation lets one interpret it as successive guarded refinements. It does not vary the true integer or randomize its address.

**Real comparison.** At a moving cut $\log(M/B)=\log176+k\log A+j\log13-\lambda2^i+O(1)$. For $M>B$ only the least nonnegative representative could equal $B$. For $L_k>B$ a wrong word first differing at digit $e+1$ has *every* representative at distance at least $L_k13^e$ from $B$, while the true one has distance zero. In (6) if $C=B$ the next actual lift has
$$
 \log(b_{i+8}/M')=256H_i-\log M+\log(169A)+O(1);
$$
its index is the floor of that ratio **before** taking logs, not a leading residue. Precision just sufficient at $i$ generally leaves an enormous carry at $i+8$. Conversely super-height precision can make the true carry zero at both cuts without a single new exclusion.

This is a barrier for the counting/rotation inference: below resolution, legal extensions and delayed P occupy specified absolute progressions; above resolution, the allowed high-digit orbit of a discrepancy never crosses from a nonzero class to zero or conversely. The missing global fact is whether the *one* stabilized pair integer lies outside the nested continuing 13 cylinders for **some** depth, for each seed. There is no missing choice of digits once $B$ is known. [REFUTED] Equidistribution over available lifts, or of higher digits of wrong centers after saturation, is not equidistribution of that zero index. [OPEN] The diagonal existence question remains.

## 3. O2 — which information in a reflected factor distinguishes U?

### 3.1 U/P control first

**Test on P before using the factor.** At phase four put $X=b_{8k+4}$, $Y=b_{8k+12}$ and define
$$
       C_k=\frac{11(X+Y+11)}{(X+11)^2},\qquad
       C_k-1=\frac{11(Y-X)-X^2}{(X+11)^2}.                    \tag{8}
$$
This $C_k$ is a rational number, not a CRT center. By (3) on **late P**, $C_k\equiv1\bmod13^3$, including capture initially at depth one and arbitrarily delayed capture. On U, $X,Y\bmod13$ are 6 or 9: $C_k\equiv2\bmod13$ for equality and $0$ for a flip. This elementary difference **does not yet** distinguish exterior products: deleting a variable power of 13 could erase it. We will remove that power explicitly.

The tests of least period, precise entry depth, prime disjointness, large value and large squarefree part below all work unchanged on P. So does the adjacent quotient identity as an identity in rationals. **[REFUTED]** Those properties in isolation supply no U-specific obstruction. The test that does distinguish the tails will use the multiplicative residues of *all* exterior prime powers at one phase, over consecutive laps. It does not require a known 13-order of a flip.

### 3.2 Exact transport and the shared exterior restrictions

[PROVED — PAPER] Write $P_i^s$ for $s$ iterations of the lap map, $J_i(X)=-X-r_i$,
$$
 Q_{i,s}(X)=\frac{P_i^s(X)-X}{X^2},\qquad q_{i,s}=Q_{i,s}(b_i).
$$
In $x=b/a$ each step adds $(a_i/a_{i+1})x^2$; thus the linear term of a lap is the identity and the quadratic coefficients add. In $b$ coordinates $Q_{i,s}(0)=2439s/(286a_i)\ne0$ (sum the eight ratios). So $Q$ is polynomial. Since $F_iJ_i=F_i$ and $F_i P_i^s=P_{i+1}^s F_i$, subtraction and the quadratic difference formula give
$$
 q_{i+1,s}=q_{i,s}\,a_i Q_{i,s}(J_i(b_i)),\qquad
 Q_{i,s}(J_i(b_i))=\frac{b_{i+8s}+b_i+r_i}{(b_i+r_i)^2}.    \tag{9}
$$
The orbit grows at equal phase, so no quotient being divided out here is zero. In particular (8) is exactly $(11/16)q_{i+1,1}/q_{i,1}$ at $i=8k+4$. We use neither a descent in $q$ nor integrality of the multiplier.

Here are the factorization and good-prime details. No nonzero real periodic point exists, by strict increase of the normalized real coordinate at every nonzero step. Every nonzero complex periodic point has only nonreal intermediate values, since real inputs stay real. For any such intermediate $z$,
$$
 |F_i'(z)|=\frac{|2z+r_i|}{a_i}>
 \frac{|2\operatorname{Re}z+r_i|}{a_i}
 =\frac{|\operatorname{Im} F_i(z)|}{|\operatorname{Im}z|}.
$$
Multiplication around the orbit gives multiplier modulus strictly greater than one. This elementary proof works for every iterate. Thus the nonzero roots of the displacement are simple, zero is double, and the monic polynomials $E_{i,d}$ of nonzero exact lap period $d$ satisfy
$$
 Q_{i,s}=\operatorname{lc}(P_i^s)\prod_{d\mid s} E_{i,d},\qquad
 d_s=\deg E_{i,s}=256^s-2-\sum_{j\mid s,\ j<s}d_j .          \tag{10}
$$
Group roots by least period and divide inductively to obtain rational coefficients. Here $d_1=254$ and $d_s\ge3$ by bounding the proper-divisor degrees by $\sum_{l\le s/2}256^l$ for $s>1$.

Fix a finite list closed under divisors. Let $W$ contain $S=\{2,11,13\}$, primes of denominators, of leading and nonzero constant coefficients needed for (10) to reduce with unchanged degrees and no zero root of $Q$, and of cleared Bézout identities separating different $E$ at a phase. Exclude also primes of numerators and denominators of all nonzero displacements of the critical inputs $-r_i/2$ over the selected iterates. Real nonreturn shows these exclusions are finite. Additional fixed primes are harmless. Define $A_{i,s}$ as the positive product of prime powers off $W$ of $E_{i,s}(J_i(b_i))$.

If $p^f\parallel A_{i,s}$, $z=J_i(b_i)$ has exact lap period $s$ modulo $p$ by (10); a smaller least period would divide $s$ and violate the coprime reductions. Its displacement has order exactly $f$, and the cycle avoids zero and critical points. The two distinct inputs $b_i,z$ have the same successor. A state on a cycle has just one periodic predecessor, so $b_i$ was not periodic. With phase included, the first cycle entry is $i+1$, of least row period $8s$. Secants along the cycle are units for the return comparison, starting at $z$; hence the $8s$-row difference has order $f$ at **every** subsequent cut. There was no earlier zero of denominator or label at $p$ since it would persist. There is no derivative hit from $i$ onward. Entry time and period give disjointness among all rows and selected periods. In particular this power contributes exactly $f$ to the new quotient order in (9) and was absent from $q_{i,s}$ (the starting state did not return). Everything here holds off $W$ on captured tails too, interpreting the label formula rationally.

**Control against prescribing individual primes.** Any compatible finite set of such exterior tests at finite depths is a condition on residues of the seed at primes away from $S$, since all divisors are units there. Keep any one realizing set of residues fixed. CRT combines them with either finite unit words or a continuing word followed by capture at any prescribed decision, and with any sufficiently long guarded pair word. This preserves the exterior tests exactly (include one more digit for an exact order). The latter replays are integer quadratic replays, **not** ordinary greedy replays after capture. Neither construction fixes an infinite common seed. See §6 for a shared prime-power example.

### 3.3 The height assertions do not separate the tails

[PROVED — PAPER] For clarity we verify the fixed-polynomial estimates used in the control, independently of the separator. Write $\operatorname{sf}(m)=\prod_{v_p(m)\ \mathrm{odd}}p$ for $m>0$. For a fixed nonzero rational polynomial $f$, finite prime set $W$ and either integer tail on $O$,
$$
             \sum_{p\in W}v_p^+(f(b_i))\log p=o(H_i).          \tag{11}
$$
Here $v_p^+=\max(0,v_p)$; finitely many exact zeros of a fixed nonzero polynomial are immaterial. For fixed finite menus of algebraic targets $\beta$ at each $p$, fix embeddings and choose the largest positive precision at an integer $X\to+\infty$. Their sum in natural log units is at most $(1+o(1))\log X$: use the coordinate forms at infinity, $(X_1-\beta X_2,X_2)$ at $p$ for a positive maximum, the coordinates otherwise, on $(X,1)$. At a noncontributing prime the product is at most one. The product over places is thus at most $X$ times the exponential of minus that sum. Excess by any fixed positive fraction of $\log X$ places the vectors on finitely many proper rational subspaces by the fixed-form theorem in §7. Each line meets $(X,1)$ at most once; there are only finitely many menus of maximizing choices.

Now pull $f$ back through a **fixed** $l$ preceding rows. For a given target the composition has root multiplicity at most two: after a critical input, the output $-r^2/(4ag)$ has negative order at a prime of $a>1$ since $(r,a)=1$, at most $-3$ if that prime is 2. Negative order then changes by $v\mapsto 2v-v_p(ag)$, precluding another critical input, whose order is at least $-1$. This argument applies also to general rows of (1). The pulled-back polynomial has multiplicities at most $2\deg f$. At each prime, at most one distinct root can be closer than the maximum of the finitely many pairwise separation orders; all other contributions and leading coefficients cost $O_l(1)$. Applying the preceding bound at $b_{i-l}$ gives limsup in (11), divided by $H_i$, at most $2\deg(f)2^{-l}$ by (2). Only now let $l$ increase. There are just eight phases at each fixed depth, and no uniformity in depth, field or menu was used.

Apply (11) to $E_{i,s}(-X-r_i)$ for fixed $s$. Its real log size is $d_s H_i+O(1)$ at $X=b_i$, so $\log A_{i,s}=(d_s+o(1))H_i$. Clear the fixed rational denominators, included in $W$, obtaining a polynomial of degree $d_s\ge3$ without multiple roots. Write its nonzero integer value as $uY^2$ with signed squarefree $u$. Then $\log|u|\le\log\operatorname{sf}(A_{i,s})+\sum_{p\in W}\log p$. The hyperelliptic bound in §7 gives $\log H_i\ll_s 1+\log|u|$ with fixed coefficients, hence $\log\operatorname{sf}(A_{i,s})\gg_s i$. In particular, both growth conclusions really are shared by U and P. Neither is used to infer how a product reduces modulo 2197.

### 3.4 Removing the excluded primes without leaking the missing digit

[PROVED — PAPER] At $i=8k+4$ we have $C_k=11 Q_{i,1}(J_i(X))$. By (10), outside $W$ its prime powers are exactly $A_{i,1}$. On **both** tails $v_2(C_k)=-8$: $X,Y$ are odd, $(X+11)/16$ is odd. Also $v_{11}(C_k)=1$ because $X,Y\equiv9\bmod11$. At 13 the denominator in (8) is a unit on both late tails. We claim that for every fixed $p\notin S$, $v_p(C_k)$ is eventually constant, possibly nonzero. It would be incorrect simply to assume all excluded primes disappear.

Indeed, if $X$ ever hits zero modulo $p$, it stays zero and (8) is a unit thereafter. A zero of $X+11$ also leads to zero. Otherwise the phase-four sequence eventually cycles modulo $p$ under $P_4$ since divisors are units. If the numerator vanishes on that cycle at a state $x$, then $P_4(x)=-x-11=J_4(x)$ and $P_4(J_4(x))=P_4(x)$. Hence the next state is fixed, so on the cycle $x=J_4(x)=-11/2$. In particular if the cycle is not this fixed critical residue, the valuation is eventually zero. On the critical disk the first secant numerator is zero modulo $p$ for any two inputs there; the rest of the lap is integral at $p$. Thus iteration raises precision by at least one at each lap. The successive differences tend to zero $p$-adically and the sequence converges to a fixed point $\alpha$ (equivalently, its digits stabilize one after another). The limit of (8) is $11(2\alpha+11)/(\alpha+11)^2$, nonzero: the rational number $-11/2$ is not fixed in characteristic zero by real nonreturn. Valuations therefore stabilize. This argument even allows extra primes not required by the factorization.

Taking the product of all the stabilized contributions in $W\setminus\{13\}$, there is a fixed positive rational $c$ with $v_{13}(c)=0$ such that on a late suffix
$$
          C_k=13^{h_k}c\,A_{8k+4,1},\qquad h_k=v_{13}(C_k)\ge0. \tag{12}
$$
Here $h_k$ is local to (12), not a pair digit. Positivity rules out a varying sign. The constant may depend on the orbit and $W$; it is **not** assumed known or common to two seeds. On P, (8) gives $h_k=0$ and $R_k=c^{-1}\bmod2197$ eventually. On U large $h_k$ are allowed. It remains to rule out stabilization **after** removing them.

### 3.5 Unit graph certificate, with all flip depths allowed

[PROVED — PAPER] Suppose on U that $R_k$ were eventually constant. Then there is a single unit $d\bmod m$, $m=13^3=2197$, such that eventually
$$
              C_k\bmod m\ \in\ \{d,13d,169d,0\}\bmod m.       \tag{13}
$$
This is a relaxation: if $h_k=1,2$ it checks only two, one digits of the unit respectively, and if $h_k\ge3$ it checks none. The following finite certificate proves even this relaxation impossible for an ordinary growing U.

[EXACT COMPUTATION] A phase-four state $x\bmod m$ determines three successive 13 symbols (phases 4,0,4) by §2.2. The complete table, also obtainable by lifting one digit at a time, is

|$x$|126|838|971|1215|1348|2060|2190|2193|
|---|---|---|---|---|---|---|---|---|
|symbols|9,4,9|6,11,6|9,4,6|6,4,6|9,11,6|6,4,9|6,11,9|9,11,9|

Join $x$ to $y$ when the last symbol at $x$ equals the first at $y$ (32 possible edges). Retain the edge only if $11(x+y+11)(x+11)^{-2}\bmod m$ is in (13). For each of the $2028$ units $d$ repeatedly delete edges whose tail has no incoming edge or whose head has no outgoing edge. The entire nonempty output is

|$d$|edges left|
|---:|---|
|678|$1215\to1215$|
|1276|$838\to838$|
|2030|$126\to126$|
|2056|$126\to1348\to2060\to126$|
|2108|$2193\to2193$|

Reproducible finite algorithm: for each $x=0,\ldots,m-1$ test three times in succession against $(6,9),(4,11),(6,9)$. At remaining precision $13^b$ do the first three rows modulo $13^b$ using unit inverses, then take the last input times its shifted value, divide exactly by 13 and reduce modulo $13^{b-1}$. Reject at the first disallowed input. Loop over the resulting ordered pairs and $1\le d<m$, skipping multiples of 13, with the edge test above. The verifier's function **graph** cross-checks the flat enumeration against recursive lifting and asserts the entire pruned edge dictionary, not only the counts.

[PROVED — PAPER] On a right-infinite path the edges occurring infinitely often survive every deletion: each has a predecessor and successor occurring infinitely often by finiteness. After finitely many steps only these recurrent edges occur. Each displayed graph forces an eventually periodic stream, of lap period 1 or 3. Equal future symbols to every depth imply equal input integers: their difference is divisible by $13^j$ for every $j$ by the exact one-digit loss. In particular $b_i=b_{i+8l}$ for a late phase-four cut and $l=1$ or 3, contradicting strict growth. Thus (13) fails, proving the equivalence in §1.

**What this buys.** In any U, infinitely many $A_{8k+4,1}$ are not 1 modulo 2197. Each such row needs at least one exterior $p^f\not\equiv1\bmod2197$ and these primes are distinct by entry time. More strongly, for every fixed unit residue the products must leave it infinitely often. [REFUTED] Pairwise coprimality, exact entry periods and even growth of squarefree parts do not themselves establish stabilization. [OPEN] Controlling this *cross-row residue sequence* independently, or excluding U some other way, is still required. No assertion about separation by every individual period $s>1$ is needed or made.

### 3.6 A quantitative U-only restriction

**Control first.** P has an infinite constant run by (12), even if it spent a long initial interval in unit blocks. The following bound is deliberately false there.

[PROVED — PAPER] On U let $m_k$ be the length of the constant run of $R$ starting at $k$ (not necessarily the beginning of a maximal run). Then
$$
                         m_k=o(H_{8k+4}) .
$$
Indeed take $k$ after the stabilization of the auxiliary factor $c$ in (12). A run of length $m_k$ supplies a path of that many edges for one $d$ in (13). The pruning algorithm stabilizes after at most 32 strict deletions in rounds, since there were at most 32 edges. After $t$ rounds every edge at distance at least $t$ from both ends of the path is still present, by induction using its neighbors. Thus if $m_k>67$, the central $r=m_k-64$ edges follow a cycle of length $l\in\{1,3\}$. From $i=8(k+32)+4$, comparison with the shift by $l$ laps gives at least $2(r-l)$ equal consecutive 13 symbols: each matching state supplies the first two symbols at its lap. Consequently
$$
  2(m_k-64-l)\log13
   \ \le\ v_{13}(b_{i+8l}-b_i)\log13
   \ \le\ \log(b_{i+8l}-b_i).
$$
The last estimate alone is elementary and finite. For the sharper asymptotic estimate apply (11) to the two **fixed** nonzero polynomials $P_4^l(X)-X$ at the single place 13. The middle expression is $o(H_i)$, and $H_i/H_{8k+4}$ tends to the fixed constant $2^{256}$ by (2). This proves the assertion, including bounded runs. This refinement, unlike the qualitative separator, uses the classical fixed-form theorem. It gives no effective cutoff for all U and no upper bound independent of the starting height.

## 4. O3 — global competition on ordinary high tails

Here (1) has arbitrary heads and fees, not necessarily cycle $O$. A **slot** is $n_i$ or $D_i$. Put
$$
 J=N+\lfloor N/8\rfloor,\quad R_N=\frac{N\log N}{\log\log N},
 \quad U_X=\gcd\left(X,\prod_{Y\ne X,\ 0\le\mathrm{row}(Y)\le J}Y\right),
 \quad V_X=X/U_X .
$$
Slot inequality in the product means different positions, even if values coincide. Write $\operatorname{rad}X=\prod_{p\mid X}p$. Rates below are asymptotic for a fixed ordinary infinite trajectory unless the finite models are specified.

### 4.1 Exact additive tests and what they charge

[PROVED — PAPER] At input order $E=v_p(b)>0$ one has $p\nmid a$ and $v_p(n)\ge\min(E,v_p(r))$, so $g\mid n^2$. Eliminating $b_{i+1}$ from (1) gives
$$
 a_i(n_i^2/g_i)+r_{i+1}=a_{i+1}(n_i+n_{i+1}),\qquad
 r_i\mid b_i^2+a_i g_i r_{i+1}.                             \tag{14}
$$
For the second congruence multiply $a_{i+1}\mid b_{i+1}+r_{i+1}$ by $a_i g_i$ and use $a_i g_i b_{i+1}=b_i(b_i+r_i)$. If $E'=v_p(b')<E$, then $v_p(n)=E$: unequal orders of $b$ and $an$ make the gap order the smaller, leaving output order at least $E$. Thus a drop costs $v_p(g)=2E-E'\ge 2(E-E')$. A gap hit at positive input order always pays at least one digit; a head visit requires **zero** denominator order. If a label first supplies $p$ at a unit input, $p\nmid r_i g_i$ and its full order enters $b_{i+1}$. These facts do not apply to a general derivative hit.

For the latter set $(U,V)=(-r_i^2,4a_i g_i)$ at $i+1$ and iterate
$(U,V)\mapsto(U(U+r_jV),a_jg_j V^2)$ from $j=i+1$ to $t-1$. Without inverting any fee one has
$$
        D_i^2\mid V b_t-U,\qquad
        (D_i^2,r_t)\mid U^2+a_tg_t r_{t+1}V^2.               \tag{15}
$$
The first difference starts at $D_i^2$ and multiplies by $Vb_j+U+r_jV$; substitute in (14) for the second. Thus at a first gap hit of a derivative prime with $a_tg_tV$ a unit there, the outgoing gap is fixed modulo the common power. Combining independent such tests by CRT can leave at most one $0<r_{t+1}<2a_{t+1}$ once the modulus reaches $2a_{t+1}$. At nonunits one must use the cleared identity. Neither formula prescribes a first hit.

### 4.2 The joint radical input, with its quantitative room for further deletion

[PROVED — PAPER] We rederive the R13-O input so the hypotheses and the room in its exponents are explicit. Two distinct slots at $i\le j$ in $[N,J]$ are scaled to
$Z_{i,\theta}=b_i+\theta r_i=k_X X$, with $(\theta,k_X)=(1,a_i)$ for a label and $(1/2,1/2)$ for a derivative, and similarly $Z_{j,\eta}=k_Y Y$. Put $d=j-i,\ m=2^d$,
$$
 c_{ij}=\prod_{t=i}^{j-1}(a_tg_t)^{-2^{j-1-t}},\qquad
 1+\Lambda=\frac{Z_{j,\eta}}{c_{ij} Z_{i,\theta}^m}.
$$
Uniformly on the block, for some $c_0>0$ and all sufficiently large $N$,
$$
                 0<|\Lambda|<\exp(-c_0 2^N).                \tag{16}
$$
Indeed $u_t=r_t/b_t$ gives the exact real identity
$$
 m^{-1}\log(1+\Lambda)
 =\sum_{h=0}^{d-1}2^{-h-1}\log(1+u_{i+h})
    -\log(1+\theta u_i)+2^{-d}\log(1+\eta u_j).
$$
For $d=0$ the coefficient of $u_i$ is $\eta-\theta\ne0$; for $d>0$ and $\theta=1$ it is $-1/2$. Errors are $O(e^{CN}/b_i^2)$. For $d>0,\theta=1/2$ the first-order cancellation leaves
$$
 \frac{-r_i^2+\kappa a_i g_i r_{i+1}}{8b_i^2}
 +O(e^{CN}/b_i^3),\qquad
 \kappa=4\eta\ (d=1),\quad \kappa=2\ (d>1).
$$
This uses $\tfrac12\log(1+u)-\log(1+u/2)=-u^2/8+O(u^3)$ and $u_{i+1}=a_i g_i r_{i+1}/(b_i^2(1+u_i))$. Terms from $i+2$ on cost $O(e^{CN}/b_i^4)$ by (2), or $x_{i+2}>x_i^4/8$ and increasing $x$. The integer numerator is nonzero modulo $a_i>1$ by coprimality. All errors are smaller than half the minimum leading magnitude eventually; $m\le2^{N/8}$ preserves the claimed smallness on exponentiating.

Suppose two slots have deletions $X=U V$, $Y=U' V'$ with $\log U,\log U'\le 2^{5N/8}$. Then
$$
 \Lambda=\gamma\prod_{p\mid VV'}p^{e_p}-1,\qquad
 \gamma=\frac{k_Y U'}{c_{ij}(k_X U)^m},\quad
 e_p=v_p(V')-m v_p(V).
$$
Omit zero exponents and a unit base 1. Here $h(\gamma)=O(2^{3N/4})$ for rational logarithmic height $h(u/v)=\log\max(|u|,|v|)$ in lowest terms, since $h(c_{ij})=O(N2^d)$. Also $\log\max(3,|e_p|)=O(N)$ by (2). With $l$ surviving primes, Matveev in §7 gives
$$
 -\log|\Lambda|\le C^{l+1}(l+1)^5(1+N)2^{3N/4}
                   \prod_p\max(1,\log p).
$$
The product is over the surviving primes. There is a nontrivial factor by (16); a single rational power also obeys this loose estimate by comparing the base or its inverse with 1. Combining with (16), absorbing the polynomial in $l+1$ into an exponential,
$$
       \sum_p\log(C_1\max(1,\log p))\ \ge\
           (\log2)N/4-O(\log N).                             \tag{17}
$$
For $W'=\sum_p\log p$ large, $l!\le e^{W'}$ implies $l\ll W'/\log W'$ by the last half of the factorial. Concavity bounds the left side by $l\log(C_2W'/l)\ll W'\log\log W'/\log W'$. First $W'\gg N$ by the trivial linear bound, then $W'\gg R_N$ (if $W'>N^2$ this already holds). Since $W'\le\log\operatorname{rad}V+\log\operatorname{rad}V'$, there is a $\delta>0$ such that
$$
 \boxed{\ \text{except at most one slot in both types combined, every }
 X=UV,\quad \log U\le 2^{5N/8}
 \ \Longrightarrow\ \log\operatorname{rad}V\ge\delta R_N.\ }   \tag{18}
$$
The exception is to the universal statement, not a new exception for each deletion.

Here is the overlap estimate. On one row $(n_i,D_i)\mid r_i$. Earlier labels divide $b_j\prod_{i\le t<j}g_t$ at a later row $j$ and the gcd of $b_j$ with either slot divides $r_j$. These pairs cost $O(N)$ each in log gcd. An earlier derivative at $h$ against a later slot at $t$ gives a divisor of $U+r_tV$ or $2U+r_tV$ in (15). Neither vanishes: the critical image cannot reach $-r_t$ or $-r_t/2$ by the negative-order calculation in §3.3. Their log absolute sizes are $O((h+1)2^{t-h})$ by doubling the log norm and adding $O(j+1)$ at each step. For earlier derivatives before $i/2$ use their own sizes, then the defects up to $i$, and forward from $i$ to $J$. Since the gcd against a product divides the product of the pairwise gcds,
$$
 \log U_X\ll N^2+(N+1)(2^{i/2}+2^{J-i})=o(2^{5N/8}).         \tag{19}
$$
Any prime in $V_X$ has order in $X$ strictly larger than the sum of its orders in all the other prefix slots. Thus these supports are pairwise disjoint, though not necessarily first occurrences. Equations (18)–(19) leave room for a further deletion of log size $o(2^{5N/8})$ on top of the full overlap.

### 4.3 A fee-adjusted modulus for the actual additive carries

[PROVED — PAPER] For $l\le T$, any $B\mid b_l$ positive, define
$$
 G=\prod_{l\le t<T}g_t,\qquad K(B;l,T)=B^2/\gcd(B^2,G).
$$
Then for **every** $l\le t\le T$,
$$
 (a_t,K)=1,\quad \operatorname{rad}K\mid b_t,\quad
 x_t\equiv x_l\bmod K,\qquad
 n_t\equiv x_l+r_t/a_t\bmod K.                               \tag{20}
$$
Rational congruences here use only unit denominators. In fact $K\mid b_t^2$. To see this, for $p^e\parallel B$ put $F=v_p(G)<2e$ (otherwise nothing to check), $f_j=v_p(g_j)$, $E_j=v_p(b_j)$. The drop inequality gives $2E_j\ge2e-\sum_{l\le h<j} f_h>0$. Hence each $a_j$ is a unit and for $j<T$ the strict inequality $f_j<2E_j$ gives $v_p(r_j)=f_j$. Now
$$
         x_{j+1}-x_j=b_j^2/(a_jr_j)
$$
has order at least $2e-F$. Sum and use $n_t=x_t+r_t/a_t$. In particular the modulus loses at most the **actual fee log**, not twice the size of a guessed discarded prime list.

For any $l\le u<v\le T$ we obtain the exact test
$$
 K\mid n_v-n_u\quad\Longleftrightarrow\quad
 K\mid a_u r_v-a_v r_u.                                      \tag{21}
$$
If $K>2a_u a_v$, this is equivalent to $(a_u,r_u)=(a_v,r_v)$, since the ratios lie in $(0,2)$ and are reduced. No assumption of independent label residues is then valid.

**Exponential survival against head recycling.** For a label $X=n_i$ in the block take
$$
 B_i=V_X/\gcd(V_X,g_i)\mid b_{i+1},\quad K_i=K(B_i;i+1,T).
$$
With $T=\lfloor 2^{5N/8}/N\rfloor$ we have $\log G=O(T+1)$ by (2). The part $B_i/\gcd(B_i,G)$ has support in $\operatorname{rad}K_i$ and costs at most $\log U_X+\log g_i+\log G$ to obtain from $X$. By (18)–(19), on all but at most one label,
$$
 \log\operatorname{rad}K_i\ge\delta R_N,\qquad
 \log K_i\ge 2\log n_i-2\log U_X-2\log g_i-\log G
            =2H_i+o(2^N).            \tag{22}
$$
The $K_i$ have disjoint prime supports. From $i+1$ through $T$ the surviving primes cannot enter **any head**. They might enter a gap with a payment too small to clear them. By (2) the bound $K_i>2a_u a_v$ holds uniformly for $i+1\le u<v\le T$. Thus a congruence of two future labels at this retained precision recovers the entire reduced row pair, even when some of the underlying primes have been paid at lower orders.

There is a useful trade. For each fixed $0<\epsilon\le1/4$ the same conclusion holds through $T=\lfloor2^{(1-\epsilon)N}\rfloor$ with $O_\epsilon(1)$ exceptions and $\delta_\epsilon>0$. Partition the original block into intervals of diameter at most $\epsilon N/4$. Within each, in the proof of (17) allow $\log U,\log U'\le2^{(1-\epsilon/2)N}$. Then $h(\gamma)=O(2^{(1-\epsilon/4)N})$ and the linear term on the right of (17) becomes $(\epsilon/4)N\log2$. At most one exception per interval results. Keep (19) for the **whole** original prefix; it and the log fee charges fit this budget. In both versions the surviving sets may depend on the horizon.

### 4.4 One more digit and the two different clocks

[PROVED — PAPER] Suppose $\mathcal P$ is a set of retained label primes dividing $b_l$ and avoiding all $r_t,g_t$ from $l$ through the time under study. Write $e_p=v_p(b_l)$, $D_*=\prod_{\mathcal P}p$, $M_*=\prod_{\mathcal P}p^{2e_p}$. At each prime the denominator order stays exactly $e_p$, because the gaps are units and so are the labels. For $l\le u<v$,
$$
 x_v-x_u\equiv x_l^2\sum_{u\le t<v}\frac{a_t}{r_t}
                         \pmod {p^{2e_p+1}}\quad(p\in\mathcal P).       \tag{23}
$$
Indeed $x_t\equiv x_l\bmod p^{2e_p}$ by (20) applied at this prime, so replacing $x_t^2$ by $x_l^2$ costs order at least $3e_p\ge2e_p+1$. Sum $x_{t+1}-x_t=(a_t/r_t)x_t^2$. Consequently
$$
 x_v\equiv x_u\bmod M_*D_*
 \quad\Longleftrightarrow\quad
 D_*\mid\operatorname{num}\left(\sum_{u\le t<v}a_t/r_t\right).         \tag{24}
$$
The numerator is reduced and **strictly positive**. For equal gap ratios the same test holds for $n_v-n_u$; if $M_*>2a_u a_v$, equality of the ratios is already necessary for a label return. Thus retaining a prime forces a common low part of the label, but the very next digit need not return.

### 4.5 Bounded-high: all-time retention, not an all-time expense

[PROVED — PAPER] Take $\sup a_i=H<\infty$ with heads at least 43 infinitely often. Discard from the dominant supports the primes of $2b_0$ and all primes $\le2H$. This costs a fixed log amount for the whole block because of disjointness. On each nonexceptional slot, at least $\delta R_N/2$ remains for large $N$. None of these primes, from **either** slot type, can ever be a head, gap or fee prime. Thus forcing future use of even one such prime in those quantities would indeed close this branch, but is not a consequence of a mere shortage of primes. A label base is new relative to earlier labels: any earlier occurrence would persist and force a gap hit at this label. It stays in the denominator at full order and cannot mark a later label or derivative. A derivative base may have other derivative hits or become a label later; (15) restricts these and does not charge a fee for dormancy.

Pool the retained label primes at $l=J+1$. Then $\log D_*\gg NR_N$ and (23)–(24) apply forever. Put $L=\operatorname{lcm}(1,\ldots,2H)$, taking $H$ an integer cap. The positive integer $L\sum_{u\le t<v}a_t/r_t$ is at most $LH(v-u)$. Hence any joint return of the normalized denominator, or of the labels, modulo $M_*D_*$ requires
$$
                        v-u\ \ge\ D_* /(LH)\ \ge\ \exp(cNR_N)        \tag{25}
$$
for some $c>0$ and all large $N$. At precision $M_*$ the labels instead repeat exactly at equal row pairs by (21). A finite alphabet forces repeated pairs but **does not** force repeated next digits on that timescale. There are $D_*$ possible refinements of a fixed low residue, consistent with the lower bound. This argument does not assume the high word periodic.

**Retention balance.** For any $t$, with $G_t=\prod_{i<t}g_i$, one has the equality
$$
 H_t+\log G_t=\log b_0+\sum_{i<t}\log n_i.                            \tag{26}
$$
Every permanently retained label order is already counted once on the right; its persistence does not require a new copy at each row. In particular the product of the retained prime powers of all these different births divides $b_t$ after the births. Its log is bounded by $H_t$, not a surcharge on $H_t$. On bounded heads the right side has leading term $\lambda(2^t-1)$ plus $O(t+1)$, compatible with (2). An unconverted derivative is not a denominator factor at all. The exact fee, additive and next-digit tests show what would be needed for a contradiction; §5 gives a model in which none is demanded.

### 4.6 Unbounded heads: distinguish deletion of orders from deletion of bases

[PROVED — PAPER] Assume now $a_i\to\infty$. Equations (20)–(22) protect large **radicals from heads** to exponential time without requiring bounded head primes. For any fixed row $u$, its reduced pair can occur only finitely often on such a tail. This gives no uniform last repetition as $u$ varies. In particular a head-recycling rule requiring even all but $o(R_N)$ log radical of each of a positive fraction of the block's dominant label supports to reach later heads by the horizon in (22) is impossible.

For **gap or fee** recycling take $T'\ge J+1$ with $T'=o(NR_N)$. Remove from all $V_X$ the primes of $2b_0\prod_{t\le T'}g_t$, costing $O(T'+1)$ in total log radical. Since supports are disjoint, only $o(N)$ slots can lose $\delta R_N/2$ or more. A remaining label prime cannot have been in $b_i$ since it would pay at $i$; it is a birth, persists, and cannot mark a gap through $T'$ since a first such mark would pay. It therefore cannot mark another label or derivative there either. This does not prohibit earlier head or derivative occurrences. A positive fraction of labels cannot have all their dominant bases recycled to gaps by this deadline. We cannot extend this no-payment conclusion simply by deleting a small *order* of a high power as in (22).

For **both** types jointly, including derivative primes that can enter a head from a unit, the list of all primes of $2b_0\prod_{t\le T''}a_tg_tr_t$ costs $O((T''+1)^2)$ by (2). Thus for $J+1\le T''=o(\sqrt{NR_N})$ all but $o(N)$ slots retain $\delta R_N/2$ log radical avoiding the entire list. These horizons are nonempty since $R_N/N\to\infty$. If one also demands no short reuses after a derivative hit, the two defects in §4.2 for every distance at most $L$ through $T''$ cost $O((T''+1)^2 2^L)$ by summing their log bounds. The same result holds whenever this is $o(NR_N)$. No invertibility at paid primes is being inferred.

For the next digit, use the no-payment label pool through $T'$ at $l=J+1$, so $\log D_*\gg NR_N$. Uniformly for $l\le u<v\le T'$, the numerator in (24) is at most
$$
 (v-u)\max_{u\le t<v} a_t\,\prod_{u\le t<v}r_t
 \quad\text{with log at most } C(v-u+1)(v+1).
$$
Hence simultaneous next-digit return requires $(v-u+1)(v+1)\gg NR_N$; none occurs through $T''=o(\sqrt{NR_N})$. The statement for equal-ratio labels is identical, and unequal ratios cannot give the low return whenever $M_*>2a_u a_v$, in particular throughout this shorter window. This is a lower bound, not a deadline.

**Permanent alternative.** Even if all selected label orders persist forever, (26) accounts for them exactly, now with total log fee $O(t+1)$ and sum of the errors of the label logs $O((t+1)^2)$. The head budget $\log a_t+\log G_t\le t\log2+\log a_0$ is an upper bound on expenditure, not a lower bound on recycling. Growth to infinity need not introduce any new head base. If a derivative base later becomes a label, count it at that birth, not also at its earlier derivative hit. [OPEN] These identities do not prove that a fixed ordinary seed can implement retention or that it must eventually fail. The estimates not using eventual escape from a fixed row also hold with merely unbounded limsup.

## 5. Stronger pseudo-global countermodels

### 5.1 What is being modeled

[PROVED — PAPER] For **each** of two fixed infinite head words, one bounded above and everywhere $>42$, the other tending to infinity with successive ratios tending to 2 from below, we construct the following family. At stage $T$ there is one ordinary integer start for **all** rows $0,\ldots,T$ of that word. The active choices can be kept consistent under extension. For all sufficiently large $T$:

* The actual integers satisfy (1), the signed equality $a_i n_i=b_i+r_i$, $g_i=1$, reducedness, oddness, every internal identity (14)–(15), (20)–(26) wherever applicable, and the exact real transport, not just its leading coefficient.
* Different slots through $T$ are coprime outside 2, and the overlap of a slot with the **whole other product** divides 2. Every odd slot prime is outside the head alphabet and never reaches a head, gap or fee in the word. A label prime stays in the denominator; in this prefix an odd derivative prime never even marks another slot.
* Uniformly for **every** slot $X$ through $T$, and every divisor $U$ with $\log U\le2^T/4$,
$$
                 \log\operatorname{rad}(X/U)> 2^T/100.         \tag{27}
$$
  This strictly more than supplies (18) on every contained sufficiently late block, even with the overlap removed as well. There is no exceptional slot. Moreover $\log b_0(T)=\Theta(2^T)$. The prime witnesses for a label can include a prescribed fixed private prime for that row for all sufficiently late stages.

These are ordinary simultaneous prefix statements. To make the pseudo-global interpretation precise, take sequences of integers modulo equality for all sufficiently large $T$, with componentwise operations, divisibility and eventual inequalities. At each **standard** index take the class of the corresponding prefix values, filling finitely many undefined early entries arbitrarily. All the stated identities now hold together in one sequence model; assertions about gcd, radical and log bounds mean componentwise eventual assertions. In fact (27) is uniform before passing to this model. No compactness theorem for integer starts, infinite-field estimate or replacement of a rational input by its content is involved.

### 5.2 The two words and their legal active disks

Write $S_*=\{2,3,11,13,17\}$. Let $K_0$ be a multiple of 60 and $197\cdot196$. At even phases $O_i=2^e$ and at odd phases $O_i=p$ respectively use heads
$$
  a_i=2^{e+60u_i+K_0 m}3^{K_0 n},\qquad
  a_i=p^{1+K_0m}17^{K_0 n},\qquad m\ge0,\ n\ge1.             \tag{28}
$$
Here the exponents are placement parameters; $u_i=0$ except for the optional phase-2 switches in §6. Adjacent supports are disjoint. The residues modulo 11,13 and 8 match $O$; at 3 the two odd neighbors of an even head have product $-1$; at 17 every even head is a square (2 is a square modulo 17). These facts follow by reducing powers, with a head divisible by a tested prime treated as zero there.

**Bounded-high placement.** Each type has two positive log increments of irrational ratio by unique factorization. Nonnegative combinations meet every interval of any prescribed positive length sufficiently far out: modulo the second increment take a finite net of nonnegative multiples of the first. Such a net follows by pigeonholing a nonzero arbitrarily small rotation in one direction, then using successive multiples of that rotation. Add nonnegative multiples of the second increment to reach a distant interval. Fixed offsets, including $n\ge1$, do not matter. Take one head of each of the finitely many types in $[X,3X/2)$ for sufficiently large $X$. In the absence of switches the word can be periodic.

**Growing placement.** For $0<\eta_j\downarrow0$, $\eta_1<(\log2)/4$, take successive log increments in $[\log2-2\eta_j,\log2-\eta_j)$ at stage $j$. Start beyond the first thresholds for every type. Stay at that stage at least one step and until all next thresholds are passed; growth bounded below by $(\log2)/2$ makes each stage finite. Then $a_i\to\infty$, $a_{i+1}/a_i\to2^-$ and $\log a_i=O(i+1)$. In both placements $r_i=a_{i+1}<2a_i$.

**Lifting, including arbitrarily large prime powers.** At 11 and 13 use the simple blocks in §2.2, including the short initial 11 guard. Before the terminal head of order $h$, all divisors are units at the tested place. The required last input plus its gap must vanish modulo $p^h$. The preceding simple maps, having unit secants, lift the required residue to exactly one disk modulo $p^h$ in the chosen mod-$p$ disk: at each lift the next digit is multiplied by a unit. The last secant numerator is a unit too. The block loses $h$ digits and maps onto the ring by counting. For $p=3,17$ use two rows with heads $(a,B,c)$, $p^h\parallel B$. The equation for the input is $x(x+B)+ac\equiv0\bmod p^h$. There are simple nonzero roots mod $p$ by the neighbor products and $-1$ square mod 17. The same lifting proof applies. An initial 3-head simply needs $x\equiv-r\bmod3^h$. All these odd-prime derivative residues are units along the chosen paths.

At 2 an initial head of order $h$ uses $x\equiv a-r\bmod2^{h+1}$ and maps onto odds. For an odd-start pair $(a,B,c)$ with $2^h\parallel B$, $h\ge3$, require
$$
 x(x+B)\equiv a(B-c)\pmod {2^{h+1}},
 \quad\text{equivalently}\quad x^2\equiv-ac\pmod {2^{h+1}}.
$$
Here $B(x-a)$ vanishes modulo $2^{h+1}$ and $-ac\equiv1\bmod8$. From precision $j\ge3$ adding $2^{j-1}$ toggles the next square bit. Choose a valid disk modulo $2^h$; secant orders one and zero give net loss $h-1$ and the finite count gives onto odds. Derivative orders are exactly zero at even heads and one at odd heads.

Invert the chosen blocks at each place with the next unit input prescribed. Nesting determines compatible active paths to all finite precisions. Every $T$ therefore has a congruence on $b_0$ at these five primes ensuring all row divisions, unit inputs and outputs through the prefix. For example reserve at each place an extra digit beyond the total valuation of the divisors through a bounded number of look-ahead rows; taking a sufficiently precise residue of the chosen path works by the row difference formula. This costs $O((T+1)^2)$ in log modulus. Elsewhere divisors are units. The resulting ordinary labels are odd integers and units at $S_*$, so $g_i=1$ and the rows are reduced. Taking $b_0>3a_0$ makes the prescribed gaps greedy by (1).

### 5.3 Removing every pair collision at once

[PROVED — PAPER] With the word fixed, form the nonzero integer defects $U+r_tV,2U+r_tV$ of §4.2 from every $0\le h<t\le T$ with initial derivative at $h$. Their total log absolute size is
$$
 O\left(\sum_{h<T}(h+1)\sum_{t=h+1}^T 2^{t-h}\right)=O(2^T).
$$
For every prime outside $S_*$ dividing at least one of these defects, impose $b_0\equiv0\bmod p$ for now. Such a prime stays at zero in $b$ and is in **no** slot, since all gaps and divisors are units. At other exterior primes an earlier derivative cannot share a later slot by (15); an earlier label puts the prime into $b$ and precludes later marks. At a single row the two slots share only gap primes. The active derivatives and labels have the orders proved in §5.2. Thus $U_X\mid2$ even for overlap against the entire prefix. The optional 197 trajectory can replace the zero prescription there, since it has just the one derivative mark.

One can reserve **fixed label primes** even as future defect lists grow. Let $B_0(Z)=Z$, $B_{i+1}(Z)=B_i(Z)(B_i(Z)+r_i)/a_i$. After clearing the $S_*$ denominators, $B_i+r_i$ gives a nonconstant integer polynomial. It has prime divisors of its nonzero values outside any prescribed finite list: translate to make the constant $c\ne0$, take $M$ the product of the forbidden primes, and evaluate at $cMt$ after translation. Dividing by $c$ gives an integer $1\bmod M$ of absolute value eventually bigger than one. A prime divisor of that quotient works. For row $i$ choose a new such prime $p_i$ excluding $S_*$, 197, earlier choices, all defects through $i$, and all primes below any desired finite threshold, for instance $\log p_i>2^i+i^3+10$. Prescribe a corresponding seed residue. This gives a label mark, no earlier mark and no later one, regardless of the later word, by absorption at zero. In the stage-$T$ zero prescription exempt the first $m(T)$ of these primes and impose their own residues instead, where $m(T)\le T+1$ is maximal with $\sum_{i<m(T)}\log p_i\le2^T$. Then $m(T)\to\infty$ and the log cost stays $O(2^T)$. All ordinary CRT conditions are consistent. This prevents the example from relying solely on label primes drifting to infinity.

### 5.4 A counting proof of the strict radical bound on those same integers

[PROVED — PAPER] Set $L=2^T$. The combined CRT modulus $m_T$ has $\log m_T=O(L)$ by §§5.2–5.3. Use the least residue plus $m_T t$ with $e^L\le t<2e^L$. There are $\asymp e^L$ choices, and $L\le\log b_0\le C L$ for large $T$. For each position the slot is a strictly increasing function of the positive seed since every row map is strictly increasing. For all positions up to $T$, $\log X\le C' L^2$: iterate $b_{i+1}\le 2 b_i^2$ for fresh positive rows and use $2^T=L$. Constants do not depend on the position or the chosen seed.

A bad value would be $X=UV$ with $U\le e^{L/4}$ and $\operatorname{rad}V\le e^{L/100}$. There are at most $e^{L/4}$ choices of $U$, and $e^{L/100}$ possible integers for the radical. If it has $s$ prime factors, $s!\le e^{L/100}$ gives $s\le 4L/(100\log L)$ for large $L$: otherwise $(s/2)\log(s/2)>L/100$. Each exponent has at most $1+C'L^2/\log2\le L^3$ choices eventually. Thus even counting representations the number of bad values per slot is at most
$$
                  \exp\{(1/4+1/100+12/100)L\}=e^{0.38L}.
$$
Each costs at most one seed per slot. Since $2(T+1)e^{0.38L}=o(e^L)$, a single seed avoids **all** bad values. This proves (27), without assuming an asymptotic theorem uniform in changing seeds. For $J\le T$, $2^{5N/8}+\log 2<L/4$ eventually, so deleting the overlap and any additional cofactor within the R13-O allowance still leaves more than $\delta R_N$ log radical. In particular these are the actual prime powers of the exact shifted integers, not artificial lists assigned to slots after the fact.

### 5.5 A fixed-witness variant for derivatives and the precise limit

[PROVED — PAPER] If one wants a **fixed standard prime for every slot of both types**, there is a second variant. It permits derivative-to-slot returns beyond a chosen finite horizon, but never head, fee or gap use. For each position at $i$ prescribe any finite horizon $H(i)\ge\lfloor9i/8\rfloor$ (as large as desired). Use the same polynomial argument for $B_i+r_i$ or $2B_i+r_i$, excluding all earlier chosen primes, $S_*$, 197 and the defects through $H(i)$. Choose the new prime with log exceeding $2^i+i^3+10$. The resulting fixed seed residue marks exactly that position through $H(i)$: a different mark would involve a same-row gap, an earlier absorbing label or an excluded derivative defect. Prescribe these residues for all positions through $T$ at stage $T$, with the active conditions, **without** the zero prescriptions for the other primes. CRT suffices; take a growing positive start. For every contained block and each of its slots $i$, $J\le\lfloor9i/8\rfloor$. Thus its witness survives the full overlap and every allowed extra deletion and supplies (18) by itself. Supports of the resulting $V_X$ are disjoint by definition. No uniform bound on the size of $U_X$ is needed for this variant; the stronger $U_X\mid 2$ was proved for the first model. Different slots in the first model have disjoint odd support throughout the stage; overlap against the remaining product divides 2; the second fixes **both** kinds of witnesses across stages. These are different assertions.

**Why retention is not a contradiction in these models.** The first family has
$$
 \log b_i(T)=2^i\log b_0(T)+O(2^i),\qquad
 \frac{\log b_i(T)}{2^i\log b_0(T)}=1+O(1/\log b_0(T))
$$
uniformly for $i\le T+1$, since the errors $O(i+1)$ in a doubling step have summable normalized weights. In fact the exact log increments are $-\log a_i+\log(1+r_i/b_i)$, and the product and signed additive identities have no defect. This is a stronger test than matching only the leading growth with exterior contents. It is **not** (2) with one finite, fixed real $\lambda$ across all stages. At each fixed index the actual integers escape to infinity. Any family of arbitrarily long ordinary prefixes of a fixed word with bounded positive starts would have a constant-start subsequence and hence an ordinary infinite orbit, by determinism. Even a uniform finite upper bound for $2^{-i}\log b_i(T)$ at cuts tending to infinity would bound the starts, by the displayed estimate. A model with standard positive integer contents satisfying (1) and the exact order/greediness conditions at every row would already be the object sought. We have not constructed one. The missing arithmetic input is a reason tying retention or recycling to **one bounded initial integer**, not just to the exact local, additive, prime-cost and normalized growth tests on all finite horizons.

## 6. Stress tests and boundaries

### 6.1 Captured versus unit replays [EXACT COMPUTATION]

Use pair residue $63081551245\bmod2701987414016$ and $55\bmod127^2$ in both cases. The least CRT representatives are:

|13 residue mod $13^6$|start|$(b_4,b_{12})\bmod2197$|$(b_4+b_{12}+11)\bmod127^2$|$C_0\bmod2197$|
|---:|---:|---|---:|---:|
|0|173501631439000885794189|0,0|1651|1|
|2234067|113184371841396790007181|838,2060|1651|743|

The second residue reads $4,6,11,6,4,9$. Both paths have integer quadratic outputs through cut 13 and pair units. In both cases $b_4\equiv98$, $J_4(b_4)\equiv18\bmod127$; 18 returns under the phase-four lap, and no critical input at any phase returns in one lap modulo 127. With just period one and no optional exclusion of 127, it is a good prime: the other required coefficient checks follow from (10), the leading coefficient supported on $S$, and $127\nmid2439$. The value $1651=13\cdot127$ checks order one, not just divisibility. The displacement at cut 4 is a unit there and at cut 5 has order one. The verifier checks (9) by exact cross multiplication. This demonstrates simultaneous exterior entry with different 13 behavior; the first row of the table is not an ordinary $O$ seed, nor is the second certified indefinitely.

### 6.2 Absolute centers, not a minimum search [EXACT COMPUTATION]

For $B=63081551245$ the pair digits $h_0,h_1,h_2$ are $87536,2892,0$. With $k=2$ and parent $11,9,11$, the two locations from (4) in child order $6,9$ are $17808862127330701$ and $63081551245$. The second is the actual integer. The verifier checks both directions of refinement through four symbols and the moving cut (6) at lift indices $-1,1,19$. The unperturbed carry has 8305 bits and residue 155096 modulo 1000003; the equalities use the full integer. For the false word $4,6,4,6$ the target is $5802\bmod13^4$ whereas $B\equiv12985$ there. Exactly 2197 distinct high indices occur in (7), all the indicated coset. This rotation test uses the residues of a fixed integer; it is **not** a claim that this seed survives 2197 guarded laps.

### 6.3 Two ordinary high replays and actual fee losses [EXACT COMPUTATION]

The verifier gives the exponent tuples for a bounded repeating word and a strictly rising prefix. These are small finite test profiles satisfying the needed local congruences directly, not an assertion that their exponents all have form (28). It lifts backwards at $2,3,11,13,17$ with division digits reserved, and finds five different private exterior primes per slot by direct enumeration of seed residues modulo primes starting at 1009. Each such product exceeds $2^{32}\cdot100000$, hence after deleting **any** factor of size at most $2^{32}$ at least $100000$ of radical remains from these witnesses alone. All 16 slots of each replay are measured on the **same** integer start for that replay. The program verifies greediness, reduction, (14), short instances of (15), and (23) at full orders for the first label witnesses. It also tests (20) independently on reduced ordinary steps with nonunit fees. These finite checks do not implement the asymptotic counting proof of (27).

### 6.4 The 197 deadline control

[EXACT COMPUTATION] With the switched phase-2 residue in (28), the eight successive maps mod 197 give:

|input|$u$|output|derivative marks|zero denominators or labels|
|---:|---:|---:|---|---|
|93|0|165|phase 0|none|
|165|0|195|none|none|
|195|17|195|none|none|
|195|13|165|none|none|

[PROVED — PAPER] The offsets in (28) preserve exactly these residues since $196\mid K_0$ and $197$ is prime. The extra factor at phase 2 has even exponent divisible by 60 and does not disturb the other odd-prime or dyadic tests. Start at 93, enter 165 at cut 8, move to 195, hold for $w$ laps, then return to 165. The first phase-preserving return of the cut-8 residue is $8(w+2)$ rows later. Holding forever avoids it. One may take $b_0\equiv93\bmod197^2$ since the initial gap is $11\bmod197^2$; $2\cdot93+11=197$ gives exact depth one. Both profile placements and the simultaneous avoidance construction admit this prescription. [REFUTED] A uniform finite-prefix deadline for that particular return does not follow even with the radical and additive tests. This does not deny a period-dependent bound once on a specified periodic cycle, or a theorem using a fixed ordinary start. The lower bound (25) is for a different, pooled label modulus.

## 7. External-Dependency Reliability Table

The non-elementary inputs below are classical published theorems. Here are the precise specializations used; the linked statements were checked for their hypotheses. No external theorem is needed for the qualitative graph separator or the pseudo-global construction. **[CONDITIONAL — ...]** No conditional result is imported or counted toward the verdict.

|Input and status|Hypotheses checked and exact use|
|---|---|
|[Schlickewei, J. reine angew. Math. 288 (1976), 86–105](https://doi.org/10.1515/crll.1976.288.86), classical peer-reviewed result; formulation checked in [Bilu, Astérisque 317 (2008), Thm. 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5), an exposition|§3.3 and its application in §3.6. Fixed finite places of $\mathbb Q$ including infinity, normalized absolute values extended to algebraic numbers, $\lvert p\rvert_p=p^{-1}$. At each place two independent linear forms with algebraic coefficients in two variables. For any fixed $\epsilon>0$ integer vectors with product of all form absolute values below $\|\mathbf x\|_\infty^{-\epsilon}$ lie in finitely many proper rational subspaces. Forms have determinant one; vector $(X,1)$ has sup norm $X$. Finite choices at fixed pullback depth; no bound on exceptional heights or moving sets.|
|[Bérczes–Evertse–Győry, Publ. Math. Debrecen 82 (2013), 727–756, Thm. 2.2, (2.6)](https://publi.math.unideb.hu/paper/1797/download/10_5486_PMD_2013_5748.pdf#page=4), peer-reviewed|§3.3 only. $K=\mathbb Q$, places just infinity, field degree and absolute discriminant 1, finite norm product 1. Integral $f$ of degree $d\ge3$ with no multiple root, nonzero integer twist $u$, integers $X,Y$ satisfying $f(X)=uY^2$. For $H=\log\max(1,\lvert u\rvert,\|f\|_\infty)$ the stated bound gives $h(X)\le C_d\exp(50d^4 H)$, where $C_d$ depends only on $d$. Here $h(X)=\log X$ for $X>1$. No variable degree or varying field conclusion.|
|[Matveev, Izv. Math. 64 (2000), 1217–1269, II](https://doi.org/10.1070/IM2000v064n06ABEH000314), peer-reviewed; multiplicative form checked in [Luca–Oyono, Integers 13 (2013), A33, Thm. 2](https://math.colgate.edu/~integers/n33/n33.pdf#page=3)|§4.2 and its shorter-block variant only. Positive rational bases $\gamma_j$ in a real field of degree 1, nonzero integer exponents $b_j$, $B\ge\max(3,\max_j\lvert b_j\rvert)$, $A_j\ge\max(h(\gamma_j),\lvert\log\gamma_j\rvert,0.16)$. For $t$ terms and nonzero $\Lambda=\prod\gamma_j^{b_j}-1$, $-\log\lvert\Lambda\rvert<1.4\cdot30^{t+3}t^{4.5}(1+\log B)\prod A_j$. Use $\max(1,h(\gamma_j))$ and coefficient exponent 1 if present. Nonvanishing is proved in (16); no multiplicative independence assumption.|
|Elementary arguments and finite enumeration|CRT, valuations, elementary lifting by digit changes, polynomial division and Bézout, the imaginary-part multiplier inequality, factorial estimates, real Taylor bounds and finite counting are given above. Finite graphs and residue lists are reproducible, not an appeal to an external oracle.|
|Workspace baselines; **zero ES**|Internal reports supply notation, questions and comparison data, not independent refereeing. No ES invocation, theorem, conditional estimate, moving-target substitute or consequence of one enters any proof or computation. There is no conditional dependency to label as a proved result.|

## 8. Six-tier honesty classification

|Tier|Result|
|---|---|
|1. Full resolution|[OPEN] Erdős #282 Odd Greedy is not resolved.|
|2. Closing a full branch|[OPEN] Neither the ordinary infinite $O$ question nor bounded-high nor $a_i\to\infty$ is closed.|
|3. Excluding or constructing specified families|[PROVED — PAPER] Excludes U with eventually constant phase-four exterior product mod $13^3$, near-total rapid label-to-head recycling on the stated blocks, and too-early simultaneous extra-digit returns. Constructs high prefix/sequence models, not infinite ordinary starts.|
|4. New necessary condition|[PROVED — PAPER] Absolute carry and coset laws (4)–(7), stabilization of excluded exterior contributions, infinitely many nontrivial prime powers on U, fee-adjusted modulus (20), exponential head protection (22) and the positive-sum clock (24).|
|5. Equivalence and failed inference|[PROVED — PAPER] P iff $A_{8k+4,1}$ is eventually constant mod 2197 on a pair-reconstructed integer tail. [REFUTED] The proposed inferences “the shared entry/size properties alone distinguish U” and “exact finite addition and disjoint radical growth alone force payments”. The refutations have the scopes in §§3,5,6.|
|6. Finite calculation|[EXACT COMPUTATION] Branch inventory, captured control, shared 127, full carries, eight-state certificate, two high replays, fee steps and 197 switch. Execution checks these instances only; no formal verification or external acceptance is claimed.|

## 9. Reproduction

[EXACT COMPUTATION] From the workspace root, with assertions enabled and no bytecode writes:

~~~sh
python3 -B theory-exploration/round14/r14-O/verify_r14_o.py
~~~

Exit status 0, empty stderr. Exact stdout:

~~~text
P first: continue/capture/fail = 2/4/7 at both phases; max lag = 5
O2: shared exterior 127^1; P/unit C mod 2197 [1, 743]
O1: pair digits [87536, 2892, 0] absolute children [17808862127330701, 63081551245]
O1: lap carry bits 8305 mod 1000003 155096 rotation length 2197
O2: cube states [126, 838, 971, 1215, 1348, 2060, 2190, 2193] cores [(678, 1), (1276, 1), (2030, 1), (2056, 3), (2108, 1)]
O3: bounded 8 exact rows; seed bits 2466 private primes 80 largest 1693
O3: rising 8 exact rows; seed bits 2449 private primes 80 largest 1657
O3: fee-adjusted congruences 5646 nonunit steps 1745
197: enter, move, hold, return verified; finite checks only
~~~
