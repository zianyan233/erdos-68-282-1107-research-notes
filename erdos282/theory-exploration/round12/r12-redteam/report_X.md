SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Task 077 · R12-RT-X · Independent hostile audit

**Overall: FIXABLE as written. Tier 2: STAND with the local correction below.** I reject the displayed reasoning in the prose at **line 265**: the prescribed replacement can increase the product at a reciprocal real embedding by a factor exponential in the height, even on a genuine strict rational cell. This is not a harmless bounded error. A different choice of two forms proves the exact estimate with the original constants. I found no counterexample to (12) or to the bounded-$M_i/n_i$ exclusion. Neither closes the unbounded branch. Two scope qualifications matter: positive slack in §4.1 and the scaled-integral case in §6.4.

Line numbers refer to [the audited report](../r12-X/report.md), counting the SPDX line as 1. “STAND” on a downstream step means the implication checks out with its stated inputs; for (12) I supply the missing valid input here. “BROKEN” below is for an individual false estimate, not the theorem it was meant to prove. These are paper verdicts, not formal certification.

## Claim ledger

|Lines|Claim|Verdict|Decisive test|
|---|---|---|---|
|8–10, 14–45|Scope, notation and domains|STAND|Scaled **total** in (2); debit is not a cost.|
|49–60|Strict suffix and (3)|STAND|Last-skip contradiction; telescoping; cleared successor bound.|
|66–76|Clearing and (4)|STAND|Prime exponents, including plateaus.|
|78–91|Skip onset (5)|STAND|Strict before the integer cutoff; no endpoint loss.|
|93–100|Regime (6) and refinements|STAND|Exact log identity; limiting statements require the indicated growth.|
|104–110|No certified jump of length at least three (7)|STAND|Cleared older endpoint, strictly larger newer one.|
|112–121|Update (8), chain, numerical path|STAND|Reduction, not equal scaled numerators.|
|127–132|Adjacent cheap lock|FIXABLE|State $0<\varepsilon\le3/10$ explicitly; proof needs strict slack.|
|134–136|Extension gate and both endpoint traps|STAND|Fixed total, not any other rational in a closed interval.|
|140–160|(9)–(10), three checks, two-check failure|STAND|Third terminal error has the correct strict sign.|
|164–173|(11), doubling failure and actual prefix|STAND|Parity kills this rule, not switches by itself.|
|177–196|Fixed word, LCM, strictness, density|STAND|Both transition rows and initial margin checked.|
|198–211|Irrationality and exact cost limsup 6|STAND|Closest reciprocal works eventually, not at the first separator.|
|217–228, 344–346|Escape (12)|FIXABLE|One false intermediate bound at 265; repaired below without a new hypothesis.|
|230–234|Bounded branch, small exponent and cost consequences|STAND|After repair; arbitrary fixed seed via bounded enlargement.|
|240–245|(13), field and conjugation|STAND|One finite multiquadratic extension on the contradiction tail.|
|247–256|(14), normalization|STAND|Matches Evertse–Ferretti (1.1), including the outside norm.|
|258–263|(15), weighted poles|STAND|Absolute logs, not an unsigned sum of unweighted orders.|
|265|Replace only the **second** form wherever small; claimed product bound|BROKEN|Explicit strict cell below.|
|265–270|Small-value estimate and $8\tau$ conclusion|FIXABLE|Keep the smaller coordinate; replace the larger.|
|272–284|(16) and $41\tau$|STAND|Cross multiplication before cancellation; growth valid on every cleared rational orbit.|
|286–294|(17)|STAND|Half multiplicity at each common outside prime.|
|298–313|Grid, basis, first subspace application|STAND|Unimodular star change, correct local signs and strict margin.|
|315–324|Minimal relation, (18)|STAND|Signed ratios; coefficients fixed before bounding heights.|
|328–337|One power sequence, (19)|STAND|Bounded-degree roots and a second Bézout step.|
|339–341|Divergence of dyadic exponent orders|STAND|Fixed excluded places cost logarithmically, not linearly.|
|343–346|Dyadic contradiction|STAND|Threshold is in the normalized additive valuation.|
|352–357|Crowding and (20) input|STAND|Two seed copies, runner-up, strict threshold.|
|359–382|Spacing-three exclusion (21)|STAND|No inversion modulo $H$ and no disjointness assumption.|
|386–415|Sparse dichotomy and integrality (22)|STAND|Two-block lag is sufficient even under liminf.|
|417|Specialization to fixed $\kappa$|STAND|Conditional on the uniform single-step hypothesis.|
|421–429|Varying menu (23), constant-rate exclusion|STAND|Necessary, not sufficient; alternation and the mod-7 restriction survive.|
|433–435|Scaled X4|STAND|Read the whole first case under scaled integrality; unconditional reading false.|
|437|Record-prime corollary|STAND|Both strict order comparisons are needed by this proof.|
|439–450|Six tiers and remaining decision|FIXABLE|Retain tiers, append proof correction to the paper status.|
|452–473|Finite reproduction and disclaimer|STAND|Original output reproduced; independent checks below.|

## 1. Attack on the escape argument

### The failure and exact repair (265–270)

Write $A_\pm=\sum_{v\in S}\log^-|u\pm1|_v$, with $\log^- t=\max(0,-\log t)$. Replacing the second coordinate when $|u-1|_v<1$ changes the local sum by $\log|u-1|_v-\log|u|_v$. At a finite such place $|u|_v=1$. At a real embedding sending $u$ to $1/u$, the second term is **large and positive after negation**. The first term is small and negative. Positivity of the trace does not save this estimate.

Take $R=9/512$, $n=8$, $D=32$, $x=16\sqrt2/3$, $u=17+12\sqrt2$, $d=1$, $f=8$, $K=\mathbb Q(\sqrt2)$, $\mathcal P=\{2\}$. Here $1/64<R<1/49$, $u$ is a unit, $\mathcal B=0$, and $N_{K/\mathbb Q}(u-1)=-32$. The two real weights are $1/2$; at the unique dyadic place $|u-1|_v=2^{-5/2}$. With the literal “small” test $<1$, the **square** of the prescribed product is
\[
 u(1-u^{-1})/32=(u-1)/32>1,
 \qquad \exp(2(\mathcal B-A_-))=(1-u^{-1})/32<1 .
\]
The outside contribution vanishes. Even $A_->4\tau\log 8$. This is a local counterexample, not an infinite rational word. The lost log is $\frac12\log u$; powers of this unit exhibit unbounded loss (take $n=(u^m+u^{-m}-2)/4$, a positive integer for $m\ge1$, and $R=(1+1/n)/n^2$). Simply calling the reciprocal real deficit tiny does not justify that form choice.

**Replacement proof.** At $v$ with $|u\pm1|_v<1$, use $Z_1\pm Z_0$ and the coordinate of **smaller** absolute value at $(1,u)$. Else use both coordinates. These are independent over $K$ and form a finite menu at the fixed places. The change at a switched place is
\[
 \log|u\pm1|_v-\log\max(1,|u|_v)\le-\log^-|u\pm1|_v .
\]
Thus the sum on $S$ is at most $\mathcal B-A_\pm$ by the product formula; the outside term is $\le2\mathcal B$. If $A_\pm>4\tau L$, then $\mathcal L<-\tau L\le-(\tau/3)h(1,u)$ eventually by (15). Finitely many proper lines cannot contain $(1,u_i)$ infinitely often since $u_i\to\infty$. This works separately for either sign, including both kinds of real embedding.

For $p\mid f$ or $p\mid f+d$ the relevant numerator factor is coprime to $d$. The corresponding $(u\mp1)^2/u$ is integral, so $u$ is a unit there (a nonunit would give a pole). With additive valuation $w_v(p)=1$, twice $w_v(u\mp1)$ equals the order of the numerator factor **plus** $v_p(4)$. At 2 this adds 2, never subtracts 2. Weighting and summing gives the asserted $\mathcal P$-part bound $2A_\pm\le8\tau L$ separately. No change to $\tau$.

### Normalizations, reduction and forced gcd (49–60, 240–294)

* In the stated greedy windows, after removing 1 if needed, taking the entire tail starting at 2 overspends. A last skip $m$ leaves less than $m^{-2}$ but requires at least $1/(m+1)>m^{-2}$. A late skipped predecessor therefore supplies an ordinary strict suffix; $\Delta(n)<4/n^3<n^{-2}$ preserves it. Conversely the positive infinite tail forces strict nontermination under (1). Iteration about the fixed log $\log4$ gives (3); multiplying $n_h^3/n_{h+1}^2$ gives $n_0^2 B_i/n_i^2$, with summable relative errors. With $q\mid D^2$, $1\le W_iR_i<W_i/(n_i-1)^2$ gives $n_i\le M_i$. Thus $n_{i+1}\le M_{i+1}\le n_i M_i\le n_i^{3+o(1)}$. This proves the eventual $4L_i$ bound on **every** such rational orbit, without a growth constant.
* $x^2=n^2 f/(f+d)$ and $n-1<x<n$ give $u>2n-1$. Direct division gives $u+u^{-1}=2(n^2+x^2)/(n^2-x^2)=2+4f/d$ and both square identities. A finite menu of positive square classes places all late $x$ in one totally real field. Each embedding changes at most the sign of this particular $x$, hence sends $u$ to $u$ or $u^{-1}$.
* Put $\lambda_v=[K_v:\mathbb Q_p]/[K:\mathbb Q]$. At a nonunit the trace has absolute log growth exactly $|\log|u|_v|$ by unequal sizes; a finite unit gives no pole. For $p\notin\mathcal P$, $p\mid d$ implies $p\nmid 2d+4f$. At **every** place above it, $|w_v(u)|=v_p(d)$. A split pair can have opposite signs, but the absolute values add. In a ramified extension the discrete order is multiplied by the ramification index, canceled by $w_v=\operatorname{ord}_v/e_v$; $\sum_{v\mid p}\lambda_v=1$. A prime that cannot support such a pole in a smaller field simply cannot divide $d$ there. Thus $\mathcal B=\log d^\circ$, not twice or half that. At infinity the positive trace dominates both summands. The product formula now gives even $2h(u)\le h(2+4f/d)$; since $f\mid W_i$ by clearing $n_i^2 R_i-1$, and $d<4f/n_i$, the height is $\le\log W_i+O(1)$.
* I checked [Evertse–Ferretti, 2010, pp. 1–2, (1.1)](https://math.leidenuniv.nl/reports/files/2010-17.pdf#page=2) ([same paper](https://arxiv.org/pdf/1008.2340#page=2)). Their multiplicative height is $\exp h$, with weighted absolute values and local maximum. Taking logs gives the forms sum minus $r\sum_S\log\|\mathbf z\|_v\le-(r+\epsilon)h$. Moving $rh$ left gives exactly (14). The field, finite $S$, dimension and forms must be fixed, not the vectors. A finite choice independently at each of finitely many places is legitimate. No quantitative height threshold or assertion about exceptional curves is needed.
* Strictness gives $0<d_i/f_i=n_i^2R_{i+1}<4/n_i$. Reducing $n_{i+1}^2 d_i/(n_i^2 f_i)-1$ can only shrink the denominator. Also
\[
 (f_i+d_i)n_{i-1}^2 f_{i-1}=n_i^2 f_i d_{i-1}.
\]
Only $(f_i+d_i,f_i)=1$ is used. Both $f_i(f_i+d_i)$ and $f_{i+1}$ divide $n_i^2 f_i d_{i-1}$; they need not be coprime. Apply gcd times lcm outside $\mathcal P$, cancel $f_i^\circ$, and use the repaired estimates. The lower bound on $\log G^\circ$ is
\[
 L_{i+1}-L_i-8\tau(L_i+L_{i+1})-\tau L_{i-1}-O(1)
 \ \ge\ (1/2-41\tau)L_i-O(1).
\]
* At a prime of $G^\circ$, both relevant denominators are units. The valuation of $X-1$ is the sum for $u_i-1,u_i+1$, namely $v_p(f_i(f_i+d_i))/2$ in normalized additive units; that of $Y-1$ is $v_p(f_{i+1})/2$. Weight their minimum. Hence $\mathcal G\ge\frac12\log G^\circ>L/5$ eventually. Also $h(X)+h(Y)\le(4+8+o(1))L<16L$, and $\mathcal B(X)+\mathcal B(Y)\le(2+4)\tau L$. These margins are simultaneous on the contradiction tail.

### Both subspace applications (298–324)

1. If two grid values agree, positivity and $X,Y>1$ force nonzero exponent differences of opposite signs, yielding (18) within the grid bound. Otherwise all values are distinct, and only the origin gives 1. Set $z_0=0$ identically; do **not** introduce a free origin variable. If the pivot is not the origin, the row indexed by 0 is $-z_*$; subtracting it from the other rows recovers every remaining coordinate. Pivot 0 gives the identity. The determinant is $\pm1$ at every place, ties included.
2. Deleting a local minimum costs at most $N(\log^-|X|_v+\log^-|Y|_v)$. All monomial logs on $S$ together cost at most $(r+1)N\mathcal B$ by summing outside with opposite sign. Each difference costs at most its retained monomial size times the local triangle factor, totaling at most $r\log2$ in logs. Outside $S$ put $g_v=\max(0,-\log\max(|X-1|_v,|Y-1|_v))$. If $g_v>0$ both are units and factoring powers gives $\log\|\mathbf z\|_v\le-g_v$. If just one is close, there is **no** saving: the bound is $N(\log^+|X|_v+\log^+|Y|_v)$, also valid for poles. This proves the outside sum $\le N\mathcal B-\mathcal G$. There are no negative powers in this grid.
3. At $N=128$, $r=129^2-1=16640$, $\tau=10^{-10}$, the first coefficient is exactly
\[
 16N+(2r+1)N\,6\tau-r/5=-49999900157/39062500<-1.
\]
The vector height is at most $N(h(X)+h(Y))+\log2$, using the local maximum **once**, not once per coordinate. Thus a fixed $\epsilon$, e.g. $1/(17N)$ eventually, works. A fixed subspace contains infinitely many points and yields a nonzero relation: expansion cannot cancel every nonconstant formal monomial.
4. Minimize support among fixed-coefficient grid relations recurring infinitely, passing to that subsequence first. One term cannot vanish. For $Q=T_l/T_m\ne1$, $g_v>0$ implies $|Q-1|_v\le e^{-g_v}$: inversion of a local unit preserves distance to 1, including negative powers. Else we claim nothing locally. By the product formula $h(Q-1)\ge\mathcal G$, so $h(Q)\ge\mathcal G-\log2$. Two terms would fix $Q$, impossible.
5. For $s\ge3$, put $C_l=A_l T_l$. On the first $s-1$ coordinates $C_s$ is minus their sum. Deleting any one (in particular a largest) leaves a basis, by recovering the missing entry from that sum. $H=h((C_l)_{l\le s})\ge h(C_l/C_m)\ge\mathcal G-\log2-h(A_l/A_m)$ by the product formula. The coefficient costs are fixed **after** subsequence selection, not uniform over unknown relations. The full $S$ log product costs $\le sN\mathcal B+O_A(1)$; deleting maxima subtracts $H$ up to $\le N\mathcal B+O_A(1)$; the outside term costs $\le(s-1)N\mathcal B+O_A(1)$. Even the stated looser $3s$ works:
\[
 3(r+1)N\,6\tau=149769/39062500<1/10 .
\]
Thus $\mathcal L\le-L/10$ eventually and the shortened vector height is $\le H\le16NL+O_A(1)$. A further fixed relation among at most $s-1$ terms contradicts minimality. This really proves (18), not just containment in an unspecified algebraic set.

### The power sequence and prime supply (328–346)

From $u_i^{2a}=u_{i+1}^b$ positivity selects a unique real rational power at each step. For $u_i=u_B^{a/d}$ in lowest terms, $ma+nd=1$ gives $u_i^m u_B^n=u_B^{1/d}\in K$. Degrees are bounded by $[K:\mathbb Q]$ and heights by $h(u_B)$; equivalently the leading coefficient times the product of the conjugate maxima is bounded, hence so are all integer minimal-polynomial coefficients. Distinct $d$ give distinct roots. For $D_0=\operatorname{lcm} d$, the integers $D_0/d$ have gcd 1, so their Bézout combination gives $\gamma=u_B^{1/D_0}\in K$ by multiplying powers of the available roots. Thus $k_i\to\infty$; no monotonicity is needed. Every conjugate has modulus $\gamma$ or $\gamma^{-1}$, even if signs vary.

Solving (13) for $n_i$ and using $R_{i+1}=x_i^{-2}-n_i^{-2}$ gives $x_{i+1}^2=x_i^2(u_i+1)^2/(4u_i)$. Suppose $v_2(k_i)$ does not diverge. Some bounded value recurs; take the least recurring $s$ and discard the finitely many smaller occurrences. Fix $B'$ there and exclude dyadic places and nonunits of $\gamma,x_{B'}$. At any remaining divisor of $\gamma^{k_i}-1$ with $v_2(k_i)=s$, $u_i+1$ is a unit, so integrality of $n_i$ requires positive order of $x_i$. Starting from a unit, (19) therefore forces an earlier $u_h=-1$ in the residue field. The residue order $m$ divides $k_i$, but $m\mid2k_h$ and $m\nmid k_h$ force $v_2(m)=1+v_2(k_h)>s$.

This is not vacuous. At an excluded unit place take the fixed residue order first. Prime-to-$p$ powers preserve positive order, and $p$-th powering increases it strictly, then exactly by $\operatorname{ord}(p)$ above the threshold $\operatorname{ord}(p)/(p-1)$ by the unique lowest binomial term. The finite initial overshoot is fixed since $\gamma$ is not torsion. Excluded positive orders thus cost $O(1+\log k)$; nonunits give none. The identity embedding contributes positive log of order $k$ for $\gamma^k-1$, and other infinite places are bounded below in log eventually by the conjugate moduli. The product formula forces some nonexcluded positive order for every sufficiently large $k$. No primitive divisor is required.

At a dyadic place set $w=\operatorname{ord}/\operatorname{ord}(2)$, not the weighted log and not the unscaled discrete order. Exactly
\[
 w(n_i)=w(x_i)+w(u_i+1)-w(u_i-1),\quad
 w(x_{i+1})-w(x_i)=w(u_i+1)-1-w(u_i)/2 .
\]
If $w(\gamma)\ne0$ both signs have order $\min(0,w(u_i))$; $w(x_i)\ge0$ would decrease by $1+|w(u_i)|/2$. Otherwise the residue order $e$ is odd. If $e\nmid k_i$ both signs are units in characteristic 2 and the decrease is 1 from a nonnegative value. If $e\mid k_i$, $v_2(k_i/e)\to\infty$ on that subsequence. The preceding binomial argument gives $w(u_i-1)\to\infty$, eventually **strictly above 1**. Only then does $2+(u_i-1)$ have order exactly 1. Ramification allows fractional earlier orders (e.g. $1+\sqrt2$), not a failure of this eventual equality. The increment is now zero and $w(x_i)\ge w(u_i-1)-1$. An eventually nonincreasing sequence can neither have infinitely many unit drops from nonnegative values nor satisfy the divergent lower bounds on the remaining tail. This completes the contradiction.

### Consequences and scope (230–234)

Enlarge any fixed seed to $\operatorname{lcm}(D,q)$ for proof only; the scale ratio for $M_i$ is between 1 and $q$. Since $V_{i+1}=(M_{i+1}/n_i)^2d_i/f_i$ is integral, reduction gives $d_i\mid V_{i+1}$, and $[R_i]=[V_i]$. An eventual bound on $M_i/n_i$ bounds the positive integer lifts by the upper cell; conversely bounded true lifts bound $M_i/n_i$ by the lower cell. Both alternatives of (12) would fail eventually with the finite lift menu. Hence the limsup is infinite for every fixed seed. Under the weaker eventual $M_i\le n_i^{1+10^{-11}}$, the enlarged lift satisfies $V_{i+1}\ll n_i^{(6+o(1))10^{-11}}$, still strictly below the escape exponent eventually. This forces infinitely many class escapes for each finite menu, not exclusion of every varying-class orbit.

For a strict real word with $M_i=O(n_i)$, irrationality follows. R11-X lines 46–53, 83–97 give failure infinitely often for either fixed row; eventual success would clear a rational. The R11-F lines 125–155 cost setup applies (use the fixed product bound with seed $D^2$). More sharply, adjacent minimizers must change infinitely often by shrinking. On changes, (4) gives $\log c_i+\log c_{i+1}\ge3L_{i+2}-2L_{i+1}-O(1)\ge(5/2)L_{i+1}-O(1)$. Since $L_i+L_{i+1}\le(5/3)L_{i+1}+O(1)$, at least one normalized cost reaches $3/2-o(1)$. No assertion about every cut is justified.

## 2. Skip one and maximum jump (66–121)

For $i<j$ the primewise maxima defining $M_i$ only increase, including equality. Thus $m=W_j/W_i$ is integral. The two scaled denominators at $j$ are $a/(a,m)$ and $b$; their lcm has order $\max(v_p(a)-v_p(m),v_p(b))=v_p(ab)-\min(v_p(a),v_p(mb))$. This is R11-F (7), lines 137–148, with no reverse divisibility. At $D=1$ and roots $8,16,47$, $256$ divides neither $47^2$ nor $W_0$.

Twice iterating (3) gives $n_i^9<4^5N^4$ for $N=n_{i+2}$. Thus $ab\le4^{5\delta/9}N^{13\delta/9}$ for $\delta\ge0$. The interval bound is strict even at $\delta=0$, giving $<4^{1+5\delta/9}N^{-\sigma}$ under the height premise. At the ceiling in (5) the latter is at most 1, not necessarily strictly less; the preceding strict inequality suffices. The index bound follows from (3); no conclusion at $\sigma=0$. For $(\eta,\delta)=(1/2,1/4)$ the exact test is $N^5\ge4^{41}$.

Iterating $M_{h+1}=M_h n_h/g_h$ proves (6) including $\log D$. With limiting log ratio $g>1$, a geometric majorant for the late backward ratios and a negligible fixed initial segment give $\log B_j/L_j\to1/(g-1)$. The slack threshold is $3-2/(g-1)$ with negligible repeats; at $g=3/2$ the saving required is $(1+\eta)/2+o(1)$. For the refined two-step limit choose a slightly larger exponent than $g^{-2}$ within the strict slack. Dividing by $(a,mb)$ is exact; if $a\mid mb$ only $b$ remains. A rational entry gives $n_j\le qM_j$ even without seed enlargement, excluding recurrent $\eta>1$. R10-X B3 lines 225–229 indeed give $b_j^2\sim16n_j^3$; B4 line 273 and B5 lines 291–294 do not turn the formal lift into a greedy one.

For $j\ge i+3$, $W_jP_{i+3}$ is integral and $y_j\ge P_{j+3}>P_{i+3}$. Multiplying by $c_j$ gives a positive integer difference, proving (7) even if $y_i=y_j$. This rules out **certification by (4)**, not equality by any method. Equal totals give $z_j=m z_i$, hence exactly (8). At intermediate boxes the candidate denominator is $d_h^*$, not necessarily minimal; cross multiplication proves uniqueness under the squared test. Its exponent bound is $3/5+4-27/4=-43/20$ when the point persists. Cost cannot exceed the earlier cost inside a lock. On an infinite certified chain the point is constant and rational, denominators divide predecessors, and strict drops consume prime factors. Closed membership still does not prove strictness.

The independent midpoint test recovered from $1/50$ the seven listed roots, costs $(50,25,25,25,1,1,1,1)$ and farthest path $0,2,4,5,6,7$. Edge $2\to4$ costs $290518015625/1225375939089$; the crude product and unabsorbed lcm both multiply it by 25. This is finite evidence only.

## 3. Extension, carries, Pell and density (127–211)

**Gate.** Bounding $W_{i+1}$ by $W_i n_i^2$ and using (3) at $i+2$ gives the line 129 exponent, then $(-3/4+5\delta/2)L_i+O_D(i+1)$. Write $0<\varepsilon\le3/10$ explicitly: zero slack gives no decay by this calculation. If $\varepsilon$ were unrestricted, even $\delta=7$ would be allowed and §4.4 itself would refute eventual adjacent locking. For a fixed accepted total the open greedy cells are disjoint. Zero remainder stops; exact affordability at the chosen square terminates. At $D=752$ the lower endpoint for $8,16,47$ is lost at 250; at $D=480$ the upper endpoint for $8,16,481$ gives actual root 480. Both are verified unit costs with positive interval widths.

**Carries.** $v_i=W_iR_{i+2}-e_i^{\rm ceil}>-1$ includes the case of zero truncation error. Expanding gives $h_i=m_iv_i-v_{i+1}>-m_i$. Tests at $i+1,i+2,i+3$ impose nonnegative multiples at $i,i+1,i+2$, respectively. Telescoping their contributions with weights $W_i/W_{h+1}$ bounds the integer $h_i/m_i$ above by $v_i-W_i v_{i+3}/W_{i+3}$. This is strictly below $W_i((n_{i+2}-1)^{-2}+n_{i+2}^{-2})$ by the upper cell and $n_{i+2}^2\mid W_{i+3}$. No assumption $v_{i+3}\ge0$ is needed. The bound tends to zero by $4-2(9/4)<0$; the product row also clears the prefix, grows by integer ratios, and has this size bound.

At $D=24$, roots $8,24,125,1500,60000$ give $U=(10,2,1,5)$, $m=(1,1,15625)$ for the first three transitions and $h=(1,0,-15044)$. Thus the first two checks pass vacuously, the third fails, while $576(124^{-2}+125^{-2})<1$. The suffix from 60000 is bounded by the geometric series $1/(60000^2-1)$; it fits all earlier caps. For subsequent squarings the next suffix is $\le1/(n^4-1)<\Delta(n)$.

**Pell.** At $V=2$, $gs-M/\sqrt2=g/(s+b\sqrt2)$ lies in $(0,1)$; $(s,2b)=1$. The LCM multiplier is $s$, the next lift $2s^2-4b^2=2$, and $2b'g'=2bgs$ forces $g'=g/2$. Increasing the entry allows arbitrarily many halvings but no fixed finite positive integer survives forever. At $D=192$ the actual fifth root is the square of the fourth ($s_3^2$), a repeat of $s_3$ with multiplier $s_3$, not continued doubling. The first six lifts are 2, the seventh $3145168096063177073439746$. Only §5 rules out arbitrary bounded replacements.

**One word.** Separators satisfy $t'=2t+2$, hence $t=5\cdot2^j-2$. From $v_2(b_i)=i+2$ and $(s_i,2b_i)=1$, the odd LCM multiplier is $s_i$; the extra dyadic multiplier at a separator is $2^{2i+5-(i+3)}=2^{i+2}$. Substitution gives $M_{i+1}=2b_{i+1}2^{\ell_{i+1}}$ in both cases, starting at $192$ with $n_0=136$. The normal-row gap condition follows from $2^{\ell_i}\le2^{i+3}<s_i$.

For the normal ratio $n_{i+1}/n_i^{3/2}$ the squared lower bound at 0 is $153/128>1$ and the uniform bound using $s_i\ge17^{2^i}$, $\ell_i\le i+3$ increases. At separators the stated weaker bound $\sqrt{s_i}2^{-2i-13/2}$ already exceeds 1 at 3 since $17^8>2^{25}$ and grows thereafter. For $n\ge136$, $(n^{3/2}-1)^{-2}<2n^{-3}<\Delta(n)$. This proves strict cap nesting, including at 0 and across both sides of separators. Passing to the limit cannot lose strictness at a fixed cap because even the next closed cap lies strictly below it. Thus the width is exactly $\Delta$; $L_{i+1}/L_i\to2$ by the $O(i+1)$ log perturbations.

If $\ell_i\ge3$, three consecutive Pell transitions place $P_i+2/W_i$ strictly inside the required box; it scales to an integer. At most three cuts per run are missed, $O(\log(H+2))$ among $H$. Width times $W_i$ tends to zero, and adjacent and skip-one unit links eventually pass since $W_{i+2}=O(n_{i+2}^2)$. At $i=t-2,t-1$ the old total extrapolates to $P_t+2/W_t$, strictly above the box. The distance to its scaled integer is positive and $<2W_i/W_t$, so reduced denominators exceed $W_t/(2W_i)$, giving both lower bounds in lines 198–202. A rational total would bound all costs. The next run starts below that extrapolation; the linked points are not global.

For $i=t-2$, $W_t/W_i=(s_i s_{i+1})^2=n_i^{6+o(1)}$, $W_t/n_t^2\to0$, $n_t=n_i^{4+o(1)}$, and $W_i=n_i^{2+o(1)}$. The maximum distance is $r=(W_i/W_t)(2-W_t/n_t^2)=n_i^{-6+o(1)}$. The width is $W_i\Delta(n_t)=n_i^{-10+o(1)}$, eventually larger than $r^2=n_i^{-12+o(1)}$. No denominator $d<\lceil1/r\rceil$ approaches that integer closely enough; $1/\lceil1/r\rceil$ misses $r$ by at most $r^2/(1+r)$. It fails at $t=3$ and works at 8 by direct interval tests. For $i=t-1,t$ the new run covers the needed future roots and has cost $\le W_{t+1}/W_i=n_i^{6+o(1)},n_i^{2+o(1)}$, respectively. These exhaust the missed cuts, proving the limsup is **exactly 6**.

## 4. Returns (352–437)

### Spacing three

The two-copy runner-up agrees with R11-X lines 161–173, 194–199. $K$ counts excess multiplicities beyond two layer by layer, and $E$ counts singletons. Crowding implies $H_j^2>n_{j-1}^3/4$, so $E_jK_j=D^2B_j/H_j^2\ll_D2^j$; $M_j^2=D^2 B_j E_j/K_j$ then gives the stated height slack. No recurrence of crowding is implied.

At either boundary $h$, (20) bounds both positive factors $E_h,K_h$ by subpowers. The upper product bound and $n_h\le qM_h$ give $\log(B_h/n_h^2)=o(L_h)$ in **both** directions and $1\le qM_h^2R_h\le n_h^{o(1)}$. A cleared auxiliary seed gives $L_{j+3}=O(L_j)$ without changing the original $E,K$. The three factors $n_l^3/n_{l+1}^2$ multiply to the later normalized product divided by the earlier one. Each is $<4$, hence none can be power-small. With $n=n_j$ the root exponents are $1,3/2,9/4$ up to $o(1)$.

At one prime sort the three block orders $A\ge B'\ge C$. Pair the top two to order $B'$. The unpaired exponent is $A-B'+C$: triple layers charge one copy each to final $K$, and singleton layers with zero, one, or at least two preceding copies charge final $E$, initial $E$, or final $K$, respectively. These layer ranges do not overlap. Thus $xyz\mid E_{j+3} E_j K_{j+3}$, and $2\log a/L_j=1+3/2-9/4+o(1)=1/4+o(1)$. No mutually coprime factorization was used.

With the report's local $B=qM_j$, $B^2R_j$ is integral and a rational square, so $r=B\sqrt{R_j}$ is integral. $B=n^{1+o(1)}$, $r=n^{o(1)}$. Each root divides $abcxyz$; consequently $Z$ is integral by subtraction and positive. The identity $(abcxyz)^2=n_j n_{j+1}n_{j+2}xyz$ and the two boundary product estimates imply $Z=n^{o(1)}$. Strictness gives $0<k=rn-B<r$. Subtracting all three squares yields
\[
 Z=kH(cyz)^2-B^2x^2(b^2z^2+a^2y^2),\qquad H=rn+B .
\]
Modulo $H$, $2B\equiv-k$ and $2rxab\equiv k$. Multiplying by $16r^2a^2$ converts the first negative contribution to $-k^4 z^2$ and the second to $-4k^2r^2x^2a^4y^2$. Thus (21) holds even for even $H$ or shared factors. The positive sum has three respective upper exponents $1/4,0,1/2$ up to $o(1)$; it is $<n\le H$ eventually. This contradiction needs neither a successor square nor $\kappa$, markers, or prime restrictions.

### Sparse cuts and denominators

At selected $h$, $T(h)=K_h(qM_h^2R_h)/(D^2E_h)$ has denominator $\le D^2 E_h$ and size $\ll q2^h$, so its numerator is also $\exp(O(h))$. Raising the two rational ratios to $e,d\le l$ gives numerator and denominator $\le\exp(O(l^2))$. A nonunit quotient here means **different from 1**: for positive unequal integers $A,B$ the absolute log ratio is at least $1/\max(A,B)$. Replacing $T$ by the normalized products in that log costs $O(l/n_i)$, negligible against every fixed $\exp(-C l^2)$ under $l^2=o(L_i)$. Failure of alternative 1 forces equality on a tail; overlap and positive real roots give one $\alpha$ even for a gap appearing only once.

If one such rational ratio has negative $p$-order, comparing integer powers gives slope $-\lambda<0$ for every tail ratio, without defining $v_p$ on an arbitrary real $\alpha$. Thus $v_p(T(j))=-\lambda j+O(1)$. The transported old term has strictly larger order, so the subtracted sum has this exact new order. It is bounded **below** by $v_p(q)+b_k+u-2a$. Hence
\[
 2a\ge b_k+u+\lambda j-O(1),\qquad
 u\ge a\ge b_k+\lambda j-O(1),\qquad
 b_{k+1}\ge2b_k+\lambda j_{k+1}-O(1).
\]
Cancellation in the sum cannot reverse these inequalities. Eventually the maximum exceeds all earlier orders and the fixed seed order. After two blocks the two highest slots are occupied by later roots, so all $b_k$ earlier root orders contribute to $v_p(K_{j_{k+2}})=O(j_{k+2})$. First the recurrence gives $b_k\gg2^k$; shifting the upper bound back two indices gives $j_k\gg2^k$ **for all late $k$**. Now $b_{k+1}/2^{k+1}-b_k/2^k$ is bounded below by a positive constant eventually. Divergence would force $j_{k+2}/2^{k+2}\to\infty$, contradicting just the assumed liminf. This proves integrality, not merely rationality. Under R11-X (19), lines 268–272, summable single-step errors give the uniform log estimate in line 417. The drift is then $O(l n_i^{-\epsilon})$ and the per-step limit fixes $\alpha=\kappa^{-2}$. The spacing assumptions have not been removed.

### Paired menu

With bounded $EK$ at every third cut, $K$ stabilizes by divisibility. Every fixed prime stops occurring: after two occurrences even its first layer would increase $K$ again. Discard the finite small and seed primes from future blocks. At boundaries any larger occupied layer has multiplicity exactly two, so a new prime cannot overlap prior history and must occur to equal order in precisely two roots. Thus the triples are fresh $(ab,ac,bc)$ with constant boundary $E,K$ (R11-X lines 274, 286–294). The actual boundary LCM multiplier is $abc$. $F_j=qM_j^2R_j$ is a constant multiple of $T(j)$ and $O(2^j)$. Multiplication by $F_j$ makes the nearest-integer ratio error $O(2^j n_j^{-\min(1,\epsilon)})=o(1)$; integrality forces equality. Subtracting the three debits gives (23).

Infinitely many even rates would drive $v_2(F_j)$ to infinity while $v_2(q M_j^2(a^2+b^2+c^2))$ stabilizes. For 5 the same contradiction uses the three signs $\pm1\bmod5$, never summing to zero. Once only $1,3,7$ remain, $v_2(F_j)$ is constant; the coefficient order is at least three for 1 and exactly one for 3 or 7. Therefore 1 cannot recur with either other rate. For 3 and 7 the coefficient divided by 2 is respectively $-1,+1\bmod4$; the right side's odd part is three times the odd part of $q\bmod4$. Both rates negate the odd unit of $F_j$ modulo 4. The only transitions are $3\to7$ and $7\to3$. Recurrent 7 forces divergent $v_7(F_j)$, while $v_7(qM_j^2)$ stabilizes. Of three units squared modulo 7 only a permutation of $(1,2,4)$ sums to zero. None of this proves realization. Under (19) the determinant bound in line 429 tends to zero; an eventually constant positive rational multiplier of integers must itself be integral by iteration. Neither menu option gives a constant strictly between 1 and 8.

### Scaled local test

With $e$ the block maximum, $3^{2e}/n_h^2$ is 1 modulo 3 at maxima, 0 otherwise. From a scaled-integral entry successive maximum post-states decrease by 1 modulo 3; at least $\lfloor m/3\rfloor$ have residue 2. Square pairs at maxima force incoming 1, outgoing 0, hence outgoing in $9\mathbb Z_3^2$ (squares, not a Cartesian power). For first marked maximum $a$ and later $i$, the common initial post-state belongs to every translate by $\sum_{a<h\le i}3^{2e}/n_h^2$ of this square set. Reduction modulo 3 forces a multiple of three maxima in $(a,i]$. Pairwise satisfiability alone is insufficient. This matches R11-F lines 222–227 and correction F1 line 295.

**Hostile scope test.** Read line 433's square-pair sentence only in its scaled-integral case. Take $n=8$, $R=(265/2112)^2$, $R'=(23/2112)^2$. Then $R-R'=1/64$, $1/64<R<1/49$. In this single-step block $e=0$ and both orders at 3 are $-2$. This genuine square pair violates an unconditional reading. Line 435 explicitly separates this case: integral debits preserve a negative order and its leading unit, giving squares exactly for even order and leading residue 1 by unit lifting. At a record prime $p\equiv3\bmod4$ with $2v_p(n_i)>v_p(q)$, scaling by $p^{2v_p(n_i)}$ kills the entry and every earlier debit modulo $p$. The new debit is a unit square; its negative is nonsquare. Unbounded orders give infinitely many such records.

## 5. Notation, honesty and reproducibility

The notation lock holds. R11-X's subtracted $c_i$ is $\beta_i=W_{i+1}/n_i^2$ here; $c_i$ only minimizes the reduced denominator in $W_i I_{i+2}$, equivalently after translating by the cleared prefix. $P_i$ is a sum, $B_i$ a product. The local $B,H$ in (21) are not $B_j,H_j$, and $F_j$ in §6.3 is not the scale in R11-X. Clearing by $q$ versus changing $D$ is distinguished where it matters.

|Tier, line|Assessment|
|---|---|
|1, 443|STAND: open. No universal termination or rational infinite example.|
|2, 444|STAND after the line 265 correction: a full side of the bounded/unbounded split for each fixed seed, not both sides.|
|3, 445|STAND with that correction: bounded lifts excluded; the density-one witness is irrational. The near-minimal statement uses the specified exponent and finite classes.|
|4, 446|STAND with that correction: (12) is a necessary condition, returns and rate constraints retain their hypotheses. No priority verdict.|
|5, 447|STAND: no new equivalence claimed.|
|6, 448|STAND: finite arithmetic only. Neither verifier proves an infinite theorem.|

**Reproduction.** From the laboratory root, I ran both commands separately with assertions enabled:

~~~sh
python3 -B theory-exploration/round12/r12-X/verify_r12_x.py
python3 -B theory-exploration/round12/r12-redteam/verify_r12_rt_x.py
~~~

The first exited 0 and reproduced lines 463–470. Its margin checks (source lines 381–385) cannot detect the form-selection error. The second is a standalone standard-library implementation. It uses bounded-denominator nearest points to interval midpoints rather than the audited endpoint recursion, quadratic norms, prime-order and layer tests, and direct separator dates. Its exit was 0; stdout:

~~~text
EF grid 16640 margins -49999900157/39062500 149769/39062500 gcd coefficient 4999999959/20000000000
L265 reciprocal defect witnessed; split/ramified, dyadic, order tests 947
reduced triples 1131 T blocks 5273 strict p-drops 5207
certified costs [50, 25, 25, 25, 1, 1, 1, 1] path [0, 2, 4, 5, 6, 7]
D24 ceilings [10, 2, 1, 5] normalized defects 1 0 -15044/15625 Pell V6 3145168096063177073439746
layer patterns 46656 square triples 1799 transitions [(3, 7), (7, 3)]
scaled post orders -2/+2; record-prime losses 172
LCM and strict margins through [3, 8, 18] reciprocal miss/hit 3/8
R12-RT-X PASS (finite checks only; L265 defect reproduced)
~~~

Audited SHA-256: report `ee2d64c6c2d4c02b2852165a55f7d6e1b1f56305e9b74529dcc6aa3634ff5ca1`, verifier `6cdca0022ed4201ba15644c59630c91253fc7340a16378cc7e97337f5ef0963b`. The correction is supplied here only; the audited files were not edited.
