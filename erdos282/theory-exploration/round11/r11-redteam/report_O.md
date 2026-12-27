SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude  
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R11-RT-O · Independent hostile audit of R11-O

**Overall: FIXABLE as written; STAND for the formal results (1)–(14), the two cycle alternatives and the finite witness.** I found no failure of a displayed theorem under its stated body hypotheses. The most consequential trap is the order of the quantifiers in the summary of B2. I give a counterexample to the stronger reading. I would also remove an unsupported converse about short matches. Nothing here proves L4 survival, L4 exclusion of this word, HighExclusion or termination.

## Scope and verdict ledger

R = audited `r11-O/report.md`, V = audited `r11-O/verify_r11_o.py`; inclusive source lines, not rendered lines. SHA-256:

- R: `35b9f5db85c69e5fb11c4fda162c3a8912e3ab524eda01cdb82dc099bc35617d`
- V: `a7e50b454f39a8b4882c8a5d44a20b5db5bcacc262da70e2aca7b18fe0afbd2b`

I used only these two inputs. No earlier result is needed as a premise: in particular I rederive squared comparison, the dominant tags, the circle argument and the local disks. Historical attributions, external priority, and the completeness of any earlier reduction to this particular word are not certified. STAND means valid at the stated level, including conditional, finite or open where indicated. FIXABLE means a local clarification; DOWNGRADE removes an unsupported inference or limits the evidence; BROKEN means a false assertion on the indicated reading.

|R lines (V where relevant)|Claim / status audited|Verdict|
|---|---|---|
|8, 10, 14, 16|Summary A, cycle attempts, open levels; read growth with the nonzero differences of R118|STAND|
|12 vs 177–185, 194|“Along each fixed offset” followed by the small-shift assertion: ambiguous; say “for each target factor there exists a fixed offset”|FIXABLE|
|12 only, if interpreted as every offset separately|Small shifts of arbitrarily small relative size at **each** fixed offset|BROKEN|
|12 vs 222–231|Read the ratio summary with B4's recurrent support, finite active orders and positive comparison; not unrestricted exterior data|STAND|
|20–32, 36–42|Fresh reduction, (1), local legality, unit hits, height (2)|STAND|
|34|Fixed word and closed family prefix equivalence; terminal example|STAND|
|48–80|A1 defects (3), past exclusions, absorption, layer product (4)|STAND|
|82–92|A1 costs (5), (6), finite and infinite horizons|STAND|
|96–102|A2 dominant prime extraction and all-future spacing|STAND|
|106–112|A3 phase graph and hiding bound (7)|STAND|
|114–140|A3 lift (8), common cost (9), nonzero differences required|STAND|
|146–173|B1 content convention, logarithmic spike (10), sign criterion|STAND|
|177–192|B2 definition (11), classical topological input with proof|STAND|
|194–198|B2 application, rational formula, uniformity and multiplier recovery|STAND|
|202–216|B3 (12), arbitrary support origin iff, finite support tail test|STAND|
|218|Signed climb and conditional perturbation|STAND|
|222–237|B4 normalization, finite contents, growth and product|STAND|
|239–252|B4 (13)–(14), escape contradiction and periodic converse|STAND|
|258–277|C1 disks, prefix existence, L3 exclusion only|STAND|
|279–284|C1 active L4 dichotomy, including the sign exception|STAND|
|286–297|C1 six-phase alternative, **not** a pointwise bound on all exponents|STAND|
|299–305|Packet bound and continuum by deletion; “second alternative” here means R282, not a ratio conclusion from coding|STAND|
|307, sentence “short matches do not imply transcendence”|As a literal nonimplication for these addresses, not established. Replace by “the match bound alone has not established transcendence here.”|DOWNGRADE|
|311–315|C2 infinite splice, contents for simple active paths|STAND|
|317, V169–186|C2 ordinary replay and precise failure|STAND|
|319|C2 permanent ratio obstruction on 11-heads|STAND|
|321–341, V189–268|C2 seven traces, exact cube lag and perturbation|STAND|
|142, 307 (remaining scope), 356, 376–378|Open limits and proposed tests, not theorems of exclusion|STAND|
|345–354, 356, 360–372|Mathematical scope table stands; historical/priority comparisons only author-reported under this isolation, not an independent archive or literature finding|DOWNGRADE for provenance only|
|380–386, V117–130|Reproduction counts are executions, not distinct starts: (9,67) occurs twice|FIXABLE|

## 1. Foundation and prefix test

An unused smaller label ineligible now stays ineligible as the remainder decreases. Thus the labels increase; a cofinite set of odd labels would overspend by harmonic divergence. At a skipped odd label above 3 crossed by the choices, the reciprocal threshold already exceeds that label and the previously selected ones. On such a fresh row, $n$ is unique in $[x,x+2)$ among odd integers. Reduction gives $r=an-b$, $(a,r)=1$, and $abn=b(b+r)$, so $(r,bn)=(r,b^2)$, odd. For $0<s=r/a<2<x$, $x'=xn/s=x+x^2/s>n$; equality at the unit-fraction threshold terminates. A fresh head one uses its odd denominator. At an odd prime with $D=0$ and $b$ a unit, $r=-2b$ and $an=-b$ modulo that prime, so $a,n,r,g$ are units. None of this implies unit fees elsewhere.

Multiplying $g_j a_{j+1}<2a_j$ telescopes. In particular $a_j<2^j a_0$ for $j>0$, and $g_j,r_j<2a_j$. The increment $\log b_{j+1}-2\log b_j=\log(1+r_j/b_j)-\log(a_jg_j)$ is $O(j+1)$. Its weighted tail starting at $i$, rescaled by $2^i$, is $O(i+1)$. The same scale holds for $n,D$ by their formulas, and $x_{i+1}>x_i^2/2$ gives a positive coefficient.

For a prescribed finite row list, divisibility, parity, unit and exact minimum-valuation tests are finite residue conditions: in the saturated case one only needs a lower bound. Dividing by a fixed integer needs at most its local order in extra digits. Unmentioned primes impose nothing. Thus the starting sets are clopen cylinders in the compact product; nested nonempty ones intersect (equivalently take a factorial diagonal subsequence). No extension of an arbitrarily chosen branch is required. Each legal cylinder has arbitrarily large positive CRT representatives, hence fresh ordinary replays. At fixed head, finite gap and fee choices give a finitely branching tree; intersect also with the **closed** family in the product. The example $3/11$ gives $(n,r,g)=(5,4,1),(15,5,5)$ and then $1/165$; a completed terminal prefix is not an infinite word. This argument gives no common ordinary representative.

## 2. A1 and A2: attempted collisions

**Exact defects.** At the next row $4a_jg_j b_{j+1}+r_j^2=(2b_j+r_j)^2$. Subtracting the two quadratic numerators gives exactly the secant identity at R76. Thus $Vb_t\equiv U\bmod D_j^2$ throughout, even if $V$ is not invertible. Twice that congruence proves the derivative divisibility. In fact $(D_j^2,n_t)$ divides $U+r_tV$ because $b_t+r_t=a_t n_t$; this proves the stronger result without $g_t$ and hence the printed one. Neither division by 2 nor cancellation modulo a composite is needed.

Pick any prime of $a_j>1$. The starting valuation of $U/V$ is $-v_p(4a_jg_j)$, strictly negative and at most $-3$ at 2. Addition of any integral $r_t$ preserves it, and iteration sends it to $2w-v_p(a_tg_t)$. It cannot meet $0,-r_t,-r_t/2$ (the last has order at least $-1$). Thus $U$, $2U+r_tV$, $X$ and $g_tX$ never vanish. This includes pure powers of two and paid rows.

**Layers, not radicals.** Write $c=v_p(K_i)$, $e=v_p(D_i)$. Each depth $c<h\le e$ exceeds every gap order in range. If $v_p(b_t)\ge h$, reducedness makes $a_t$ a unit and $v_p(n_t)=v_p(r_t)=v_p(g_t)<h$. The next denominator keeps its order, and $D_t$ has gap order even at 2. If $v_p(n_t)\ge h>v_p(b_t)$ then $v_p(r_t)=v_p(b_t)$ and the fee has that same order, so the next denominator has exactly the label order. A double mark forces $p^h\mid 2a_t n_t-D_t=r_t$. Hence an earlier denominator or label would block the initial derivative, a later label terminates use through cut $T+1$, and old derivatives are removed by $K_i$. Two marks at distance at most $L$ starting with a derivative would put $p^h$ into (3) and thus $K_i$. The exponent in $R_i(z)$ is $\max(0,\min(e,v_p(z))-c)$, counting precisely those depths. Window counts add to at most $e-c$ when positive, proving (4); over the entire interval each depth contributes at most $1+\lfloor(T-i)/(L+1)\rfloor$ times. No inference from a surviving high depth to a surviving base is valid.

**Cost with explicit slack.** Use base-two logs and put $H=4+\lceil\log_2(2a_0)\rceil$, $B=\log_2(2b_0)$. Each row parameter $a,g,r$ has log at most $H(t+1)$. At distance one $W_1=\log_2\max(2,|U|,V)\le3H(j+1)$. At distance $d$ both defect logs and $W_{d+1}$ are at most $2W_d+3H(j+d+1)$, by the triangle inequality. Unrolling with $\sum 2^{-k}=1,\sum k2^{-k}=2$ gives $W_d\le 12H(j+1)2^{d-1}$ and defect logs at most $12H(j+1)2^d$. Consequently
$$
\log_2 M\le B+3H(T+1)^2+48H(T+1)^2 2^L.
$$
Here $\sum_{j=0}^T(j+1)\le(T+1)^2$ and $\sum_{d=1}^L2^d<2^{L+1}$. Prime multiplicity is fully charged: $\min(e,\max c_s)\le\sum_s\min(e,c_s)$ prime by prime. For $j<i/2$ sum $\log_2 D_j\le C_0 2^j$ from (2), costing at most $2C_0 2^{i/2}$. For $\lceil i/2\rceil\le j<i$ use (3) directly out to $i$ even beyond $L$, costing at most $24H(i+1)2^{i/2}$. This proves (5). For $T=\lfloor2^{i/4}\rfloor$, $L=\lfloor i/3\rfloor$ eventually $T\ge i,L\ge1$; $(T+1)^2 2^L\le4\cdot2^{5i/6}$ and $(i+1)2^{-i/3}$ is bounded. The discarded **absolute log weight** is $O_{a_0,b_0}(2^{5i/6})$, fraction $O_{a_0,b_0}(2^{-i/6})$; no bound on first remote use follows.

For a fixed finite **row** alphabet take a uniform $H$ instead, deleting the time factor in the recurrence. Include each distinct single row and length-$d+1$ block once. The sum in (6) is at most $2C\gamma(2\gamma)^L$; initial $B$ and single-row costs remain. The proposed choice gives at most $2C\gamma\,2^{(1-\epsilon)i}$ plus the old costs. Constants can depend on the alphabet, start, $C,\gamma$; onset and decay depend on fixed $0<\epsilon<1$. Not uniform in varying words or $\epsilon\downarrow0$. For period $m$ the block sum is at most $2m\,2^i/(i+2)^3$ with the stated floor correction.

**Bases.** Removing a product rather than an lcm costs at most the sum of the gcd logs as well. Each past label divides $b_i\prod_{t<i}g_t$ and $(D_i,b_i)\mid r_i$, so all past labels cost $O(N^2)$ by telescoping. The present one costs at most $\log r_i$. Future derivative and label slots cost $O((i+1)2^{N-i})$ by the same two defects. Relative to $2^i$ the last bound is $O(N/(N+2)^6)$ for $J=\lceil N/2+3\log_2(N+2)\rceil$; all other losses are uniformly negligible there. A chosen quotient prime has valuation in its own derivative exceeding the **sum** of all competing valuations, so no two choices coincide. For $L_N=\lfloor\log_2 N/(2\log_2(2\gamma))\rfloor$ the factor 2 gives $(2\gamma)^{L_N}\le\sqrt N$, including $\gamma=1$. For small $N$ spacing zero is vacuous or the final interval empty; the assertion is asymptotic. At most $\log_2 M=O(\sqrt N)$ distinct bases are removed. The remaining primes are odd and exterior; no old-derivative exclusion is needed to forbid any short derivative-starting pair. The alternatives in R100 exhaust a sequence of marks with at most one final label. Spacing is relative to that selection at $N$, not a growing lower bound for one fixed prime as $N$ varies.

## 3. A3: dynamical and lifting attacks

A hit specifies exactly one starting residue in its phase. Outside support every map is defined modulo $p$, and the first zero after a unit is equivalent to a label hit immediately before it. Zero persists. Otherwise enumerate through the first duplicate **phase and residue**, counting the initial hit again in the future if on the cycle. Absence of all later critical marks and zeros is necessary and sufficient for dormancy. A dormant hit precedes $\mu$. Reflection $x\mapsto-r-x$ preserves successor, stays nonzero on a zero-free trace and fixes at most one state per phase. Distinct visited predecessors with the same successor occur only at the entrance, at most one pair. For $s=\mu+\ell$ the union with its reflection has cardinality at least $2s-c-2$ inside $m(p-1)$ states, proving (7) including $c\le m$.

For a lag preserving phase, returning modulo $p$ on the cycle is equivalent to $\ell\mid h$. Dormancy makes all cycle derivatives units. One-step secants on congruent inputs are then units, transporting $f,e$ unchanged; multiplier rotation does not change $d$. The geometric sum of the linearized displacement modulo $p^{f+1}$ is nonzero for $d\nmid h/\ell$; if $\lambda=1$ this branch is empty. For $d>1$, $e\ge f+1$; otherwise $e=f$. Always $d\mid p-1$, whereas $p\mid\ell$ is possible.

For $Q=P^d$, the derivative is one modulo $p$. Put $\delta=Q(x)-x$, $v_p(\delta)=e<\infty$. Induction gives $z_j=j\delta\bmod p^{e+1}$. In the sum of increments, replacing $z_j$ in the linear correction costs order at least $e+2$ and its main term has that order or higher since $p\mid\sum j$. Quadratics vanish termwise when $2e\ge e+2$; at $e=1$ their sum modulo $p^3$ is $c_2\delta^2\sum j^2$, zero for primes at least 5 by $p(p-1)(2p-1)/6$. Cubic and higher terms have order at least $3e\ge e+2$, even at 5: polynomial coefficients are integral locally, no factorial division. Thus the sum is $p\delta\bmod p^{e+2}$. The new iterate still has unit derivative equal to one modulo $p$; iterate and then use the leading displacement for a prime-to-$p$ count. This proves (8), with the valuation of the **quotient** by $\ell d$.

**At 3 distinguish two questions.** $\sum j^2=5$ for $j=0,1,2$. The integral polynomial $Q(X)=X+3+X^2$ gives $0,3,15,243$, so $e=1$ but the third displacement has order 5, not 2. The proof works at 3 for $e\ge2$. There is **no dormant exterior hit at 3** in the row model: for a unit gap the two nonzero residues are exactly the label and critical residues. Thus the generic counterexample is not a counterexample to a dormant row orbit. At 5 the local heads $(16,11,12,11,16,17,16,17)$ with unit fees, input 2 modulo $5^6$, give $\mu=2,\ell=8,d=e=1$; counting phase modulo 40 gives $\ell=40,e=2$. These are local controls only.

For $k_p\ge1$, $e_p+k_p>f_p$, excluding both earlier cases. The exact divisibility is $\ell_p d_p p^{k_p}\mid h$. The lcm works and contains every distinct $p^{k_p}$, hence their product even when the periods share factors. Multiplying the **full** individual requirements would overcharge. No simultaneous return demand follows merely from the inventory.

## 4. B1–B4: what can actually be recovered?

### B1 — test of the constant and of the quantifier

The content supremum equals the product by finite prime-power truncation, including infinity; a nonzero diagonal integer has content its absolute value, zero has infinite content. The shift at residue zero is $m$, not 0.

If (10) fails for all $k>k_0$, choose one witness to $u\ne-k$ for each smaller positive $k$ and take their lcm $D$ (empty lcm 1). For $F_n=\operatorname{lcm}(1,\ldots,n)$ the quotient by $F_{\lceil n/2\rceil}$ has at most one new power step per prime. Each such power contributes one in the central binomial valuation and all other floor differences are nonnegative. The bounds $2^n$ for even $n$ and $2^{n-1}$ for odd $n>1$ give $F_n\le 4^n$ inductively from $n=1$. Thus $M_n\le D2^{7n}$. Because $ab\mid F_n^2$, even for shared factors, every test modulus is a multiple of $D$ and at least $2^{2n}/n^2$. Consequently $k_m>k_0$ and
$$
m/k_m<\log_2(k_m)/21\le(7n+\log_2 D)/21<2n/5
$$
once $7n>5\log_2 D$. This last slack absorbs the fixed witness cost; no additive error in (10).

For $\alpha=R_{M_n}/M_n$ all tested $\{j\alpha\}<1-5/(2n)$. The pigeonhole difference with $1\le q\le n$ and circle distance $<1/n$ must have fractional part $\delta<1/n$ (zero allowed). If $\delta\ge1/(n2^n)$, the first crossing of $1/n$ takes at most $n$ doublings and gives $1/n\le y<2/n$. Even when $1/y$ is integral, $b=\lceil1/y\rceil-1$ gives $1\le b\le n$ and $1-2/n\le by<1$ for large $n$. This violates the test at $qb2^l$.

Taking $\epsilon_n=\delta/q$ gives the printed error. Since $F_{n+1}/F_n\mid n+1$, the error difference after multiplication by $t_n$ has magnitude at most $1/(n2^n)+8(n+1)/2^{n+1}<1/[n(n+1)]$ eventually. The rational parts cannot differ modulo one by a smaller nonzero distance. Hence the error difference is integral and small, therefore zero. $M_n\epsilon_n$ is an eventually constant nonnegative integer $B$ because $q_n\mid F_n$. The modulus $M_n/q_n$ still contains $F_n$, forcing $u=B$. This contradiction works even with infinite contents at some small shifts.

The result gives **arbitrarily large**, not all sufficiently large, $k$. For $u_2=1$ and all odd coordinates zero, $k=2^t+1$, $t>42$, gives $C(u+k)=2k<k\log_2 k/21$. For a diagonal nonnegative integer all positive shifts have finite content and the little-oh property. A negative integer fails finiteness at its cancelling shift; a single infinity is not a tail obstruction by itself. This confirms both directions of R159.

### B2 — attack on the fixed-offset interpretation

**Counterexample to the strong reading of R12.** In the pair $(2,3)$ take the compatible base-six digits 1 at square indices starting at 0 and 0 elsewhere, i.e. $u=\sum_{i\ge0}6^{i^2}$ in both completions. It cannot be a common rational $A/d$: then $(dR_{6^n}-A)/6^n$ would be a bounded integer sequence with deterministic update $s\mapsto(s+d\,a_n)/6$, the digit $a_n$ uniquely determined modulo 6 by $s$ since $(d,6)=1$. This would force eventual periodicity, impossible with unbounded gaps and infinitely many ones. Yet at $h=0$, $R_{6^n}/6^n<1/5$ for all $n$, so $m/k_m<5/4$. The formal (11) does **not** claim blowup here. Its correct consequence is: for every $K$ one can choose a fixed $h=h(K)$ with infinitely many ratios above $K$. Any strip eventually containing every fixed offset suffices; taking a moving offset before the limsup is not the definition.

**Circle proof reconstructed.** For multiplicatively independent $P,Q>1$ the log ratio is irrational. Pigeonholing gives a positive multiple with fractional part within $\epsilon$ of 0 on one side or the other, not zero; its successive nonnegative multiples up to one circuit give a finite mesh of gaps at most $\epsilon$. For every sufficiently large target logarithm choose a mesh point immediately below its fractional part cyclically, then a nonnegative integral multiple of $\log Q$ to reach the target from below to within $\epsilon\log Q$. Thus semigroup dilations of any positive sequence tending to zero approximate every point in $(0,1)$; negative approaches work by reflection. An infinite closed forward-invariant $E$ has arbitrarily small positive differences and compact invariant $E-E$, hence full difference set. This **alone** would not give full $E$.

If a rational accumulation point occurs, remove the denominator's supported part by a semigroup multiplier, preserving accumulation by local injectivity. Independent positive powers fixing that rational now dilate displacements from it, filling the circle. Otherwise $E'$ is nonempty, closed, forward invariant by local injectivity and consists only of irrationals. Choose arbitrarily large $s$ coprime to $PQ$ and independent powers congruent to 1 modulo $s$. Starting at $E'$, intersection with the translate by $-1/s$ retains invariance under those powers. Each nonempty stage is infinite (a finite forward orbit would imply rationality), so full differences make the next nonempty. After $s-1$ stages one gets all $s$ points of a translated mesh in $E$, which is therefore full. No measure-rigidity premise is hidden.

Multiplication by $p$ lowers the offset; $q$ raises it and lowers $n$ by one. Thus the closure **after** union is forward invariant. In the infinite case any open interval strictly below and close to 1 contains a limit from some fixed offset. In the finite case all points are rational by finite forward orbit. Killing them by a common $D$ makes the centered diagonal residues $y_n\to0$ by compactness. Then $y_n-pq\,y_{n+1}$ is an integer tending to zero. So $(pq)^ny_n$ stabilizes to an integer $B$, giving $Du=B$ in both places.

For a common reduced rational, integrality gives $(d,pq)=1$. When $d>1$, $s\equiv A/m\bmod d$, $1\le s<d$, gives $k_m=(sm-A)/d$ in $(0,m]$ for large $m$, including negative $A$. The recurrent classes from all offsets are exactly $\langle p,pq\rangle=\langle p,q\rangle$ since each fixed modular orbit cycles. Taking inverses permutes the group. Hence $\Gamma=d/\min(AG)$ with least positive residues. If these ratios stayed bounded by $K$ along unbounded reduced denominators, the union of $-AG/d$ would miss $(1-1/K,1)$ and so would its closure. The closure is invariant and infinite by reduced denominators, a contradiction. Uniformity is in the numerator for fixed primes, not a uniform onset in $n$. For $d=1$ a negative numerator leaves constant positive shift eventually; a nonnegative one gives ratio tending to 1. With $A>0$, multiplying by positive $t$ cannot exceed $d$ and an inverse of $A$ modulo $d$ attains it (trivial for $d=1$). The positivity restriction avoids a negative integer multiple.

### B3 — distinguish the word, projection, point and time

A fresh ordinary orbit gives all tests 1. For the converse, finite initial tests imply rational agreement pairwise, not yet integrality. Injectivity of the rational embedding at the shared 2-place makes the rational unique across even infinitely many pairs. Adding back the threshold yields one $z_0$. A negative order evolves to $2w-v_p(a_jg_j)$ because $r_j$ is integral. The reduced denominator thus dominates $d_0^{2^j}$, unchanged by integer translation and coprime to $2q_*$ throughout. B2 contradicts even a bounded subsequence at the one fixed pair. Once $z_0$ is integral, the negative-integer exception forces $z_0\ge3a_0+1$. All divisors in the recurrence are supported inside $S$; the tested coordinates guarantee integrality, exact fee and reducedness there. Outside $S$ replace by ordinary coordinates if needed. Induction and freshness give the prescribed start, not necessarily the untested point. Adding an odd test if none was active avoids a vacuous statement.

Agreement on a rational persists in the local fields even if a future **test** can be infinite by sign. For finite $S$ take the maximum of first agreement times, then eliminate a denominator and take a late finite sign test. No backwards implication. For infinite $S$ that maximum is not supplied by individual times. Here is a separate sanity check on the timing issue: on the signed climb starting at head 2 keep the 2-coordinate $-1$. For each odd $q$ set the coordinate at head $q+1$ to $-(q+1)$, which maps to $-1$ at the next head. Pull it back for $a=q,\ldots,2$ by solving $x(x+a+1)=a y$ near $-1$ modulo $q$. The root modulo $q$ is $-1$ and the derivative $a-1$ is a unit, giving unique lifts digit by digit. All these inputs are units and the labels are integral units by the equation. No earlier value equals $-1$ exactly by forward determinism. Thus first agreements can really be unbounded. This signed example **does not** satisfy the finite-liminf sign tests and is not claimed to refute any stronger tail theorem.

In R218 the unmodified climb has $r=a+1$, $n=1$, fee one and $b'=-1$. On an ordinary realization $n_0>1$ and any prime of it persists into a later head divisible by that prime, impossible. Conversely on a hypothetical periodic unit-fee ordinary word any prime of $b_0$ is odd and cannot occur in a head by persistence. It is therefore exterior, gaps are units there, and a perturbation preserving the positive initial order preserves that order and all label and derivative unit tests. This last example is conditional.

### B4 — attack via escaping comparison orders

After a transient, take exactly the finite recurrent support including 2. The finite active $w$ hypothesis excludes zero coordinates and, by transport, zero active labels. Exterior values come from **one** positive rational above threshold whose reduced denominator is supported there. The formula for the exterior is not a choice of new approximants at each row.

Normalize either trajectory by $x=b/a$. Relative to the finite set of $v_p(s)$, an order strictly above the maximum stays constant by unequal summands in $x+x^2/s$; below the minimum it strictly decreases and escapes. Equality can cause a large upward jump, but after the first upper exit the order freezes. Integrality and bounded heads exclude lower escape for the actual path. Thus actual $w$ are bounded for this path, not necessarily uniformly in all paths. Comparison orders are bounded or eventually negative with $h'=2h-v_p(ag)$, hence $h=-c_p2^j+O(1)$ by a bounded geometric tail. The real recurrence supplies a positive leading coefficient for $\log z$, since $x_0>3$ and $s<2$; its increments after doubling have bounded error. The identity $B=z\prod p^{w-h}$ adds $\sum c_p\log p$ to that coefficient. Finite contents and $gB'=BN$ follow by valuations, so $\log N$ has the same coefficient and bounded error.

Substitute $B$ into $agB'/B^2$ to obtain precisely (14), including fees. The correction ranges over a finite set: the escaping part cancels in $2h-h'$. Since $r/z\to0$, convergence to 1 forces exact correction 1 eventually and unique factorization yields $\eta'=2\eta$ at every active place. Bounded discrepancies then vanish. In the escape case $w'=2w-v_p(ag)$ eventually. A late zero would force all later costs zero, contrary to recurrence. Thus $w>0$ throughout the late tail. Comparing with the actual row forces $v_p(\widehat b+r)=w$, hence $p\mid r$ and the minimum fee rule forces $p\mid g$. This is impossible for 2 and gives $p^t\le\prod g<2^t a_{\rm start}/a_{\rm end}$ over arbitrarily long late stretches for odd $p$, impossible as well. An extra nonrecurrent place would invalidate this zero-to-contradiction step.

Conversely eventual vanishing gives $B=z$, $N=(z+r)/a$ by transport and (13) by (14). These integers have the required oddness, reducedness and exact fees by the same valuations, and gap and threshold give an ordinary greedy tail. In the general paid case, the stated equivalence at R231 is with **eventual zero discrepancies**, not merely with existence of some ordinary orbit. Read “recovery” at R370 as recovery of the comparison from the actual contents, not just ordinariness of some comparison without matching orders. The escape contradiction does not equate the valuations of two arbitrary legal paths. On periodic unit-fee words, every active order of any ordinary or legal denominator vanishes by persistence to a forbidden head, so an ordinary comparison tail does give zero discrepancies there. This is the class used in C1. Arbitrary active tuples need not equal their contents.

## 5. Fixed cycle O

### Local charts and the two alternatives

The eight adjacent pairs satisfy coprimality, alternating parity and the strict gap bound. Active denominators and labels are all units by persistence ($g=1$). I evaluated the block maps over the rationals before reducing their images, including entire small lifted disks, not just a mod-prime derivative check.

|Prime|Initial phase|Simple roots|Other one-digit survivors|
|---:|---:|---|---|
|13|0|4, 11|none|
|13|4|6, 9|none|
|11|2|4, 5|none|
|11|6|1, 3, 6, 8|10|

At the last input of a block the numerator must contain $p$ through $b+r$, since $b$ is a unit. Before that, no division by $p$ occurs. On each simple disk all congruent-input secants have unit numerator, so differences lose exactly one digit at block level. The $p^k$ inputs in that disk modulo $p^{k+1}$ therefore map bijectively to outputs modulo $p^k$. The image includes nonunits; legality of a **following** branch selects the appropriate outputs. No simple inverse is assigned to 10. The entering $11$ chart at 9 gives $9(9+11)/8\equiv6$, then $6+16=0\bmod11$; both derivative numerators are units.

At 2, $13+11=24$ has order 3, giving the initial class modulo 16 and secant loss 3. At an odd start $x$ with heads $(a,R,c)$ the first output is $x(x+R)/a$, which must be $R-c\bmod 2R$. Direct enumeration gives $1,7\bmod8$ and $7,9\bmod16$. The condition depends only on the class modulo $R$ since shifting by $R$ changes the product by a multiple of $2R$. Within the class the first secant numerator is $2\bmod4$, the next odd; net loss $v_2(R)-1$. Modulo $2^{k+v_2(R)-1}$ the disk has $2^{k-1}$ elements, exactly the odd outputs modulo $2^k$. Inverse choices therefore nest with growing precision. Independent choices at the three places give paths; CRT replays need not agree across lengths.

The 13 charts exhaust the unit possibilities. Pulling back all outputs under the two disjoint choices per block gives normalized measure $(2/13)^k$. An arithmetic progression with nonempty admissible tail refines to one preserving parity and reducedness and dense in a 13-disk. Closed tests containing it at each depth contradict that measure. For another phase the finite polynomial to phase zero is nonconstant. Choose a point of nonzero derivative inside the disk; scaling the variable by a sufficiently high prime power and dividing the increment by the scaled derivative gives linear coefficient 1 and all higher coefficients divisible by 13. Its secants are units, hence its image contains a disk. This proves only L3 exclusion.

**First L4 reduction.** Failure of convergence to infinity at both fixed pairs gives a bounded subsequence separately for each. B3 for finite $S$ then supplies an ordinary tail on the active coordinates; the sign test cannot be suppressed. Such a tail forces both tests to equal 1 thereafter. A pair never agreeing on a rational would instead have full limit-set closure at each cut, and a nontrivial common denominator escapes. Returning to phase zero gives existence at that rotation, not a prescribed prehistory.

**Second L4 reduction.** Here the exterior is the B4 comparison and $w=0$. For each odd $p=11,13$ write $h=v_p(z)$, $h'=h+v_p(z+r)-v_p(a)$. Negative order persists and gives $E=v_p(a)$. A unit cannot acquire positive order on the row entering a $p$-head, since there $p\mid r$ and $p\nmid a$. At a $p$-head a unit might stay a unit, become positive through extra cancellation, **or become negative**. The proof needs to allow those possibilities. Once positive away from a head, $h$ does not decrease before entry, gains at least one on entry, and loses exactly one on the head. If positivity first occurs as the **output** of a head, start this argument at that output. Thus positive post-head orders are nondecreasing and bounded by B4. Eventually there is exactly one gain on entry, none elsewhere between heads, and one loss on departure. Hence $E=h-1\ge0$ on late positive entries, $E=h+1$ on positive heads, $E=h$ on intervening positive rows, and $E=0$ in an eventual all-unit regime. Both odd corrections are eventually nonnegative, and each nonunit regime contributes at least one on its own late heads.

At 2, negative order means $E_2=v_2(a)$, equal to 4 at phases 2 and 4. Positive order on an even head gives $E_2=h+v_2(a)\ge4$ since $r$ is odd. Either scenario occurring infinitely often gives $R\ge16(1+r/z)>11$ infinitely often on the sampled even phases. Otherwise 2 is eventually a unit at every even head and therefore at odd heads as well: a positive odd-head input cannot drop before the next even head, and negative order persists. A nonunit odd regime now gives $R\ge p(1+r/z)>11$ at phase 1 or 3, strictly even at 11. In the remaining case all discrepancies vanish. Finitely many phases permit selection of a **fixed** phase. Any nontrivial comparison denominator starts a negative regime somewhere.

**Pointwise stress test.** The probe's stronger “$E_2\ge4$ on every phase” is false, not asserted at R295. With $z_0=25$, $z_1=225/2$, $E_{2,0}=1$ and all later odd heads have $E_2=0$. Odd nonnegativity is only eventual: $z_0=28$ gives $E_{13,0}=-1$, and $z_0=110$ gives $E_{11,0}=-1$. All three are permitted comparisons. The timing qualifiers in R293–295 save the result.

### Packet adversary

Each aligned Thue–Morse pair consists of complements, hence no constant triple. An alternating five would give a constant triple after parity decimation, impossible. So a length-five match has an equal adjacent pair, necessarily beginning at an odd index on both sides. An odd shift cannot work for length five or longer. At an even shift, taking the longer parity subsequence preserves equality after removing a possible common complement, halves the shift and retains at least half the length. Induction gives strict $<5d$.

In `0001 u 1 v 1` the triple-zero starts are exactly packet starts, including across boundaries. A match of length at least $5d+16$ must align a marker, so $8\mid d$. Removing two partial ends loses at most 14 symbols. There are at least $5(d/8)$ full matched packets and thus as many matched $u$ bits at distance $d/8$, a contradiction. The independent finite test even treats free bits as independent wildcards per comparison.

Different streams give distinct initial 13-values by forward determinism and disjoint disks. There are continuum many streams, only countably many algebraic numbers, and a nonconstant rational polynomial cannot send a transcendental input to an algebraic output. After deletion, $H_{13}=\infty$ at every cut. This proves existence, not transcendence or irrationality for a specified free-bit stream. Conversely no algebraic legal short-match address is exhibited by deletion. The literal negative assertion at R307 would require separate support. The packet conclusion concerns the **active-pair** alternative, not the behavior of an independently chosen rational exterior.

### C2 — independent replay and infinite witness

At exterior primes all divisors are units. The formal comparison is positive and increases ($z/a>3$ persists), with denominators supported on $S$. On the specified simple active paths $D$ is a unit at 11 and 13 by the charts, and at 2 has order zero on even heads and one on odd heads since $4\mid r$ there. Thus stripping $S$ from the positive exterior numerators and restoring the indicated 2-factor for $D$ computes all three finite contents. Placewise multiplication gives $B'=BN$. This is a family of single coherent paths, not independently chosen values per row.

I independently selected gaps by $(a-b)\bmod2a$, checked strict bracketing by consecutive odds, reduced with $(r,bn)$ and compared the stripped contents. From $8/24292165005$ there are 16 unit-fee rows of the word. All three contents agree through 14; $B_{15}=b_{15}$ and the derivative still agrees there. At row 15, $n\equiv110\bmod121$, $(n,26)=1$, so $N=n/11$, violating $aN=B+r$. This is a **content failure, not an ordinary gap failure at 15**. Cut 16 has 2,043,003 bits and 11-order one. The prescribed next gap 11 would force fee 11, not one. At every subsequent formal 11-head the order is at least two, the correction exponent at least three. The finite correction set on those rows omits 1; multiplying by a real factor tending to 1 still leaves a positive separation. The two leading height laws coexist with failure.

I tested primality by trial division, found phase cycles by tortoise and hare, then replayed a complete preperiod and period modulo $p^2$. In the zero case the zero phase loop is not reported as a return. All first critical depths were one; $D_0=48584330021=149\cdot8941\cdot36469$. For noncritical cycles I iterated the original rows directly modulo $p^4$ for the full $\ell d$ steps, **not** via a Taylor jet. The multiplier is the product of the row derivatives modulo $p$, with order found by first return to 1.

|$p$|critical rows before repeat/zero|$\mu$|$\ell$|multiplier|$d$|$(f,e)$|consequence|
|---:|---|---:|---:|---:|---:|---|---|
|8941|0|17|256|3367|8940|1,2|dormant|
|36469|0|257|624|16291|9117|1,2|dormant|
|197|7|14|16|84|28|1,2|dormant; order 3 at $\ell d p$|
|149|0,30|33|16|138|148|1,2|last hit 30|
|13921|2|122|—|—|—|—|only label 121, then zero|
|19|5|2|8|0|—|—|critical every 8 from 5|
|5851|6|5|280|0|—|—|critical every 280 from 6|

For the first three, after cut 257 inclusive, (8) and unit transport give the **least** common phase-preserving cube lag
$$
\operatorname{lcm}(256\cdot8940\cdot8941,\ 624\cdot9117\cdot36469,\ 16\cdot28\cdot197)
=121968310254178093655040.
$$
The lcm is computed; minimality and all later times follow from the proof, not from simulating that many rows. At 8941 changing the initial value by a multiple of $8941^2$ preserves the first depth one and all later unit tests by the deterministic mod-prime orbit. Thus all contents survive; this is not a uniqueness result for the point.

## 6. Verification boundary and reproduction

Run from the lab root:

```sh
python3 -B theory-exploration/round11/r11-redteam/verify_r11_rt_o.py
```

Observed exit **0**, last line `R11-RT-O PASS: finite tests only`. Standard library only, exact arithmetic, no project imports, file I/O or search for an infinite seed. The original command at R383 also exited 0 and reproduced R386. Its success was not used to establish any theorem.

|Audited code|Independent control and limitation|
|---|---|
|V8–50, 53–114|Optimization guard, exact least-odd choice, reduction and secant identities checked. Independent code uses gap residues, a signed defect recurrence, stronger label divisibility and cumulative locked mass. It requires actual high 2-layers, split bases, absorption and echoes in the finite suite.|
|V117–130|682 executions, 2,187 rows, 611 paid, 1,954 live packs. V118 and V119–120 both include (9,67). Deduplicating gives **681, 2,185, 610, 1,952** respectively. V129 only tests nonemptiness; the new script compares the full execution counts.|
|V133–186|Rational disk images including the singular class, two independently assembled CRT cylinders, full 16-row ordinary replay and stripped contents.|
|V189–268|V's degree-three truncation is valid for displacements divisible by $p$ modulo $p^4$ with unit divisors. V261 checks (7) only in the multiplier branch; the independent graph test includes critical cycles, checks reflections and locates the actual absorbing label. Direct iteration confirms the jet outputs.|
|V271–292|540 sample evaluations, 17 close and 523 spikes, not distinct inputs or an asymptotic test. Independent check uses maxima of fractional-part numerators and includes equality at the doubling threshold.|
|V295–324|4,140 group-element checks, not 4,140 independent limit proofs. Rebuilt the offset classes by modular periods and computed actual least shifts for signed numerators. Checked escaping 3-order 256 after eight rows, not that the entire denominator is a pure 3-power.|
|V327–371|40 baseline rows, 8 even and 11 odd threshold events. V360–367 conditions on favorable exponents and cannot prove eventuality. Additional controls include unfavorable transient signs and the paid version of (14).|
|V374–396|2,048 coded symbols; V uses one chosen stream. Wildcards in the independent check cover every free-bit assignment in this prefix, not infinite transcendence.|

The explicit controls are finite. In particular no frequency estimate, inverse-limit existence, infinite lift, universal short-match conclusion or cycle exclusion is inferred from a script exit. At R376 if a fixed pair diverges then for each threshold $K$ all sufficiently late cuts have supremum above $K$, hence some offset at each such cut has limsup above $K$. Conversely infinitely many ratios above $K$ imply limsup at least $K$; varying $K$ suffices. This checks the proposed quantifiers, not the existence of the spikes on every path. The open decisions at R376–378 remain research targets, not consequences of the witness.
