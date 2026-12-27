SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R12-O · The height window for a common integer

**[OPEN] L4 of $O$ is not decided here.** I have neither an ordinary infinite start nor an exclusion of the exceptional trajectories. **[OPEN] HighExclusion** also remains open. There is a distinction between what failed as a proof method and what failed as a mathematical assertion.

* **[PROVED — PAPER] A.** Replace infinite scans at a cut by *finite* scans between a trial modulus and its square. At any prescribed finite threshold, consecutive quiet scans give an exact quadratic orbit of bounded-denominator rational numbers, not independently small CRT representatives. In fact only one pair has to be scanned, with a residual unit check on the reconstructed integers. At the opposite extreme, on a product law of genuine active paths, each pair has a spike in **every six consecutive windows** eventually. The same paths pass the small-moving-target precision tests. Neither a probability-one conclusion nor an integer criterion decides the exceptional set.
* **[CONDITIONAL — ES] B.** A uniform moving-target estimate, including the maximum of the precision sums over **all earlier cuts**, moving polynomials in several cuts, and varying prime sets. The dependence on the splitting field matters. This is not an application of the qualitative theorem to new lists. One consequence for arbitrary heads is two new prime bases at **every** sufficiently late row, with nearly full log mass on fresh bases and a positive proportion on their radical.
* **[PROVED — PAPER] C.** Every non-ordinary-tail comparison is anomalous on a fixed one of phases **1, 2, 3 on every sufficiently late lap**. The correction vector actually stabilizes by phase. This uses a no-return calculation at 2. It does **not** show there are no ordinary comparisons.
* **[PROVED — PAPER] D (D3–D4).** The same five-prime support admits bounded high words and unbounded words with $a_{i+1}/a_i\to2$, unit fees, genuine infinite local paths, and finite exterior contents with the right leading heights and layer spacing. Even a specific joint dormant-prime delay survives. This refutes a forced-collision or forced-payment implication from these data alone.
* **[CONDITIONAL — ES] D2.** The changing-support radical test depends on ES and excludes power-fast saturation on thin supports.

## 0. Objects and evidence

[PROVED — PAPER] I use the fresh suffix and the notation of [R11-O §§2–5](../../round11/r11-O/report.md), [R10-O §§2–5](../../round10/r10-O/report.md), [R11-F §§2–3](../../round11/r11-F/report.md) and the [R11-O audit](../../round11/r11-redteam/report_O.md). The original rule excludes used labels. In an infinite run the selected odd labels increase, and infinitely many labels are skipped by divergence. At a sufficiently late skip one can restart with reciprocal $b/a>3$ above all used labels. From there, with $n$ the least odd integer $\ge b/a$,
$$
 r=an-b,\quad 0<r<2a,\quad g=(r,bn)=(r,b^2),\quad
 a'=r/g,\quad b'=bn/g=F(b),\quad
 F(X)=X(X+r)/(ag),\quad D=2b+r.                         \tag{1}
$$
Here $(a,b)=(a,r)=1$; multiply $bn$ by $a$ modulo $r$ for the gcd. Zero gap and head one terminate. The reciprocal evolves by $x'=x+x^2/s>n$ with $s=r/a$. Thus freshness persists. Write $G_t=\prod_{j<t}g_j$, $H_i=\log b_i$ (natural logs). On an infinite ordinary trajectory
$$
 G_t a_t<2^t a_0\quad(t>0),\qquad H_i=\lambda2^i+O(i+1),\quad
 \log n_i,\log D_i=H_i+O(i+1),\qquad\lambda>0.           \tag{2}
$$
Multiply the gap inequalities; then $H_{i+1}-2H_i=O(i+1)$, so sum the normalized increments and bound the geometric tail. Positivity follows from $x'>x^2/2$. The error is bounded on a finite alphabet.

The local model imposes (1), gap congruence, exact fee valuations, oddness and reducedness in the integer completions, not a real order there. Every fixed finite legal prefix has arbitrarily large ordinary replays by finite precision pullback and CRT. On $O=(8,11,16,13,16,11,8,13)$ in cyclic order from phase zero, $g=1,r=a'$; all denominators and labels are units at $S=\{2,11,13\}$ by persistence to a head divisible by the prime. No other place constrains legality. L4 asks for one positive ordinary infinite orbit, not a sequence of replays.

### Local data used below

[EXACT COMPUTATION] Four rows starting just after a $p$-head finish at the next such head. Iterate the first three modulo $p$ with units and require the final input $-r\bmod p$. The simple input lists (all $D$ units at $p$) are
$$
 (11,2):4,5;\quad (11,6):1,3,6,8;\quad
 (13,0):4,11;\quad (13,4):6,9.
$$
Only the second list has an additional candidate, 10. Its entire disk exits to 7 modulo 11, not 4 or 5. At 11 the initial two rows have two simple entrances: $2\mapsto6\bmod11$ with $(D_0,D_1)\equiv(4,6)$ and $9\mapsto6\bmod11$ with $(D_0,D_1)\equiv(7,6)$ modulo 11. At 2 the first row uses $13\bmod16$; odd-start pairs $(a,R,c)$ take residues $1,7\bmod8$ for $R=8$ and $7,9\bmod16$ for $R=16$.

[PROVED — PAPER] For equal-disk inputs the secant multiplier is $(X+Y+r)/(ag)$. A simple odd block loses precisely one digit. At 2 an odd-start pair has numerator orders one then zero and loses $v_2(R)-1$ digits in total. The first row alone loses three bits. Within each listed disk, the prescribed integrality and oddness hold; counting inputs and outputs at each precision by the exact difference law gives surjectivity onto the full output ring (the odds at 2). Future branches restrict the outputs again. Nested inverses therefore admit independent choices. In particular **every** legal infinite path has unit $D$ at 11 and 13, and $v_2(D)=0,1$ on even and odd heads respectively. This includes eliminating the singular class, not assuming it simple.

## A. Two-prime separation at the actual height scale

### A1. Finite scan and cross-time rigidity

[PROVED — PAPER] Set $u_i=\widehat b_i-3a_i-1$, $[u]_m\in[0,m)$ the CRT residue, $k_m=m-[u]_m$ (strictly positive also at zero residue), $\rho_m=m/k_m$. R11-O B2 uses
$$
 \Gamma_q(u)=\sup_{h\in\mathbb Z}\limsup_{n\to\infty}\rho_{2^{n+h}q^n}(u).
$$
**[REFUTED]** Divergence for every fixed offset does not follow. In the audit's example $\sum_{j\ge0}6^{j^2}$ the non-eventually-periodic digits exclude a common rational but $[u]_{6^n}<6^n/5$. The offset may depend on the threshold. Below the scan is a different, finite observation, not an exchange of sup and limit.

Fix $q=11$ or 13 and any rational $K>1$. There are computably selectable constants $W,D_*>0$ depending only on $q,K$. Take **any** integer $C\ge1$, put $L_i=C2^i$, $M_i=(2q)^{L_i}$. Call cut $i$ quiet if
$$
 \rho_m(u_i)\le K,\quad m=(2q)^n/(2^s q^t),\quad
 L_i\le n\le 2L_i,\quad 0\le s,t\le W.                    \tag{3}
$$
Start late enough for positive exponents. These are fixed offsets $t-s$ from a finite list. The last central modulus at $i$ is precisely the first at $i+1$.

**Finite selector.** On the circle, the points whose $2^s q^t$ multiples all miss the open arc $(1-1/K,1)$ form a finite set. Indeed the set is closed forward invariant and proper; apply the multiplication theorem proved in R11-O B2 (multiplicative independence follows from unique factorization). Its points are rational by finiteness of their doubling orbits. Take $D_*$ clearing their denominators. By compactness some finite square $0\le s,t\le W$ already forces
$$
                  \|D_* x\|<\delta=1/(1000D_*).
$$
For a constructive selection enumerate pairs $D_*,W$ in order of sum, testing containment of the finite closed survivor set in these open intervals by rational endpoint comparisons, including isolated points. This terminates; no quantitative orbit-density theorem is assumed. For example $K=4/3,D_*=1,W=10$ works by successive doubling of a representative constrained to $[0,1/4]$.

Apply this to $x=[u_i]_{(2q)^n}/(2q)^n$; multiplication by a divisor reads exactly the smaller modulus. Write $Y_n$ for the centered integer residue of $D_*u_i$ at $(2q)^n$. Then $|Y_n|<\delta(2q)^n$ and consecutive $Y_n$ coincide since $(1+2q)\delta<1$. Thus
$$
 Z_i=Y_{L_i}+D_*(3a_i+1),\quad
 |Z_i|<M_i/(100D_*),\qquad Z_i\equiv D_*\widehat b_i\bmod M_i^2             \tag{4}
$$
at every sufficiently late quiet cut. The size bound absorbs the bounded translation.

**Cross-time step.** For two consecutive quiet cuts, the ordinary integer
$$
              a_iD_* Z_{i+1}-Z_i(Z_i+r_iD_*)               \tag{5}
$$
is divisible by $M_i^2$ by (1),(4). Its absolute value is smaller than $M_i^2$ by $a_i,r_i\le16$, $M_{i+1}=M_i^2$ and (4). It is **zero**. This is where simultaneous residues become a common orbit: a different small representative at each scale cannot independently accommodate a nonzero carry.

If the pair is quiet eventually, $z_i=Z_i/D_*$ follows the actual quadratics and is integral: a negative order would at least double in magnitude at every subsequent row, impossible for a denominator dividing $D_*$. It equals the tested coordinates exactly. Indeed its precision of agreement tends to infinity by (4), whereas a nonzero difference at a late cut loses one digit per odd-prime four-block and ten bits per dyadic lap ($3+3+2+2$), by the secant orders in §0. One can also apply the row formula directly at high precision. Zero is impossible by the units. The normalized real sequence $z_i/a_i$ strictly increases and eventually exceeds 3: while nonzero its increment is $\ge 1/(2\cdot16^2)$ by integrality. Conversely, an ordinary tail in the tested coordinates is eventually quiet for every $K$ with $C$ large enough by (2). This converse is for an actual matching tail, not for arbitrary profinite coordinates attached to an ordinary exterior.

**Consequences.**

1. Both pairs eventually quiet (even with different constants) imply an ordinary tail: the shared 2-coordinate identifies the two integers; all missing integrality, label, fee and gap tests are now supplied. Conversely an ordinary tail gives both. Return to phase zero for existence; there need not be ordinary prehistory.
2. In fact with just one eventually quiet pair, test the reconstructed $z_i$ at the *missing* odd prime $p$ for $p\nmid z_i$ infinitely often. This suffices for existence, without matching the original $p$-address. A positive order away from a $p$-head persists, gains at least one on the incoming row and loses just one on departure. An initial positive order **at** a head can first be discarded. Infinitely many unit cuts thus give eventual units, hence unit labels by $n_i=z_{i+1}/z_i$. The exceptional one-pair possibility is a permanent prime factor of the integer denominator coordinates, not necessarily an ordinary label sequence.
3. On any path with no matching ordinary active tail, **one fixed pair** has nonquiet cuts infinitely often for *every* $C,K$ with the selected stencils. Otherwise each pair would have some eventual quiet test. This is a finite-window alternative alongside R11's stronger-in-time infinite scan. It does not imply a large ratio at every offset or that the two pairs spike together.

### A2. What scale is and is not informative

[PROVED — PAPER] Even a positive integer $u\to\infty$ has large shift ratios near its own size. For fixed $K$ choose a finite set of offsets $h$ so that $h\log 2$ modulo $\log(2q)$ is a sufficiently fine net, using irrationality and the elementary rotation argument in R11-O B2. Then for all large $u$ some $m=2^h(2q)^n$ lies strictly between $u$ and $u/(1-1/K)$, and $\rho_m>K$. The net can use a strictly smaller interval inside this one. These are **not** the super-height windows obtained by choosing $C$ large. Conversely arbitrarily large moduli at one cut need not say anything about the next lift unless the size/precision comparison in (5) is enforced.

**A joint integer ledger.** For ordinary $i>j$ in the same phase put $B=b_j$, $d\in\mathbb Z$, $w=b_i-B-d\ne0$. At all primes of $B$ the heads are units. Modulo $B^2$ the linear factors $r_t/a_t$ telescope to one, so $b_i\equiv B\bmod B^2$. For any active modulus $m\mid w$ (one can use the lcm of the two pair moduli), set $G=(B^2,d)$. Then
$$
 mG\mid w,\quad
 \log m+\log G\le
 \log |a_iN_i-a_jN_j-d|\le\log(b_i+B+|d|),              \tag{6}
$$
where $B=C(\widehat b_j)$ and $N_t=C(\widehat n_t)=n_t$ on the diagonal; $r_i=r_j$. Here $C(\widehat y)=\prod_p p^{v_p(\widehat y_p)}$ denotes content, not the trial integer in (3). We used $(m,G)=1$, and **not** the product of two overlapping 2-parts. For a positive shift $k$ of $u_i$ take $d=3a_i+1-k-B$. When $j$ is far earlier and $d$ small in log height, B below changes the left side to $o(H_i)$ even with moving supports. For nearby $j$ and $d=0$ keep the $2\log B$ charge separate. A large *relative* spike may still have $\log k\asymp H_i$, so that B does not apply. On arbitrary profinite inputs there is no identity putting their contents on the middle line of (6).

**A sharper common-factor calculation for this specific cycle.** [PROVED — PAPER] Write $i=j+8s$, $s>0$. For each prime $p\mid B$ other than $3,271$, put $f=v_p(B)$. Then
$$
                    v_p(b_i-B)=2f+v_p(s).
$$
Indeed the phase-$j$ lap at zero has the form $P(X)=X+c_j X^2+\cdots$, with
$$
 c_j=\frac{1}{a_j}\sum_{t=0}^7\frac{a_t}{a_{t+1}}
     =\frac{2439}{286a_j},\qquad 2439=9\cdot271
$$
(cyclic subscripts). This follows by composing in $x=b/a$, where quadratic coefficients add. The coefficients are integral at $p$ and $c_j$ is a unit. For $Q=P$ the displacement at $B$ has order $2f$ and $Q'(B)\equiv1\bmod p$. Generally, if $Q$ has these derivative and integrality properties and displacement $\Delta$ of order $l\ge2$, iteration gives $Q^t(B)-B\equiv t\Delta\bmod p^{l+1}$. In summing the first $p$ increments modulo $p^{l+2}$, quadratic errors vanish since $2l\ge l+2$ and the linear correction vanishes since $p\mid\sum_{t=0}^{p-1}t$. Thus $Q^p$ has displacement order $l+1$ and again derivative one modulo $p$. This proves the formula. In (6) one can replace $B^2$ inside $G$ by $B^2\prod_{p\mid B,\ p\notin\{3,271\}}p^{v_p(s)}$; at these primes if $v_p(d)$ differs from the displayed order, the shift has precisely the smaller order. This is a cost for the actual lag, not a reason that such a lag must occur.

### A3. A quantitative stress test on actual addresses

[PROVED — PAPER] Use independent uniform symbols in each simple chart in §0, with the fixed entrances. At either odd place the probability of a specified disk of depth $l$ at any cut is at most $c\,2^{-l/4}$: agreement to that depth loses at most one digit per row and hence fixes at least $\lfloor l/4\rfloor-O(1)$ independent symbols. At 2 a bound $c\,2^{-l/8}$ follows from loss at most four per row and a symbol every two rows. These are upper bounds even if the disk center is algebraic in an extension: any two rational-local inputs in it agree to that depth.

Six consecutive quiet windows at one pair determine the six rational lifts from the first by (5). There are $O(M_i)$ possible first numerators. Each possible last lift prescribes a $q$-disk of depth at least $64L_i-v_q(D_*)$ by (4). Thus the probability is
$$
                  O_{q,K}((2q)^{L_i}2^{-16L_i}).
$$
It is summable. By the union bound on tails, almost surely at each pair every sufficiently late run of six contains a spike, simultaneously for all integer $C$ and rational $K>1$. This proves existence by quantitative cylinder estimates on **all three** places, not selection by deleting the algebraic inputs at 13.

Moreover for fixed degree $d$ and $\epsilon>0$, algebraic targets given by integral polynomials of degree $\le d$ and log coefficient size $\le\eta2^i$ number at most $d(2\exp(\eta2^i)+1)^{d+1}$ at each place. The disk bounds with $l=\lfloor\epsilon2^i/\log p\rfloor$ and sufficiently small $\eta=\eta(d,\epsilon)>0$ are still summable after this multiplication. Intersect over integer degrees and positive rational errors. Almost surely **every** family of bounded-degree subheight targets has maximal active precision $o(2^i)$, even chosen after observing the path. The same union bound works for degree up to $\sqrt{\log(i+2)}$ and log size $\le2^{(1-\sigma)i}$ for any fixed $0<\sigma<1$, since the log of the count remains $o(2^i)$. These tests include any earlier cut supplied as a *rational* target of subheight, not the assertion that the local coordinates are themselves rational. It demonstrates the small-target test's compatibility with escape from (3). It cannot remove an exceptional ordinary point, which would also pass that precision test by B.

## B. Moving the targets and the places

### B1. Precise external dependence

[PROVED — PAPER] The fixed-list argument in [R11-F O1](../../round11/r11-F/report.md) uses [Bilu, Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5). In dimension two the vector $(X,1)$ and forms $X,Y$ at infinity, $X-\beta Y,Y$ at finite places, give the precision coefficient $1+o(1)$ for a *fixed* finite menu, without a last-exception height. Pulling back an earlier integer $b_j$ instead gives roots of $P(T)-b_j$; even bounded degree need not put them in one fixed number field. A bound on the number of exceptional lines for each new system would not control one point per system.

**External input ES.** I use the single-point height statement in [EffectiveSubspace, definitions and lines 46–66](https://math.mit.edu/~drew/alpoge-anon-claude/projects/11-abc-roth-subspace-class-groups/logs/EffectiveSubspace.lean) of Alpöge and collaborator(s), with the linked [proof/statement comparison and kernel-check record](https://math.mit.edu/~drew/alpoge-anon-claude/projects/11-abc-roth-subspace-class-groups/#EffectiveSubspaceProved). This December 2026 external Lean release is unrefereed and locally unverified. The public statement file contains `sorry`; the linked record concerns a separate solution. We assume the following specialization (7), not a quantitative subspace-count estimate.

Let $E$ be a number field of degree $e$, $R$ a list size, $T$ a finite set of finite places. Use the projective absolute logarithmic height, sup norms, archimedean multiplicities, and finite norms $(N\mathfrak p)^{-\operatorname{ord}_{\mathfrak p}}$ ([normalization](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/NumberField/Completion/FinitePlace.html)). Let $h_L$ be the maximum coefficient-vector height **with 1 prepended**. At each infinite place and each place in $T$ choose a linearly independent pair from the list. For nonzero $x\in E^2$ form the product of the two $|L(x)|_v/\|x\|_v$ at each such place, using the indicated multiplicities. For integer $t\ge0$ the small-product threshold is $\exp(-(2+1/(t+1))e h(x))$. If the product is at most this and
$$
 h(x)> {\cal B}(R,e,t)
 \left(1+h_L+\log|\operatorname{disc}E|+\sum_{v\in T}\log N\mathfrak p_v\right),
$$
$$
 {\cal B}=2^{(16(R+3))^{76}(e+1)^7(t+1)^6
                 (1+\lfloor\log_2((e+1)(t+1))\rfloor)^7},       \tag{7}
$$
there is a nonzero orthogonal vector of projective height $\le144(1+h_L)$. This is the dimension-two substitution $4^2(2+1)^2=144$. In particular the price of the place set in (7) is **not** just its cardinality.

[CONDITIONAL — ES] Here is the useful corollary, with its field issue made explicit. For $X>1$ an integer, take a finite Galois-stable set $\mathcal R$ of roots, $E$ its splitting field, and a finite set $P$ of rational primes. Use the two coordinates and $X_1-\beta X_2$ for all $\beta\in\mathcal R$, so $R=2+|\mathcal R|$. Take all places above $P$. If the height test holds with $h(x)=\log X$, then
$$
 \sum_{p\in P}\max_{\beta\in\mathcal R}v_p^+(X-\beta)\log p
              <(1+1/(t+1))\log X .                         \tag{8}
$$
Here $v_p(p)=1$ in an extension and $v_p^+=\max(v_p,0)$. Choose at each finite place a maximizing root and the second coordinate, or the two coordinates for zero contribution. All frames are independent, and at infinity use the coordinates. The maximum is the same above each $p$ in the $v_p(p)=1$ convention by Galois stability. Summing local degrees over $p$ gives $e$; the log product is $-e(\log X+\text{precision sum})$. Also $\sum_{v\in T}\log N\mathfrak p_v\le e\sum_{p\in P}\log p$. A violation forces the line normal to $(X,1)$ to have height at most $144(1+h_L)$, impossible since its height is exactly $\log X$ and (7) exceeds that bound. This proves (8), including the multiplicity normalization; one cannot use one favored place above each $p$ and omit its weight.

### B2. Uniform small-height theorem

[CONDITIONAL — ES] Allow **unbounded heads**. Let $A_i$ be any nonconstant integer polynomial of bounded degree and log maximum absolute coefficient $o(H_i)$. The primes $P_i$ may vary with $\sum_{p\in P_i}\log p=o(H_i)$. Then
$$
 \sum_{p\in P_i}v_p(A_i(b_i))\log p=o(H_i),\qquad
 \sum_{p\in P_i}\max_{A_i(\alpha)=0}v_p^+(b_i-\alpha)\log p=o(H_i).
                                                               \tag{9}
$$
There is no common splitting field hypothesis, nor an assumption that the selection is independent of $b_i$. Integer roots of size $b_i$ are eventually impossible by the coefficient bound.

**Proof.** Fix $k$ first. Write $P=F_{i-1}\circ\cdots\circ F_{i-k}$, $X=b_{i-k}$; $H_{i-k}=2^{-k}H_i+O_k(i+1)$. The polynomial $A_i(P)$ after clearing denominators has degree $\le d2^k$ for $d=\sup\deg A_i$, and log coefficient size $L=o(H_i)$: at fixed depth each row adds $O(i+1)$ to twice the preceding coefficient cost, with bounded-degree convolution. Use positive integer denominators and keep any content.

Every finite root of $P-\alpha$ has multiplicity at most two. At a first critical input $-r/2$ the output $-r^2/(4ag)$ is rational of negative order at a prime of $a$, at most $-3$ if that prime is 2. Negative order changes by $w\mapsto2w-v_p(ag)$ and precludes another critical input. Thus the cleared polynomial has multiplicities $\le2d$.

For completeness, for an integer polynomial of degree $m$, leading coefficient $l$ and log size $L$, every root has height $O_m(1+L)$: $l\beta$ is integral and all conjugates satisfy the elementary root bound. The splitting degree $e\le m!$; the log field discriminant is $O_m(1+L)$ too. Indeed choose an integral linear combination of the $l\beta$ separating the $e$ embeddings, with coefficients in $[0,e^2]$: fewer than $e^2$ proper hyperplanes cannot cover that grid by counting fibers. The discriminant of this primitive integral generator bounds the field discriminant by the index formula; bound its conjugate differences by twice the conjugate bound. The trivial field costs zero. Thus for fixed $k,d$, (7) with $t=0$ holds eventually, even though the field and the primes change.

At a prime choose a nearest distinct root $\beta$ of the cleared polynomial. Every other $\gamma$ contributes at most $v_p^+(\beta-\gamma)$ before multiplicities, by the ultrametric inequality. The sum of these error charges is $O_m(1+L)$ over **all** primes: bound by the sum over all pairs and all places of the splitting field of their positive orders with log norm weights, using the product formula and the heights of the differences. Including all conjugates covers any chosen extensions. The leading coefficient costs at most $L$. Clearing denominators only increases orders. Hence the first sum in (9) is at most
$$
                     4d\,H_{i-k}+o_{k,d}(H_i).
$$
For the second, factor $A_i$ at $b_i$; negative orders from roots with $v_p(\alpha)<0$ cost in aggregate $O_d(1+\log\|A_i\|_\infty)$ by the same height argument. The maximum positive order is no greater than the sum of positive orders. This proves both bounds by taking the limsup in $i$ **first**, then using $4d\,2^{-k}$ for each fixed $k$. No moving-depth invocation of a qualitative theorem occurs.

[CONDITIONAL — ES] **Controlled growing menus.** For the second conclusion one can even use a polynomial of degree $d_i\le\sqrt{\log(i+2)}$ if both its log size and $\sum_{P_i}\log p$ are $\le2^{(1-\sigma)i}$ for fixed $0<\sigma<1$. Here use (8) on the *distinct* preimages, and factor $P-\alpha$ separately for the maximizing $\alpha$ at each prime (multiplicity at most two, independent of $d_i$). More explicitly the leading coefficient of $P$ costs $O_k(i+1)$ in positive orders; all nonnearest factors are covered by twice the all-pairs error for the union. The cleared composition has $m\le2^k d_i$ and log size $L=O_k(1+2^{(1-\sigma)i}+d_i(i+1))$ by the coefficient one-norm product bound. Each $l\beta$ has conjugates $\le 2\exp(2L)$, so the discriminant bound above is at most $O(e^2(1+L+\log(m e^2)))$ and the all-pairs error $O(m^2 e(1+L))$. For fixed $k$, $e\le m!=i^{o(1)}$, $R\le m+2$ and $\log_2{\cal B}(R,e,0)=i^{o(1)}$. These losses fit strictly inside $2^{\sigma i}$ for large $i$. Equation (8) therefore gives at most $4H_{i-k}+o_k(H_i)$, and only now do we let the fixed-depth bounds tend to zero. This does not cover degree $2^i$ or a list of independent targets at every prime of a large support.

**[CONDITIONAL — ES] Dependency boundary.** The moving-field and varying-prime conclusions assume (7). The fixed-list, bounded-alphabet version still follows from Bilu as in R11-F. Nothing in A, C, or the local constructions and elementary budgets of D requires ES. The constants in ES are effective, not a practical cutoff; little-oh hypotheses without supplied rates do not give an effective last index.

### B3. All earlier cuts, self-reference and joint targets

[CONDITIONAL — ES] For any $P_i$ as in (9),
$$
      \max_{0\le j<i}\sum_{p\in P_i}v_p(b_i-b_j)\log p=o(H_i).              \tag{10}
$$
On a violating subsequence choose a maximizing $j$. If $i-j\to\infty$ use $A_i(T)=T-b_j$. Otherwise pass to a fixed lag $m$. Clear $F_{i-1}\circ\cdots\circ F_{i-m}(T)-T$ and apply (9) **at $j$**: degree $2^m$, log cost $O_m(i+1)$, $H_j\asymp_m H_i$. Denominators cannot hurt the upper bound. These two cases exhaust subsequences. For fixed finite $P$ one may also sum the separate maxima over $j$ by applying (10) to each singleton. This last exchange is **not** asserted for unbounded $|P_i|$.

[CONDITIONAL — ES] More generally take a bounded number of cuts ending at $i$, and an integer polynomial in their values of bounded total degree and log coefficient size $o(H_i)$. Unless its value is zero, its $P_i$-part has log $o(H_i)$. Indeed on a subsequence split off the latest cluster of bounded lags, now constant lags by extraction. Substitute the actual quadratic strings from the first cut of the cluster. All earlier arguments have log size $o(H_i)$, and coefficients after clearing have that same bound. Apply (9) there, or the size bound for a constant polynomial. The zero case matters: $P(b_j)=b_i$ for the intervening composition is an **identity**, not an approximation. Self-relations of bounded degree after substitution either vanish identically in the cluster variable or are eventually nonzero by the root bound. With pairwise gaps tending to infinity and coefficient height little-oh of the **first** log height, a nonzero polynomial cannot vanish eventually along such a sequence: keep a nonzero coefficient in the last variable, induct on the number of cuts to preserve it, then use the root bound. This is bounded-complexity nonvanishing, not algebraic independence of rational numbers.

[CONDITIONAL — ES] In (6), if $i-j\to\infty$ and $\log(1+|d|)=o(H_i)$, take $P_i=S\cup\{p:p\mid B\}$ and $A_i(T)=T-B-d$. Then $\log(mG)=o(H_i)$. In particular a shift with $\log k=o(H_i)$ cannot absorb even a fixed fraction of the height at the two pairs jointly. The bound controls the *size of the modulus*, not the ratio $m/k$ for shifts of comparable log height. Fixed-point equations of growing period also need a degree check: a period $h$ gives degree $2^h$ and log coefficient cost $O((i+1)2^h)$ by the one-norm recurrence. The growing-menu bound applies within its stated range only. Matching times forced by ordinary finite-alphabet pigeonholing need not supply any proportional precision.

**[OPEN] Why this stops.** A quiet interval produces (4) with numerator possibly of log height $\asymp 2^i$, not $o(H_i)$. For an ordinary tail its reconstructed target is exactly the input. Neither (8) nor (9) forbids that equality. Conversely the paths of A3 pass the stated active subheight algebraic-target bounds while failing the scans. No estimate above forces the carry (5) to be nonzero on every path.

## C. Classifying the actual comparison orders

[PROVED — PAPER] Take $z_0>24$ rational with reduced denominator supported on $S$, iterate (1) without reselecting gaps, and use this orbit outside $S$ with **any** legal active triple. Write $B_i,N_i$ for the contents of denominator and label, $h_p=v_p(z_i)$, $h'_p=v_p(z_{i+1})$. Active orders of the legal tuple vanish. Consequently $B_i$ and $N_i$ are the prime-to-$S$ numerator parts of $z_i$ and $(z_i+r_i)/a_i$, respectively, and
$$
 R_i=\frac{a_iN_i}{B_i}=(1+r_i/z_i)\prod_{p\in S}p^{E_{p,i}},\qquad
 E_{p,i}=2h_p-h'_p .                                        \tag{11}
$$
This is R11-O (14) with its sign convention. The following eventual classification strengthens the sampling result there. Write $e_i(p)=v_p(a_i)$.

|regime at $p$|eventual $h_p$|eventual $E_{p,i}$|
|---|---|---|
|U|0|0|
|N|negative, escaping|$e_i(p)$|
|P|$w_p+e_i(p)$ for one constant $w_p$|$w_p+2e_i(p)-e_{i+1}(p)$|

Here $w_p\ge1$ for an odd prime and $w_2\ge5$. These are alternatives for the orbit, not a claim that every formal combination is attainable.

**Odd primes.** Negative order is absorbing by (1). From positive order just after a $p$-head the order stays fixed until entry, gains at least one there and loses one at the head. If the post-head order exceeds one the gain is exactly one forever; from one it either remains one or jumps once to a larger constant. First positivity from a unit cannot occur as the output of the row entering a $p$-head since $p\mid r$ there. This proves the table, allowing a nonunit outcome at a unit head input.

**Dyadic no-return calculation.** At an odd head let $w=v_2(z)$ and $R=2^e$ be the next head. For $w>0$ the order at the next odd head is
$$
    w_{\rm new}=\begin{cases}
       2w-e & w<e,\\
       >w & w=e,\\
       w & w>e .
    \end{cases}                                               \tag{12}
$$
Indeed the intervening order is $w+v_2(z+R)>0$, and the next gap is odd. A negative order escapes. Above four the order freezes; four must increase at the next $e=4$ if not before. One escapes; two at $e=3$ goes to one; three at $e=3$ increases and at $e=4$ goes to two. The only apparent reset is **two at four**. Write $z=4u$ with $u$ a dyadic unit. For either such pair $(a,16,c)$ the output is
$$
 \frac{u(u+4)}a\left(16\frac{u(u+4)}a+c\right)
 \equiv 5c/a\equiv3\pmod8 .
$$
At phase 3 an input $x\equiv3\bmod8$ gives $x(x+16)+13\cdot11\not\equiv0\bmod16$, hence escape. At phase 5 it gives $x(x+8)+11\cdot13\equiv0\bmod16$, hence positive order at phase 7. That pair has $e=3$, followed by $e=4$ at phase 1: one or two escapes, three or more reaches the high regime. Thus a reset cannot lead back to indefinite units or repeated resets. If every late odd head is a unit, the intervening even heads are units too. In the frozen case the even order is $w+e$. This proves the full table without assuming nonnegative corrections during the transient.

**Outcome.** All eventual exponents are nonnegative. If 2 is in N or P, phase 2 contributes at least $2^4$; otherwise if 11 or 13 is in N or P, phase 1 or 3 contributes at least 11 or 13 respectively. The real factor is strictly greater than one. Therefore, unless all three regimes are U, one fixed phase in $\{1,2,3\}\subset I$ has $R_i>11$ on **every** sufficiently late lap. In UUU the comparison is a fresh ordinary tail: integrality away from $S$ and the unit tests in $S$ give odd integral labels and reduced denominators with fee one, and $z_i/a_i>3$. Conversely an ordinary infinite comparison tail must have UUU by persistence. A nontrivial initial denominator already forces N.

* **(i) [PROVED — PAPER]** Every comparison that never becomes an ordinary tail is anomalous in the stated stronger sense. The distinction is eventual ordinariness, not just failure of the first row.
* **(ii) [OPEN]** No ordinary comparison exists. This would require excluding UUU for **all** integer seeds $>24$.
* **(iii) [OPEN]** An ordinary comparison exists. One such UUU seed would suffice. Neither statement is deduced from (i).

**Coupling to A1.** Suppose the pair $(2,q)$ is eventually quiet. Restart its reconstruction at a sufficiently late phase zero. At the missing odd prime $p$ only U or P is possible because the reconstructed orbit is integral. In P every late $p$-head has correction at least $p^3$ by the table; in U the ratio tends to one. Thus infinitely many $R_i\le11$ on just the missing head phase, **computed with that reconstruction as the exterior**, suffice for L4. For an unrelated exterior the inference is invalid.

Changing active addresses alone cannot affect **any** $R_i$ in (11). To couple them back one must identify the same integer, as in (4)–(5), or test an exterior reconstruction against active residues. Even full unshifted contents cannot certify equality of the original active tuples. Thus choosing an anomalous exterior on a legal address does not exclude an ordinary realization on that or a different address.

## D. Independent HighExclusion attack

### D1. From layers to fresh bases, with no cap

[PROVED — PAPER] This is about an **ordinary** orbit. Write $T_i=\lfloor2^{i/4}\rfloor$, $L=\lfloor i/3\rfloor$. Outside the support $P_i$ defined below, the following spacing and disjointness statements hold for the bases of $n_i,D_i$ for all sufficiently large $i$. They do not assert that any bases remain.

* The two retained base sets are disjoint and new relative to $b_0$ and **all** earlier $n,D$. They miss the entire head, gap and fee support through $T_i$.
* A retained label base persists in the denominator and has no more label or derivative marks through $T_i$. For a retained derivative base, all successive marks ($D$ or $n$) through $T_i$ are separated by more than $L$; a label is the final mark. This holds at **depth one**, not just on a high layer.

**Proof.** Form a forbidden support $P_i$ by taking primes of the following integers; the list is allowed to depend on the orbit.

1. $2b_0$ and all $a_tg_tr_t$ through $T_i$.
2. For each starting row $j$ through $T_i$ set $(U,V)=(-r_j^2,4a_jg_j)$ at $t=j+1$, advancing to $(U(U+r_tV),a_tg_tV^2)$ after each cut. Include the nonzero defects $2U+r_tV$ and $U+r_tV$ for $1\le t-j\le L$, $t\le T_i$.
3. Earlier $D_j$ for $j<i/2$; for $i/2\le j<i$ include the same two defects from $j$ to $i$ even if outside the short window.

Indeed $Vb_{j+1}-U=D_j^2$ and the difference propagates by multiplication by $Vb_t+U+r_tV$. A later derivative or label on the same prime divides the corresponding defect (use $b_t+r_t=a_t n_t$). Nonvanishing follows from critical escape as in B2. The log size at distance $d$ is $O((j+1)2^d)$ by doubling with $O(t+1)$ error. Hence
$$
 \sum_{p\in P_i}\log p\ll (i+1)2^{i/2}+(T_i+1)^2 2^L=o(H_i).         \tag{13}
$$
This is the squared comparison of R10-O and the packing inventory of R11-O with the audit's direct label defect. Outside this support, earlier labels persist into $b_i$ since there is no fee at that prime. They cannot meet $D_i$ or $n_i$ since $r_i$ is a unit. Likewise a simultaneous mark would divide $2a_i n_i-D_i=r_i$. After a label the same argument gives absorption, and the defects forbid every short collision starting with a derivative.

[CONDITIONAL — ES] Retain all powers outside $P_i$ in each slot. Each retained product has log $H_i-o(H_i)$, and its **radical** has log $\gg H_i$. In particular $\omega(\prod_{i<N}n_iD_i)\ge 2N-O(1)$. The extra step is (9) with $A_i(X)=X+r_i,2X+r_i$: the **entire** powers on $P_i$ cost $o(H_i)$ in each slot. A mere small gcd with the inventory would not prove this. If on any subsequence the retained radical had log $o(H_i)$, append its primes to $P_i$ there and reapply (9). This would discard the whole slot, contradicting (2). A subsequence realizing liminf zero is thus impossible, giving the positive proportion. The disjoint new bases give the count.

[PROVED — PAPER] For bounded alphabets the short-collision list in item 2 can be deduplicated over all time as in R11-O (6), taking any growing $L$ with $\sum_{d\le L}P(d+1)2^d=o(2^i)$ for block complexity $P$. The head support then costs a constant. This does not preclude isolated remote reuse.

### D2. What would charge the fee budget?

[PROVED — PAPER] For a prime with denominator order $E$ and label order $f$, unequal orders leave the larger in the reduced difference. A drop to $E'<E$ thus needs $f=E$ and costs $2E-E'\ge2(E-E')$ fee digits. A relative critical hit $v_p(D)>E>0$ at an odd prime leaves order $E$ and costs $E$. In particular, for any finite segment starting at $u$, charge the full depths of distinct primes of $b_u$ whose heads are visited by cut $v$; denote their product with those depths by $J$. If $T_p^*$ sums those nonunit critical input orders on $[u,v)$, then
$$
 J^2\prod_{p\ {\rm odd}}p^{T_p^*}\mid\prod_{u\le t<v}g_t
                 <2^{v-u}a_u/a_v .                           \tag{14}
$$
The visits need not be synchronous. At a unit hit at an odd prime with $p\nmid r_{i+1}$, the identity
$$
 D_i^2+4a_i g_i r_{i+1}-r_i^2=4a_i g_i(b_{i+1}+r_{i+1})
$$
forces a rise from zero to at least $\min(2v_p(D_i),v_p(4a_i g_i r_{i+1}-r_i^2))$ at cut $i+2$. Indeed $a_{i+1}\mid r_i$ is a unit there, as is $g_{i+1}$. One can charge twice these depths upon settlement back to a unit, adding across disjoint rises at each prime, **not** duplicating drops already used for $J$. This is the R10-O cross-prime mechanism.

Thus for a collection of D1 label bases of log weight $W$ at row $i$, meeting all of them in later heads by $v$ requires $(v-i-1)\log2>\log(a_v/a_{i+1})+2W$ when $v>i+1$. For a finite dormant exterior collection of primes $p\ge5$ on a periodic word, with nonzero return differences after entry, R11-O A3 gives a *different* clock: beyond cycle entry the lag returning $e_p+k_p$ digits, $k_p\ge1$, is a multiple of $\operatorname{lcm}_p(\ell_p d_p p^{k_p})$, where $\ell_p$ is phase-residue period, $d_p$ multiplier order, $e_p$ precision at $\ell_p d_p$. Its lower bound $\prod p^{k_p}$ is on time, not a factor of the fee product. Do not invoke this periodic law on an arbitrary unbounded word. The construction below makes a finite-precision version applicable even there.

**A numerator obstruction independent of the derivative tests.** [PROVED — PAPER] Fix $\epsilon\in(0,1)$. There cannot be arbitrarily large heads with
$$
             0<2a_i-g_i a_{i+1}\le a_i^{1-\epsilon}            \tag{15}
$$
and all primes of $a_i g_i a_{i+1}$ in one fixed finite set. This holds even on legal word data. Indeed set $x=2a_i/c$, $y=r_i/c$ with $c=(2a_i,r_i)\le2$. At infinity use $X-Y,Y$; at the finite support including 2 use $X,Y$. The unnormalized product is $(x-y)y/(xy)=(x-y)/x\ll x^{-\epsilon}$. Bilu's theorem gives finitely many lines; coprimality permits one positive primitive vector per line. No height of a last exception is asserted.

[CONDITIONAL — ES] Even with changing support (15) forces $\log\operatorname{rad}(a_i g_i a_{i+1})\gg_\epsilon\log a_i$. Use the same frames in (7) over $\mathbb Q$ with $R=3$, $h_L=0$ and $1/(t+1)<\epsilon$. Finite sup norms are one, and normalization at infinity contributes $x^{-2}$. A vector normal to $(x,y)$ has height $\log x$, so for large $x$ the height test must fail, proving the bound. For instance, if $\liminf a_i/2^i>0$ then (2) gives bounded $G_i$, hence eventually unit fees. Power-close deficits on a positive lower density of rows would then require $\sum_{i\le N}\log\operatorname{rad}(a_i)\gg_\epsilon N^2$ (with the implicit constant also depending on the density), by summing over those rows up to $N-1$. Neither unboundedness nor even $a_{i+1}/a_i\to2$ gives a power-close deficit.

### D3. A family with arbitrarily large heads, not the signed additive climb

[PROVED — PAPER] There are locally legal unit-fee words on the **fixed** support $S_*=\{2,3,11,13,17\}$ with either of the following properties:

* all heads above any prescribed threshold and bounded, with period eight if desired;
* $a_i\to\infty$ and $a_{i+1}/a_i\to2$ from below, so $\log a_i/i\to\log 2$.

They can simultaneously carry the exterior data in D4. In particular this is not the assertion that the negative integer $-1$ realizes the additive climb. All local branches below can be chosen simple at odd primes.

Write $A_i=O_{i\bmod8}$ for the **small** reference head, not the actual head. Fix a positive multiple $T$ of 60; further divisibility will be imposed in D4. At an even phase where $A_i=2^e$, and at an odd phase where $A_i=p$, respectively use
$$
 a_i=2^{e+Tm}3^{Tn},\qquad
 a_i=p^{1+Tm}17^{Tn},\qquad m\ge0,\quad n\ge1.               \tag{16}
$$
Only here $m,n$ are exponent parameters. Adjacent supports are disjoint. Each head agrees with its reference modulo 11 and 13, also modulo 8. All have the desired parity. Require $a_{i+1}<2a_i$; this is the only real restriction still to arrange.

**Local verification with unbounded prime powers.** At 11 and 13 the first three rows of each block have unit divisors and exactly the simple residue choices in §0, since the reductions are unchanged. If the terminal head has order $h$, solve for divisibility of the final input plus its gap by $p^h$. The first three maps on a chosen disk have unit secants, so the root condition lifts to exactly one disk modulo $p^h$ inside it, with the final input a unit. The last numerator secant is a unit too. Thus the whole block loses $h$ digits and maps the disk onto $\mathbb Z_p$ by finite bijection. At 11 the short entrance works the same way.

At 3 and 17 use two-row blocks $(a,B,c)$ ending at the head $B$ divisible by the prime. The first input must satisfy $x(x+B)+ac=0\bmod p^h$, $p^h\parallel B$. Modulo 3 the two adjacent odd heads have product $11\cdot13\equiv-1$; modulo 17 the two even heads are squares (2 is a square, the 3-exponents are even), as is $-1$. Thus there are simple unit choices at both places. The same lifting proof applies. At 3 for the initial phase-zero head choose $b=-r\bmod 3^{v_3(a_0)}$, a simple disk onto the full ring.

At 2 the first row maps the class $b\equiv a_0-r_0\bmod2^{v_2(a_0)+1}$ onto the odds. For an odd-start pair $(a,B,c)$ with $2^h\parallel B$, $h\ge3$, the required congruence is
$$
              x(x+B)\equiv a(B-c)\pmod {2^{h+1}},
 \quad\text{equivalently}\quad x^2\equiv-ac\pmod {2^{h+1}} .
$$
The latter right side is $1\bmod8$. Odd square roots lift to each precision: from modulus $2^j$, $j\ge3$, changing a candidate by $2^{j-1}$ toggles the next square bit. A root class modulo $2^h$ works; within it the two secants lose $h-1$ bits net, mapping onto the odds by counting. This verifies every place at the **actual powers**, not only their residues. Finite block inversions and compactness now give infinite paths, and arbitrarily large ordinary replays of every prefix.

**Real placement.** For multiplicatively independent positive integers $P,Q>1$, the nonnegative combinations of their logs hit every interval of fixed positive length sufficiently far to the right. Indeed use a finite one-sided net of multiples of $\log P$ modulo $\log Q$, then add a nonnegative multiple of $\log Q$. Apply to the two powered bases of each type in (16), including its fixed offset. For bounded words choose one head per type in $[X,3X/2)$ with $X$ sufficiently large and repeat. For the unbounded case use stages $s=1,2,\ldots$ with $0<\delta_s\downarrow0$, $\delta_1<(\log2)/4$. Once the log target is beyond all four net thresholds for width $\delta_s$, choose the next log head in
$$
 [\log a_i+\log2-2\delta_s,\ \log a_i+\log2-\delta_s).
$$
Start sufficiently high; stay at each stage at least one row and until the next threshold can be met. Growth is bounded below by $(\log2)/2$ per step, so no stage lasts forever. This gives the asserted limit. It does not assert convergence of $a_i/2^i$ to a positive constant.

[EXACT COMPUTATION] The verifier also uses concrete finite controls with the congruences needed above (not all the extra pilot congruences below). One periodic choice has eight 1,240-bit heads. A separate 16-head rising prefix has $2^{4883}(3/2)^i\le a_i<(4/3)2^{4883}(3/2)^i$, hence every adjacent ratio lies strictly between $9/8$ and 2. These finite heads are not an extrapolation proof.

### D4. Joint returns and packing on those same high words

[PROVED — PAPER] For either profile in D3 now take
$$
 P_*=\{197,8941,36469\},\qquad T=\operatorname{lcm}(60,\{p^3(p-1):p\in P_*\}).
$$
All row maps are therefore the reference maps modulo each $p^4$ at these exterior primes. Take $V_0$ divisible by $4\cdot3\cdot11\cdot13\cdot17$ with no other prime factors. By CRT take $U_0$ a unit at $S_*$, $U_0>3a_0 V_0$, and $U_0\equiv24292165005 V_0\bmod p^4$ for the three primes. Use the single exterior comparison
$$
 z_i=U_i/V_i,\qquad N_i=U_i+r_i V_i,\qquad
 U_{i+1}=U_iN_i,\qquad V_{i+1}=a_iV_i^2 .                   \tag{17}
$$
This uses no active reselection. The fractions stay reduced, $U_i,N_i$ are units at $S_*$, and outside $S_*$ all row divisors are units. With the D3 active paths the contents are $B_i=U_i$, label content $N_i$, and derivative content $(2U_i+r_iV_i)/2$ on even heads and $2U_i+r_iV_i$ on odd heads. Indeed the exterior numerator has 2-order exactly one and no odd active factor, while the actual active derivative at 2 has order zero or one. The labels are pairwise coprime by (17). The log sizes of all three contents are $\Lambda 2^i+O(i+1)$ with the same positive coefficient: apply (2)'s real argument to $z_i$, the doubling estimate to $\log V_i$, and use $r_i/z_i\to0$.

These paths satisfy the R11 layer spacing on the exponential horizon. At exterior primes the defect identities in D1 hold locally with unit row divisors, so discard layers through the orders in the lcm of that inventory. The discarded log weight is bounded by (13), plus $O(1)$ for active derivative factors. Old labels persist, and a new label ends the marks. On the bounded periodic choice deduplicate for the all-time version. This is a **layer** assertion here: the ES argument for integer inputs $b_i$ is not being applied to the mixed tuple. All settled fee charges vanish since $g_i=1$; there is no compelled transfer from the large exterior prime inventory into the five-prime head set.

[EXACT COMPUTATION] Independent modular replay for (17), ordered by the absolute row index, gives the following phase-residue entrance data. The verifier truncates the return polynomial in the entrance displacement modulo $p^4$ at degree three since the displacement is a multiple of $p$.

|$p$|hits before first repeat|$\mu$|$\ell$|multiplier order $d$|orders at $\ell,\ell d$|
|---:|---:|---:|---:|---:|---:|
|197|7|14|16|28|1, 2|
|8941|0|17|256|8940|1, 2|
|36469|0|257|624|9117|1, 2|

[PROVED — PAPER] All hits are before entrance, with no zero, so all three are dormant. The *reference* period map at order-one return has unit derivative; iterating modulo $p^2$ gives the multiplier geometric sum, so the lag must contain $\ell d$ to return modulo $p^2$. At $\ell d$ the derivative is one modulo $p$ and the displacement has order two, so $k$ repetitions give $k$ times that displacement modulo $p^3$. Secants transport the orders to every subsequent cut on the cycle. Consequently after cut 257 the least common phase-preserving lag for the three cube returns is
$$
             \operatorname{lcm}_{p\in P_*}(\ell_p d_p p)
                 =121968310254178093655040 .
$$
Only residues through cubes are needed for the conclusion, so it transfers to the **nonperiodic growing** profile by (16)–(17). An all-depth periodic lifting law on that profile would not follow.

**[REFUTED]** Within the model of legal profinite paths plus finite contents, correct leading height, layer packing, these simultaneous return costs and the fee budget, even growth rate approaching two does not force (a) premature reuse, (b) an illicitly short common lag, or (c) budget overflow. The periodic version refutes the same inference just from arbitrarily late bounded high heads. **[OPEN]** Neither is an ordinary counterexample: $a_iN_i>B_i+r_i$, and the exterior start is nonintegral. In particular no assertion about the impossibility of forcing returns using *additional ordinary* information follows. The clocks in (14) and the lag formula lack a deadline imposed by the word itself.

## E. Progress ledger and next experiment

|Tier|Question|Result here|
|---|---|---|
|1|Full resolution of Erdős #282 Odd Greedy|[OPEN] No termination proof or infinite ordinary witness.|
|2|Complete logical branch|[OPEN] Neither L4 of $O$ nor HighExclusion closed. The comparison classification is not a decision of UUU.|
|3|Specific families excluded|[PROVED — PAPER] Power-close high growth with fixed prime support, and paths lacking six consecutive quiet windows arbitrarily late at a pair for every trial scale (for matching realization). [CONDITIONAL — ES] Also excluded: concentration of an entire late slot on old bases or subheight supports.|
|4|New necessary conditions|[PROVED — PAPER] Exact carries (5), shifted ledger (6), three-phase eventual correction, defect inventory (13), layer spacing and fee budget (14). [CONDITIONAL — ES] Moving precision (8)–(10), primitive base mass and radical cost in D1–D2.|
|5|Equivalence / reformulation|[PROVED — PAPER] Eventual finite scans at both pairs, or one pair plus the missing-prime unit test for existence. Not counted as tier 2.|
|6|Finite verification / witness only|[EXACT COMPUTATION] Charts, windows, shifts, comparison controls, two high lists and three modular traces. D3's infinite local lift is a paper argument, not an L4 witness.|

**[OPEN] Specific next attack.** Work on just $(2,11)$ at the bands (3). For each quiet block form the *integer* $Z_i$ of (4); the next central lift modulo $M_i^4$ must agree with the quadratic prediction after clearing $8,11,16,13$. At an 11-head do not invert 11 modulo a power of 11: retain the extra input digit or use the cleared relation. A concrete sufficient separation target is that every indefinitely zero-carry chain with the real bounds in (4) eventually has $13\mid Z_i/D_*$; a surviving chain with infinitely many 13-units instead constructs the required orbit. To attack the former, compare the **integer quotient after dividing out the old denominator square** in (6) with the predicted high digits, not just its valuations: for a lap $P_i$, the polynomial $(P_i(X)-X)/X^2$ has constant term $\sum_{t=i}^{i+7}a_t/a_{t+1}\,/a_i$ by expansion in $x=b/a$. At a genuine ordinary input its value is integral by (6) and is constrained by the same active next lift, not a free CRT digit. The test to seek is a nonzero carry for this quotient somewhere on every such unit chain. Its height grows with the old input, so applying (9) as if it were a subheight target at that cut is not justified. No such carry bound is proved. For HighExclusion, D3–D4 rule out deriving a deadline merely from large heads: one needs an ordinary additive-identity argument that forces exterior support into later heads or a compulsory return with an actual upper bound on its lag.

**Scope.** External priority unverified. The references identify inputs, not a novelty search. No Lean formalization of this report, independent kernel replay, or outside referee review is claimed.

### Reproduction

[EXACT COMPUTATION] From the workspace root, assertions enabled:

~~~sh
python3 -B theory-exploration/round12/r12-O/verify_r12_o.py
~~~

Observed exit **0**. Standard library only. Verbatim stdout:

~~~text
simple 11-entrances: [2, 9] -> 6
charts: four odd blocks, singular 10 -> 7, four dyadic pairs
excluded laps: v3(f=2) [7, 8] v271(f=1) exceptions {31: 4}
exterior lap displacement checks: 52128
2D violations at C=14, i=0, n=14: {11: 38, 13: 35}
scanner (C,q,i,n,s,t) checks: 1048344 shift/content ledgers: 42
comparison rows: 672 formal regime products: 125
high loop 8 bit range: 1240 1240
high rise 16 bit range: 4884 4892
Hensel lifts and block bijections: 2, 3, 11, 13, 17
pilot exponent period: 352852197658754020463985449051992752118980
least joint cube lag: 121968310254178093655040
[EXACT COMPUTATION] R12-O PASS (finite checks only)
~~~

The checks are finite; they do not certify ES, asymptotic or almost-sure statements, infinite lifts, or an ordinary infinite orbit.

## Revision history (post-R12-RT-O)

* **[CONDITIONAL — ES]** R12-RT-O passed the internal algebra in B1–B3 and D1–D2 assuming (7). ES remains unverified locally. The inventory, spacing, fee budget, fixed-support Bilu argument and D3–D4 constructions remain unconditional.
* **§0.** Listed and checked both simple 11-entrances.
* **A1.** Replaced the dyadic slice by all $0\le s,t\le10$ throughout (3). At $C=14,i=0,n=14$ there are 38 violations for 11 and 35 for 13. Across $14\le n\le28$ the totals are 95 and 74 respectively. All bands pass for $i=1,\ldots,6$ at $C=14$ and $i=0,\ldots,6$ at $C=20$.
* **Verifier coverage.** Added unit multipliers, cancellation tests at 3 and 271, and finite prime-power lift and bijection checks at all five primes of $S_*$.
