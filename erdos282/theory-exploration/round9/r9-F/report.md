<!--
SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
-->

# Task 051 · R9-F — Cutting a row collision, then using the collision as a new sum problem

## Results and scope

[PROVED — PAPER] **Transfer to A succeeds.** At block base 9 in the full R8-A structural class, including asymmetric systems, the upper endpoint **24 drops to 20**. For the full-output moments and recurrent counts defined in §4,
$$
 H_8(m)\ll 1.823^m,\qquad A_9(m)\ll 1.675^m,\qquad H_{10}(m)\ll 1.550^m,
 \qquad \sup_m H_{20}(m)<\infty .
$$
In fact the exact twentieth shells have exponential tails. The comparison bases in R8-A §5 are respectively 1.931, 1.768, 1.633, and a summability proof at 24. The proof below includes a finite integer certificate, not an extrapolation of counts. The key return from F to A is that **six independent row-ratio tests, after their delays, are another six-output problem in A**, not six one-digit tests. A two-column Fourier calculation with variable stopping depth supplies the requisite low moments. See §§1 and 4, including the failure of the old one-digit substitution at exactly the new rates.

[PROVED — PAPER] **Mixed characteristic.** For the stated T/W alphabet there is power decay even with **no T**. In fact every three-letter block separates in the scalar width-one common-rational-forward class with full digit span, independently of ramification, degrees and the field's torsion size. Two letters suffice over nonprime residue fields. The qualitative mixed-characteristic conclusion was already implicit in R6-F §B, despite the open item in R8-F. The short uniform window is a different assertion.

[PROVED — PAPER] **Other answers.** §1 gives one cut criterion for analytic and affine systems and a coupled extension with singular graph digits satisfying neither old certificate. §2 gives the mixed-characteristic proof. §3 gives a fixed-scale pair criterion and exact structural tests in two classes: analytic images of sufficiently cancelling laws, and finite rational rotations with Markov digits, including factors. §5 treats nonlinear ranks, gives the same two complete schedule languages on one nonlinear polynomial branch list and makes **every** schedule power-decaying by changing only the entry.

[OPEN] No bounded $H_8,H_{10}$, zero pressure for $A_9$, equality for every target at nine, general several-variable necessity of dispersion, or scalar single-forward finite-law completeness is asserted. Comparisons are with the supplied project, not with unseen concurrent work or a literature search.

[PROVED — PAPER] **Reading key.** Labels apply until changed. Allowed tiers: [LEAN VERIFIED], [PROVED — PAPER], [PROOF CANDIDATE], [EXACT COMPUTATION], [CONDITIONAL], [CONJECTURE], [OPEN]. None of the proofs is a machine proof. Internal references are relative to theory-exploration: round8/r8-F/report.md (F8), round8/r8-redteam/report_F.md (audit, including M1–M3), round8/r8-A/report.md (A8); identification of the earlier mixed-characteristic implication uses round6/r6-F/report.md §B; the T/W quantifiers and slope comparisons are in round7/r7-F/report.md §C1 and round7/r7-A/report.md §5 (A7). Each named result, including its consequences, has a seven-part assessment in §6.

## 1. One dispersion test, two uses of the resulting energy

[PROVED — PAPER] Write $\mathcal O,\pi,k=\mathbb F_q,p,v$ as in F8, $v(\pi)=1$. Take minimum valuation on vectors and on series coefficients. Full span for a tree means that at every occupied ball some next residues with conditional masses bounded below by a common positive constant affinely span the residue space over the prime field. Work first with F8 §B2: finite scheduled width-one branch lists $w=b+\pi U$ on $\mathcal O^d$, integral restricted $U$ with **formal** invertible affine reduction, distinct digit residues spanning affinely over $\mathbb F_p$, Markov initial and transition probabilities $\ge\beta>0$. Include an arbitrary such $U$ as output, of length zero. Letters act outermost first. Write $J_P=\pi^{-|P|}DP$. It is invertible everywhere. $B_n$ is the maximum modulus at exact conductor $n$; the tests are primitive rows against any fixed primitive scalar character. Power means $B_n\ll e^{-cn}$.

### U. A weighted cut criterion

[PROVED — PAPER] Take $a+2w\le n$, $w\ge1$. Partially reveal the source through $a$ letters, fixing its last state, and redraw the hidden choices twice independently conditional on this reveal. Use a common ordinary future $Y$. Reveals may depend on the tested row $h$ but not on future randomness. Allow also randomized realizations of the Markov transitions. The following is a sufficient **prefix data** test; it requires no evaluations on the infinite coded set.

* Apart from exceptional pairs of mass $\epsilon$, assign each pair a cut just after some letter $i\le a$ (here $i$ counts letters), with identical letters from there to $a$. The two prefixes there are $P_i,P_i'$. One may use multiple cut labels at a position.
* For label $i$ retain a past event $E_i$ implied by the assignment; **do not condition on the assignment**. The event $E_i$ and its conditioning $\sigma$-algebra may include a prescribed buffer at position $i+1$, provided $\Delta_i$ remains measurable and later seeds remain unconditioned. Given the paired past data defining $E_i$ and the prefixes, after dropping the assignment the first continuation point $Y_i$ is dominated by $L_i$ times a full-span tree law as in F8 (B1), with a common mass floor. $Y_i$ includes the first path up to $a$ and the shared future. In particular a prescribed buffer can cost $\beta^{-1}$. Domination is only needed on $E_i$.
* Form the row of series $\Delta_i=h(J_{P_i}-J_{P_i'})$. One may replace it by any past-measurable congruent row modulo $\pi^w$. Score a component of content order $b<w$ by the degree $D$ of its nonzero reduction after division by $\pi^b$. Give it cost zero for $D=0$, and $C_D e^{-c_D(w-b)}$ for $D>0$, capped at one. Use the minimum cost $s_i$ over components, with default one if none qualifies. The constants are the full-span escape constants at **content zero**; a bounded menu of degrees suffices in the applications.

Then for every integer $r\ge1$ and a uniform $\theta<1$,
$$
 |Z_h|^{2r}\ \le\
 (1+(q^d-1)\theta^{2r})^w
 \left[\epsilon+\sum_i\mathbb E\,{\bf1}_{E_i} L_i s_i\right].                 \tag{1}
$$
Here $Z_h$ is the original coefficient. In particular if the bracket is $\ll e^{-\eta w}$ uniformly one gets $\ll e^{-c w}$ for the coefficient by fixing $r$ large. There need be neither a uniform order bound on nonzero differences nor separation for all incoming rows at one common slot. The score trades probability, order, degree and remaining precision; a constant reduction can use the **last** available digit.

**Proof.** The identity used twice in this report is that the squared counting norm of the distribution of a transported point is its twin collision probability. More generally let $R$ be a random permutation of a finite set and $\Gamma$ an upper bound on $\Pr(Rx=R'x)$ for each $x$, twins independent with the conditioning fixed. Then
$$
 \|\mathbb E_R R_*f\|_2^2\le\Gamma\|f\|_1^2.                                \tag{2}
$$
Expand in point masses and use the triangle inequality. The adjoint point test is $|\mathbb E_R f(Rx)|^{2r}\le\Gamma\sum|f|^{2r}$ by Jensen and Cauchy–Schwarz; here only the indicated point needs a bound. Average the right sides over frozen data by Jensen when appropriate. In a scalar unit orbit one can use the collision of the units times the maximum stabilizer size, by Cauchy–Schwarz on each coset.

For (1), freeze also the next $n-a-w$ letters $V$. Taylor at $V(0)$ has error order at least $a+2(n-a-w)\ge n$. The transported point is $hJ_{P_a}(V(0))J_V(0)$ modulo $\pi^w$; the last matrix cancels in collisions, and $V(0)$ can be replaced by $Y$. The function tested is the Fourier transform of the fresh point under the centered, derivative-normalized $V$. Constant phases are discarded before the point test. Its $2r$ moment sum is at most the first factor in (1): condition on all individual lower digits in a match of two sums of $r$ copies. The carry is fixed; each nontrivial digit character has modulus at most $\theta$ by full span and the variance identity. Inversion and iteration give F8 (B5). The common conditional law is justified by the fixed Markov endpoint.

On an assigned pair cancel the **whole common suffix derivative** on the right. A collision implies $\Delta_i(Y_i)=0\bmod\pi^w$. Only **now** enlarge to $E_i$ and test this last condition on the first continuation. For a selected component divide by $\pi^b$ and apply F8 (B1) at depth $w-b$; a constant unit reduction never vanishes. This gives (1). Neither independence after a last disagreement nor the original distribution of the future conditioned on the last disagreement was used.

**U, packet form (for use when one collision has several independent inputs).** Instead of scoring a single component by escape, one can pay for an entire comparison as follows. This part does not require full-span digits. Work with nested finite additive quotients with $Q$ possible digits per level; addition of known lower residues fixes the carry. Suppose after cancellation and conditioning on the compared words, a necessary condition for a collision modulo depth $w$ is an additive match of $b$ independent outputs with delays $0\le r_i\le w$: lane $i$ starts contributing at digit $r_i$, up to fixed translates. The inputs are independent **after** fixing these data. Suppose for $0<\alpha,\sigma<1$:

1. The probability of any specified delay vector is at most $C\alpha^{\sum r_i}$.
2. Until all $b$ lanes are active, conditional on the individual input prefixes already exposed, a prescribed sum digit with $v$ active lanes has probability at most $\sigma\alpha^{-(b-v)}$. Expose only the input prefixes needed for each such digit, coordinatewise, so the unexposed tails remain conditionally independent given the individual prefixes at $R=\max r_i$.
3. After all lanes start, the remaining independent laws, centered and rescaled given those prefixes, each have full $b$-th absolute Fourier sum at remaining depth $j$ at most $C(Q\sigma)^j$. It suffices that their geometric mean has this bound.

Then the averaged collision contribution is $\ll(w+1)^b\sigma^w$. Indeed put $R=\max r_i$. Before $R$ the missing lane-digits total $\sum r_i$. Thus the early test costs at most $\sigma^R\alpha^{-\sum r_i}$. At $R$ condition on the individual exposed prefixes, not just the match; the remaining target is fixed. Inversion and Hölder give at most $C\sigma^{w-R}$ for this target, also when $R=w$ after increasing $C$. The delay cost cancels, and there are at most $(w+1)^b$ vectors. This bound can replace the enlarged-event probability in (1) or be fed directly into (2). In particular the full moment of the outputs can control the dispersion of the derivatives **of the same system**, provided that the comparison laws return to the output class. The next example uses the single-component form; §4 verifies this return for a six-lane packet.

**Both recoveries.** For F8 (B3), use the audited reset construction: disjoint prescribed guards, a witnessing pair and one common reset letter. Reserve tagged constant transitions of mass $\beta/2$ per letter, completing the remaining marginals by independent rows. Reveal all seeds except the fair alternative at a successful slot. Guards longer than the finite-cover order bound transfer the witness to both actual histories by F8 (B2); absorb the history matrices into the two primitive rows. Compactness gives bounded $b,D$ on disagreement. Assign the last differing successful block, cutting **before** its buffer. On retaining only disagreement there, subsequent first seeds have their ordinary marginals; pay $L_i\le\beta^{-1}$. Set $a=\lfloor n/4\rfloor$. For $m$ good starts in the first $\lfloor n/4\rfloor$ letters trim the right edge for buffers and the left for guards, pack $\gg m-O(1)$ slots and take $w=m$. The diagonal costs $e^{-\Omega(m)}$ up to a constant, the remaining sum $\ll m e^{-cm}$. Small counts use the trivial bound. In particular the two jets of the coupled cubic in F8 §C1 give $b\le1,D\le1$: constant match identifies $\lambda_i u_{a_i}=\mu_i u_{b_i}$, and the linear comparison has exactly one vanishing $v$ in each coordinate. The same row cannot survive both.

For affine systems pin a prefix of length $w$ to freeze the outside derivative, then take $l$ letters, revealing their endpoint; $l+3w\le n$. Cut at the end. The comparison modulo $\pi^w$ is the constant $h_0(A_U-A_{U'})$ for a common primitive row. Here $E_a$ is the whole space and $L_a=1$, since the conditional continuation from the fixed endpoint is ordinary. The only cost is the mass of equal projected products modulo $\pi^w$, **including exact relations**. Under F8 (C1) use $w=w_l$: the adjugate makes this mass at most $\beta^{-1}(1-\beta)^l$. Choose $l$ proportional to $n$ using $w_l=O(l+1)$. Even if $w_l$ is small, the bracket is exponentially small in $l$, and the moment cost is absorbed by a fixed sufficiently large $r$. This recovers the quaternion result without requiring a content bound independent of $l$.

### U+ · A genuinely mixed verification

[PROVED — PAPER] Over $\mathbb Z_{17}$ take one scalar $x$ and a column $y$ of length two. With $r=0,1,2,3$ let
$$
 w_r(x,y)=
 \left(r+17(x+L_r y+17r x^2),\
 (r^2,r^3)^t+17 A_r y\right),\qquad L_r=(r,r^2).
                                                                            \tag{3}
$$
Use the integral Hamilton generators of F8 §C2 in order $\mathbf i,\mathbf j,\mathbf k,\mathbf i$, meaning $1+2\mathbf i$, etc. This works for arbitrary integral $L_r$ as well. The four graph digits have Vandermonde determinant 12; neither projection leaves any choice of letter. Every positive Markov law with the stated floor has power decay in **all directions**, even after admissible output.

Pin $w=4(l+1)$ letters, then use $l$ more with a linear number of disjoint two-letter reset slots, hiding a choice of 0 or 1 followed by a common buffer. Use $l$ proportional to $n$ with $3w+l\le n$. Freeze the output derivative at the pinned center modulo $\pi^w$ ($\pi=17$). Let $(a,b)$ be the resulting test row **before** the pinned branch matrices. Make the cut after the last differing hidden letter, with the same enlargement as above.

If $v(a)<w/2$, use the first component. All scaled derivatives are upper block triangular. Its comparison is $a$ times the difference of two products of scalar derivatives. Right before the differing letter the earlier products have constant unit reduction, so on substitution of that letter their nonconstant coefficients vanish modulo $\pi^2$. The new factor is $1+2\pi r x$. If the constants match modulo $\pi$, the coefficients of $x$ divided by $\pi$ differ modulo $\pi$; higher coefficients vanish modulo $\pi^2$. Thus $b_{\rm content}\le v(a)+1$, $D\le1$. If $v(a)\ge w/2$, work modulo $\pi^{w/2}$ instead: only the bottom products remain, with a common primitive incoming bottom row after the pin. The two strings of generators up to the cut differ at their last position even though the alphabet has a repetition. For length $j\le l$ their difference has determinant a positive integer $\le4\cdot5^j<17^{j+1}$: modulo 5 the three generators have disjoint image and kernel lists, so the first letter of a product is determined by its image, and rational quaternion cancellation gives freeness (F8 §C2). The norm bound is the Euclidean triangle inequality. Hence some bottom component has constant nonzero leading reduction at order $<w/2$. This argument applies also to the enlarged cut events. Formula (1) proves the claim.

For the identity normalized history every pair of words admits matching primitive rows supported on the bottom block, so **no** block satisfies (B3). Even a determinant test on the variable Jacobians fails: replace 0 by 3 with the same other letters, and the bottom difference is identically zero. This is not a product of independent laws or a time split into good cubic and good affine intervals. The same hidden bits serve both tests, including directions with growing scalar valuation.

## 2. M · Short torsion windows settle the mixed-characteristic question

[PROVED — PAPER] Let $K/\mathbb Q_p$ be finite, $v(p)=e$, residue degree $f$. At each scalar type let the branches invert one nonconstant rational function regular on the selected balls. Keep the F8 hypotheses of §1. **Every block of length three satisfies (B3); if $f>1$, every block of length two does.** In particular for any deterministic schedule from a fixed finite alphabet,
$$
 B_n\le C e^{-cn}\le C e^{-c(n-i-1)_+}\quad\text{at any designated T position }i .
                                                                            \tag{4}
$$
The constants can depend on the field, alphabet and probability floor; the window bound does not. This includes T with simple selected roots, full reduction degree prime to $p$, and W $=(x^q-x)/\pi$ with **any** spanning selection, including $q=2$. It also allows unrelated wild rational types having the same width, branch and span properties. The simple-root polynomial examples have branches $\phi_b(\pi x)$ with unit linear coefficient in the inverse germ by recursive lifting. R6-F §B already yields the qualitative power assertion: its additive lattice condition follows by spanning successive layers through $p\mathcal O$. Its torsion count uses a field-dependent length. We give the short proof here to avoid mistaking a missing citation in F8 for a new qualitative theorem.

**From a failed row test to distances.** Fix any normalized admissible $H$, including a limit history. If (B3) fails, every $H\circ W$ in the block is an affine unit multiple plus a constant of a fixed $H\circ W_0$; this follows by integrating proportional derivatives in characteristic zero, with unit slope by the common width. The affine isometries so obtained preserve the composite rational forward composed with $H^{-1}$, first on one ball, hence on the disk as a quotient identity. Indeed clear denominators; a nonzero restricted series cannot have accumulating zeros, by expanding at a limit point and using the first nonzero coefficient. The inverse of $H$ is restricted by contraction after removing the affine part. The affine symmetry group is finite: images of two distinct regular points lie in two finite fibers (cancel rational common factors first). It fixes a common center $c\in K$ by averaging the orbit of a point. Thus its elements are $x\mapsto c+\zeta(x-c)$ for roots of unity $\zeta\in K$.

All centers $H(W(0))$ belong to a single orbit, each different. Fix one, $x_0\ne c$, and let $s=v(x_0-c)$, possibly negative. For a length $L$ block we can change just the first differing letter at each depth, so
$$
 \{0,1,\ldots,L-1\}\ \subseteq\
 s+\left(\{0\}\cup\{e/(p^{a-1}(p-1)):a\ge1\}\right).                    \tag{5}
$$
In fact the differences from $x_0$ have orders $s+v(1-\zeta)$ by the orbit description, and the original tree distances are exact. If $\zeta\ne1$ reduces to 1 its order is a power $p^a$ (prime-to-$p$ torsion near 1 is excluded by the unit geometric sum). Its primitive powers have the same difference valuation, and the product of $1-\zeta^j$ over the primitive powers is $p$ by the geometric quotient polynomial at 1. This proves (5).

Three consecutive integers cannot lie in the positive part translated by $s$: successive distinct positive integral orders differ by a ratio at least $p$, so the upper two of three consecutive positive integers are impossible. To include zero before translation would require $0,1,2$ and $p=2$. For $f=1,p=2$ there is **no** valuation-zero torsion difference, since $k^\times$ is trivial. For $f>1$ there is a stronger obstruction already at two letters. Fix all but the last letter. Relative to one orbit point, the other points in this sibling set have distance order $L-1$; hence their torsion differences have the same **positive** order $L-1-s$, since there is also a displacement at level zero. All are powers of one primitive $p^a$-th root, by (5) and the degree of $X^{p^a}-1$. Their first differences after division by the common scale lie in one $\mathbb F_p$-line, by the geometric sum modulo $\pi$. But after the earlier branches and $H$ the last residues still span dimension $f$ additively. This contradiction proves both window bounds. Apply U with a linear number of good starts. This is a distance obstruction, not a comparison of word count with $|\mu(K)|$.

**Boundary.** Over a proper unramified extension of $\mathbb Q_p$, $p$ odd, the two roots 0 and 1 for $(x^2-x)/p$ give codes in $\mathbb Z_p$ when iterated from zero. A primitive additive functional annihilating the base lattice has modulus one at every depth. More generally R6-F §B gives the exact additive-span replacement for uniformity over outputs in its rational setting. In equal characteristic the integration and finite-center arguments above fail; F8 §B4 gives the full-span biased all-W counterexample. For $q=2$ in mixed characteristic reflection really kills the identity-history **one**-letter test, not the decay result.

## 3. Obstructions: what is actually detected?

### D. An exact arithmetic obstruction on every shell

[PROVED — PAPER] There is a useful common test even outside the two structural classes below. It is quantitative but not necessarily economical: rows may change with depth. In arbitrary characteristic let $X,X'$ be independent with the given law. At precision $n$ choose a scalar primitive additive map $\ell_n:\mathcal O/\pi^n\to\mathbb R/\mathbb Z$ (write the character additively; use the real $\pi$ in trigonometric expressions). For a primitive row $h$ consider $Z_h=\ell_n(hX)$, with $Z'_h$ its independent copy. Write $\|z\|$ for circular distance to zero. Define **excess close-pair mass** with a triangular weight at one fixed scale:
$$
 {\cal D}_n=\max_h\left[
  \mathbb E(1/p-\|Z_h-Z'_h\|)_+-1/p^2\right].
$$
This uses modular projections, distances and positive pair counts with a fixed subtraction. Then
$$
 2\left(\frac{\sin(\pi/p)}{\pi}\right)^2 B_n^2
 \ \le\ {\cal D}_n\ \le\ (1/p-1/p^2)B_n^2 .
$$
Indeed the triangle is the circular autocorrelation of an interval of length $1/p\le1/2$. Its constant coefficient is $1/p^2$, and its other coefficients are $(\sin(\pi j/p)/(\pi j))^2$, by integration. These are summable and recover the continuous triangle (e.g. by the approximate identities in R below). Multiples of $p$ disappear **exactly**, and every other integer multiplier of a primitive character stays on the same shell. Taking the two first harmonics of a maximizing row gives the lower bound; summing all nonconstant weights gives the upper bound by evaluation at zero. Equivalently the expression for one row is the mean square over translations of the excess mass of a length-$1/p$ interval. The chosen length avoids contamination by characters of lower conductor.

Thus general failure of Rajchman is **equivalent** to a fixed positive excess along some unbounded sequence of depths, and power is equivalent to exponential decay of this excess uniformly in rows. There is no assumption of a fixed limiting direction. Exact modulus one on a shell means precisely that some primitive additive projection is constant almost surely (equality in the unit-circle triangle inequality). This is containment in a coset of an additive kernel, not necessarily a $K$-linear variety. The distance test is not an algebraic classification from the matrices alone; G and R eliminate the depthwise search under different hypotheses.

### G. Analytic images, including invariant varieties

[PROVED — PAPER] Let $X$ on $\mathcal O^s$ have the F8 full-span property. Suppose in every occupied ball of depth $a$ its conditional rescaling to the unit disk has Fourier bound $C e^{-cn}$ at every primitive row and depth $n$, uniformly in the ball. Haar works. So do the M codes: a prefix is identified by its ball and, after scaling, acts as an admissible output on an ordinary conditional suffix. In **mixed characteristic**, for every fixed integral restricted map $F:\mathcal O^s\to\mathcal O^d$ the following are equivalent:

1. $F_*X$ has power decay.
2. $F_*X$ is Rajchman.
3. No nonzero $K$-row makes $hF$ constant on the support.

This describes the whole obstruction in this class, not just the case of nonsingular square Jacobians. A constant row scales to a primitive row giving modulus one on every shell. Otherwise $hDF$ is never the zero series for primitive $h$ by characteristic zero. Compactness in $h$ supplies uniform bounds on the order and reduced degree of a witnessing component (finite cover, as in F8). Hence $\Pr(v(hDF(X))\ge w)\ll e^{-c'w}$ by F8 (B1). Take $a=\lceil n/2\rceil$, $w=\lfloor n/4\rfloor$. This bad event is constant on depth-$a$ balls. On every other ball Taylor modulo $\pi^n$ is linear, with remaining conductor at least $n-a-w$ after factoring out the row content. Apply the conditional estimate there and average. Small $n$ cost a constant.

In particular Haar on the parameter of $(x,x^2)$ gives joint power despite exact polynomial support; one can make this support invariant by applying $x\mapsto b+\pi x$ and replacing the second coordinate by $b^2+2b\pi x+\pi^2 y$. This triangular lift is not claimed to be a width-one similarity in the ambient space. In contrast a proper affine subspace carrying the law always prevents decay. An invariant subspace of the **linear parts only** does not: for example full uniform digits for $x\mapsto b+\pi x$ give Haar. In the full-span ambient class F8 (B1) already precludes any proper polynomial support. In equal characteristic $(x,x^p)$ warns against replacing the derivative hypothesis by nonconstancy: the second coordinate misses entire last layers. The proof still applies if no primitive row annihilates $DF$ identically.

### R. Finite rational rotations: an arithmetic, not a cone, criterion

[PROVED — PAPER] Fix $p$ and dimension $d$. Take
$$
 X=b_{J_0}+p A_{J_0} b_{J_1}+p^2 A_{J_0} A_{J_1} b_{J_2}+\cdots
$$
with distinct residues of $b_j\in\mathbb Q^d\cap\mathbb Z_p^d$, $A_j$ in a **finite** subgroup of $\mathrm{GL}_d(\mathbb Z_p)$ with rational entries. Use a homogeneous transition matrix with all entries positive, and positive initial law. For identity output, Rajchman is equivalent to power and to **all $p^d$ digits present and every transition row uniform**. Otherwise there are $c>0,J<\infty$ with
$$
                    \max_{0\le j\le J} B_{n-j}\ge c
                    \quad(n\text{ sufficiently large}).                    \tag{6}
$$
No small Archimedean representatives, commutativity, irreducibility or lack of carries is required. Full uniform transitions give uniform subdivision after the first digit, hence $B_n=0$ for $n>1$.

**Proof of the converse.** Choose a common positive integer $D$ prime to $p$ making all $D A b_j$ integral for **all** group elements $A$. Let $z_n$ be the sum of the first $n$ terms multiplied by $D/p^n$, reduced on the real torus $\mathbb T^d$. The real summands before weighting are integral vectors of sup norm at most $M$. Every integer frequency of $z_n$ therefore gives the actual $p$-adic character of numerator $D h$ modulo $p^n$.

The law of a length-$m$ word has Shannon entropy at most $m(d\log p-\epsilon)+C_0$ for some $\epsilon>0$, uniformly in its start time: a smaller alphabet suffices, or a strictly deficient row is visited in expectation with probability bounded below at every step after one by positivity. This uses only the chain rule and strict maximality of uniform entropy. Knowing the orientation at the beginning of the last $m$ digits costs at most $\log |G|$, $G$ the group. Their contribution locates $z_n$ to within $M p^{-m}/(p-1)$ in each circular coordinate. Thus its depth-$m$ base-$p$ grid cell has entropy at most
$$
                m(d\log p-\epsilon)+C_0+\log |G|+O_{M,d,p}(1)
$$
for **all** $n\ge m$: the unresolved tail meets boundedly many cells. Fix $m$ large enough that this is strictly below uniform cell entropy. If there were no finite menu of nonzero frequencies with maximum modulus bounded below for all sufficiently large $n$, a diagonal subsequence would converge on every frequency to Haar. For clarity this implies convergence of grid probabilities: convolution of continuous functions with products of $L^{-1}|\sum_{j=0}^{L-1}e^{2\pi i j x}|^2$ approximates them uniformly (integral one, mass away from zero tending to zero), then sandwich grid indicators by continuous functions since Haar gives boundaries zero mass. Entropy continuity on this fixed grid is a contradiction. Taking $J$ the largest content order of a row in the finite menu proves (6).

**Factors and the limits of the test.** If an integral linear projection onto a free quotient, surjective modulo $p$, carries a law to a failing R system, pull back its characters: primitivity is preserved. More generally a fixed full-row-rank rational $p$-adic matrix after clearing denominators costs at most a bounded conductor shift by an invertible minor. Thus a full-span law can fail without variety support even if no *scalar* invariant coordinate exists: the irreducible order-four example of F8 §C3 still fails with digits $(0,0),(1,400),(249,3)$ at 19, whose reductions have affine determinant 1 but which violate the displayed small-digit bound there. Conversely full uniform transitions work with the very same finite rotations when all digits are supplied. A proper factor can also be hidden by the shear $(X,Y)\mapsto(X,X+Y)$ with $X$ a power law and $Y$ a deficient R system, independently: both marginals have power and the difference fails. For an independent product, decay (respectively power) is equivalent to that property for each factor, by factorization and restriction. Mere existence of a rotation group, or a deficient linear action on one step, is not an obstruction without a surviving test.

[OPEN] R is not a criterion for arbitrary infinite groups, irrational translations, arbitrary nonstationary laws, or nonlinear changes of output. G needs conditional cancellation, not just full span. Outside these classes neither a list of algebraic subvarieties nor the two sufficient row certificates classify all measures.

## 4. Direct transfer to A: a collision is itself a low-order moment problem

### A1. Preserve two constraints at a time

[PROVED — PAPER] In this section only, $q=9$ is **a block size on $\mathbb Z_3$**, not the residue cardinality of §1. For this section, $\pi$ in trigonometric functions denotes the real circle constant. Put $u=9d$ with $d$ a unit (now scalar), $g=d^{-1}\bmod9$ represented in $\{1,2,4,5,7,8\}$. Let $\nu$ be the fair law coded by
$$
 b_s(x)=s+ux+\tfrac{s}{2}u^2x^2+\sum_{j\ge3} c_{s,j}u^j x^j,\qquad
 c_{s,j}\in\mathbb Z_3,\quad s=\pm1 .
$$
Let $\mathcal U$ consist of integral restricted outputs reducing formally to affine of unit slope modulo 9. For even $k$ use the full moment
$$
 H_k(m)=\sup_{U\in\mathcal U}\sum_{h\bmod9^m}|\widehat{U_*\nu}_m(h)|^k ,
 \qquad e_M(x)=\exp(2\pi i x/M)
$$
with positive sign, no normalization in the sum. Thus the bounds also apply to fixed-history or exact-shell versions of the low-order moments. To make the $E_8,E_{10}$ normalization explicit: if $E_k$ denotes the unnormalized number of ordered signed $k$-word matches at precision $m$ (half on each side, one fixed output), then $E_k(m)\le 2^{km}9^{-m}H_k(m)$, with equality after the same supremum. If it denotes the corresponding match probability, omit $2^{km}$. For counts use $\beta_k=2^k/9$, the word count $N_m(\mathbf U,t)$ modulo $9^m$ for a sum of independent outputs, and $A_k(m)$ the supremum of $N_m/\beta_k^m$ over the recurrent histories and targets of A8 §6. We prove the following **uniform rates**, with constants independent of depth:
$$
 \begin{array}{c|rrrrr}
 k&6&8&9&10&18\\ \hline
 \lambda_k&2.240&1.823&1.675&1.550&1.027
 \end{array}
 \qquad H_k(m)\ll\lambda_k^m\ (k\ {\rm even}),\quad
 N_m/\beta_k^m\ll\lambda_k^m .                                             \tag{7}
$$
For counts the starting maps have a common unit slope modulo 9, including all actual and recurrent histories. Higher coefficients may differ. For moments, orthogonality gives $9^m$ times a signed match probability. Remove the common output slope and constants, and reflect negative copies using $-U(-x)$ and $-b_{-s}(-x)$, which preserve the structural class. This is not a symmetry assumption on $\nu$.

After centering the outputs and dividing out the common unit, one column puts them in the form
$$
 U_i(x)\equiv(1+u h_i)x+\tfrac u2\sigma_i x^2\pmod {81},\qquad
 h_i\in\mathbb Z/9,\quad \sigma_i\in\{\pm1\}.
$$
Indeed in $[U_i\circ b_s]/u$ the old nonlinear correction contributes only to the linear coefficient at this precision. Thereafter $h_i'=h_i+\sigma_i s_i,\ \sigma_i'=s_i$. Here $[F]=F-F(0)$. The first column has bounded cost. Use $T$ for the positive operator summing compatible columns with factor $9/2^k$, updating the **actual** residual and maps. Then $T^m1$ is the normalized count. Write $j=(k+t)/2\bmod9$ represented in $[0,8]$, $b(s)=(1+s)/2$, $r=\sum b(s_i)$. Compatibility is $r\equiv j$. Substitution in the updated residual $(t-\sum U_i(s_i))/u$ gives
$$
 j'=B-\sum h_i b(s_i)-g(r-j)/9\bmod9,                                     \tag{8}
$$
with $B$ independent of the signs. The division is **integer wrap**, not modular division. Nothing about the higher target is chosen separately for different columns in proving these formulas.

Here is the general tensor rule used for this finite row process. A block with $a$ congruence tests, each having a common offset and a sum of single-lane phases modulo a common period, contributes its product of normalizing factors times the expectation of their indicators. If the normalizations cancel the Fourier denominators and the updated lane states are coordinatewise, the action on $\prod_i f(x_i)$ is bounded by
$$
             \sum_\tau\prod_i
             \left|\mathbb E_{\rm lane}
                e(\phi_\tau(x_i,\text{letters}))\, f(x_i')\right| .       \tag{9}
$$
Here $\tau$ ranges over the dual constraint labels and $e(x)=e^{2\pi i x}$. Indeed expand all indicators **before** taking the modulus, factor the free product expectations and discard the common phases. An extension of the phases away from earlier compatible columns suffices if the earlier indicator is still imposed exactly. This gives (9) also for (8). Positive majorants from different terms may be propagated for different lengths. At any one stopping depth,
$\sum_\tau w_\tau\prod_i f_\tau(x_i)\le\max_x\sum_\tau w_\tau f_\tau(x)^k$
for $w_\tau,f_\tau\ge0$ by Hölder. Thus the computation is on single rows, not configurations of $k$ histories. This is used both on ordinary outputs and, via A2 below, on **logarithms of transported row ratios**.

Let $D(j)=T1=9\,2^{-k}\sum_{r\equiv j}\binom kr$; its normalized Fourier coefficients have moduli $|\cos(\pi l/9)|^k$. Expand $D(j')$ with negative synthesis frequencies $l\in[-4,4]$. The zero term gives $D(j)$ exactly. For the others insert $9{\bf1}_{r\equiv j}=\sum_v e_9(v(r-j))$. From (8),
$$
 TD\le D+\sum_{l\ne0,v}\prod_i f_{l,v}(h_i,\sigma_i),\qquad
 f_{l,v}(h,\sigma)=
 \left|\cos(\pi l/9)\cos\left(\pi(9v+9lh+lg)/81\right)\right| .            \tag{10}
$$
The term $lg$ in the numerator persists even at $k=9$.

Unlike the one-column absolute-value iteration in A8 (12), apply (9) to **two whole columns** $s,z$. Insert phases $e_9(v(r-j)+t(r_z-j'))$, writing $t$ here for a signed Fourier index. The update is $(h+\sigma s+sz,z)$. For every nonnegative $f$ we obtain
$$
 T^2\prod_i f(h_i,\sigma_i)\le\sum_{t,v}\prod_i (W_{t,v} f)(h_i,\sigma_i),
$$
$$
 (W_{t,v} f)(h,\sigma)=
 \frac14\left|\sum_{s,z=\pm1}
 e_{81}\big((9v+9th+tg)b(s)+9t b(z)\big)\,
 f(h+\sigma s+sz,z)\right|.                                               \tag{11}
$$
The common phase has numerator $-9vj-9tB-tgj$; the formula off $r\equiv j$ is legitimate because summing over $v$ still gives zero there. In particular the four amplitudes can interfere; replacing them by two absolute values first loses information. Only $h,\sigma$ are stored, not jets at greater precision.

**Variable stopping.** In the error forest of (10) either stop a product or replace its $T^2$ image by (11), to a fixed maximum depth $D_*$ in pairs. Let $B_j$ majorize the sum of products of terminal functions at depth $j$ uniformly over states, including multiplicities. For $n\ge2+2D_*$,
$$
 T^n1\le T^{n-1}1+\sum_{j=0}^{D_*} B_j\, T^{n-2-2j}1,\qquad
 \sum_j B_j\lambda^{-(2j+1)}\le\lambda-1
 \ \Longrightarrow\ T^n1\ll\lambda^n .                                    \tag{12}
$$
Indeed start with $T^{n-2}(TD)$, propagate each branch of the positive error separately, then use induction on $n$. Thus stopping is not an optimization over possible actual carries. No uniform contraction of each individual twist is needed.

**Symmetry and rounding details for reproducibility.** Use $l,t$ signed, $v$ modulo 9. Complex conjugation pairs $(t,v)$ with $(-t,-v)$ and similarly for $l$. Translation $h\mapsto h+a$ shifts the initial $v$ by $la$ and the later $v$'s by $ta$ (equivalently relabel the later twists in the opposite direction). Thus every translated tree is a legal tree. For $l=1,2,4$ take initial $v=0$ and sum its nine translates. For $l=3$ take $v=0,1,2$ and sum nine translates of each with weight $1/3$: the initial products are repeated three times, so averaging is legal even if the chosen stopping trees differ on these repetitions. At each depth use (9)'s Hölder bound **after** combining the translated terms. It costs the larger of two totals, one per $\sigma$, summing single-lane $k$-th powers over all $h$ for each representative, with the weights just described.

[EXACT COMPUTATION] In verify_r9_f.py, function certificate, the largest over the six $g$ of the ceiling of $10^6$ times the left test in (12), and the exact allowance, are:

| $k$ | $D_*$ | upper | $10^6(\lambda_k-1)$ |
|---:|---:|---:|---:|
|6|2|1,235,895|1,240,000|
|8|2|819,605|823,000|
|9|2|665,682|675,000|
|10|2|544,148|550,000|
|18|4|25,929|27,000|

[PROVED — PAPER] The integer scale for amplitudes is $S=10^9$, for cosines $C=S^2$. The verifier encloses $\pi$ by the alternating series for $16\arctan(1/5)-4\arctan(1/239)$ (tangent addition gives $\pi$ with the indicated quadrant). Alternating cosine truncations through 16 and 17 terms on $[0,40\pi/81]$ have opposite remainder signs; the tail terms decrease. Reflection supplies both cosine tables within one unit at scale $C$. The initial scaled product is floored with error $<2$. In (11) for integer amplitudes $a,b,c,d$ in order $--,-+,+-,++$, let $U=9v+9th+tg$, $V=9t$. The square before division by 16 has diagonal sum of squares and twice the four cross terms
$$
 (ab+cd)\cos(2\pi V/81)+(ac+bd)\cos(2\pi U/81)
 +ad\cos(2\pi(U+V)/81)+bc\cos(2\pi(U-V)/81).
$$
All stored amplitudes stay between 0 and $S$ since cosine representatives are bounded by $C$. At these amplitudes the error in the divided square is at most $12 S^2/(16 C)<1$. Clipping below zero, taking the square root and flooring costs less than two units in total, by $|\sqrt x-\sqrt y|\le\sqrt{|x-y|}$. The exact transform is sup-norm nonexpanding by the triangle inequality. Hence adding $2+2j$ at a terminal node is safe. The integer choice between stopping and continuing uses the sum for both signs discounted by $\lambda^{-2j}$, with common denominator cleared. Early stops, including the small-size cutoff, always charge the **full** terminal bound. They need not minimize the final maximum. This proves the finite part of (7).

### A2. Six tests re-enter as a six-output system

[PROVED — PAPER] Here is the collision improvement independently of the table. Take six guarded triples $G_i L_i V_i$, each word of length $m$, inside a single scalar prefix, with optional extra initial letters. Freeze everything except the six $L_i$; let $\rho$ be the conditional distribution modulo $9^m$ of the derivative at zero of the prefix including the output, divided by $u$ to the prefix length. For any full-output bound $H_6(j)\ll\lambda^j$ with $2\le\lambda\le9$,
$$
               \mathbb E\sum_c\rho(c)^2\ll (m+1)^6(\lambda/9)^m .           \tag{13}
$$
The range stated is sufficient. There is no match constraint in this expectation. This is the collision input to (2), now with an exponentially **smaller** base than the one-digit $C_6=5/16$ at $\lambda=2.240$.

**Cut and cancel.** Compare independent hidden words with the same frozen data. In the ratio of prefix derivatives, derivatives of the $V_i$ cancel modulo $9^m$: their arguments agree to this precision because of the next guard, or the final zero input. The extra initial derivative cancels by the first guard. For each $G_i L_i$ its argument is $V_i(0)$ modulo $9^m$. Thus given the guards, extra letters and the compared hidden words, the six ratio tests have **independent input words** $V_i$. For the last disagreement in $L_i,\widetilde L_i$ cancel the shared suffix derivative. If its length is $h_i<m$, the ratio as a function of the input $x$ is
$$
 R_i(x)/R_i(0)=1+9^{h_i+1}\big(a_i x+9F_i(x)\big),\qquad
 a_i\in\mathbb Z_3^\times,\quad F_i\in\mathbb Z_3\langle x\rangle .          \tag{14}
$$
Indeed before reinserting the common suffix, at opposite signs $b'_s/u=1+sux\bmod81$, while the older scaled derivatives are constant modulo 81 after substitution (argument variation divisible by 9 and nonconstant coefficients already divisible by 9). The linear difference is a unit times 9, all higher terms divisible by 81. Reinsert the suffix of width $h_i$, whose centered scaled map has unit affine reduction modulo 9. This proves (14), also for $h_i=0$.

Set $r_i=\min(m,h_i+1)$, using $r_i=m$ for equality. All ratios are in $1+9\mathbb Z_3$. The logarithm there is additive and preserves difference valuations: expand the series, using $2(j-1)-v_3(j)\ge2$ for $j\ge2$; the formal product identity follows by differentiation in the two variables and evaluation at zero, then convergence. Thus after subtracting the constant, dividing $\log R_i$ by $9^{r_i}$ for $r_i<m$ gives a map in $\mathcal U$, by (14). The match is a single **additive** constraint on six delayed outputs plus a fixed constant. This is exactly U in packet form with $Q=9,b=6,w=m,\alpha=1/2,\sigma=\lambda/9$ (use $\lambda<9$; at 9 the bound is trivial). There is no need for a density assertion about a single slope.

**Cost the delays, then stop paying digit by digit.** Let $R=\max r_i$. Before digit $R$, reveal the next input sign of each active lane at digit $t\ge r_i$, starting at $t=0$. With $v$ lanes active a prescribed digit costs at most $1$ if none, $1/2$ for one through three, and $3/8$ for four or five. For the last bound freeze all but four, use inversion modulo 9 and Hölder: the four steps are units and $9^{-1}\sum_j|\cos(\pi j/9)|^4=6/16$. All these costs are at most $(\lambda/9)2^{6-v}$ for the stated range. The inputs already revealed at depth $R$ have lengths $R-r_i$. Condition on their individual signs, fixing the carry. If $R<m$, the remaining six centered outputs after division by $9^R$ are again in $\mathcal U$ (including unit factors), on independent tails of length at least $m-R$. For instance the new map for lane $i$ is the centered composition of the log output with its input prefix divided by $9^{R-r_i}$. The remaining match probability is at most
$$
            9^{-(m-R)}H_6(m-R)
$$
by inversion and Hölder, with arbitrary shifted target. This is 1 at $R=m$. This use of the **whole remaining precision** is essential. The total missing lane-digits before $R$ are $\sum_i r_i$. A prescribed delay vector has probability at most $2^{6-\sum_i r_i}$ by common suffix agreement. This cancels the loss $2^{\sum_i r_i}$; sum over at most $(m+1)^6$ vectors. This proves (13). No independence is claimed after conditioning on the match.

### A3. Summable twentieth shells and regularity

[PROVED — PAPER] For $n=19m+i$, $m\ge1$, $0\le i<19$, $N=18m+i$, the exact twentieth shell of any fixed output in $\mathcal U$ satisfies
$$
 \sum_{\substack{h\bmod9^n\\9\nmid h}}|\widehat{U_*\nu}_n(h)|^{20}
 \ll (m+1)^6 H_{18}(N)(\lambda_6/9)^m H_{10}(m)^2 .                        \tag{15}
$$
Take the difference of the full moments at $n$ and $n-1$ **before** taking a supremum. In the signed match, condition on $N$ letters of every coordinate. The common indicator of the prefix constraint has multiplier $9^N$; inversion of the two remaining constraints cancels precisely the frequencies divisible by 9, leaving the exact $m$-shell. Indeed the residual target and normalized suffix maps are the same at both depths, and $e_{9^{m-1}}(hx)=e_{9^m}(9hx)$. Bound the product of twenty absolute suffix coefficients by the average over distinct pairs of the product of their tenth powers (geometric mean over the pairs equals the original product). For a fixed pair of prefixes the remaining 18 satisfy the prefix constraint with probability at most $9^{-N}H_{18}(N)$ by inversion and Hölder. Now the selected prefixes average independently. This is where the loss at arity 18 enters.

In each selected prefix use $i$ extra letters and the six triples. Modulo $9^m$ the normalized suffix map is $cY$, with the slope $c$ of (13) and $Y=[V_6]/V_6'(0)$, by Taylor through the last length-$m$ word. In particular $Y$ is frozen and belongs to $\mathcal U$. On the exact shell a unit acting on a point has stabilizer of size at most 3, including partial 3-conductors. Apply (2) to $f=|\widehat{Y_*\nu}_m|^{10}$ on this shell, with $\|f\|_1\le H_{10}(m)$, then Jensen and (13). Cauchy–Schwarz between the two independent averages gives (15). The two uses of the same collision calculation are different: (1) tests a point, (15) transports an entire shell function. There is no claim that the two signs span a nine-element residue **field**.

[EXACT COMPUTATION] With (7) the base per $m$ in (15) is at most
$$
 \rho=\frac{2.240}{9}\,(1.550)^2(1.027)^{18},\qquad
 \lceil10^6\rho\rceil=965911<10^6 .
$$
Using instead the one-digit factor $5/16$ gives a base **above one** with these rates. This is a failure of that substitution, not a necessity theorem about all digit methods.

[PROVED — PAPER] The polynomial loss is summable against this exponential decay. Thus $\sup_m H_{20}(m)<\infty$, and Hölder gives uniform absolute Fourier tails for products of any 20 outputs. Inversion gives the upper counts at all histories for every $k\ge20$. Combine with the all-history lower count from A8 §§3–4 for $k\ge10$: normalized counts are bounded above and below. Uniform distributions on compatible length-$n$ cylinders have mass comparable to $\beta_k^{-r}$ below any occupied prefix of length $r\le n$ by the count ratios. A cylinder subsequence gives the corresponding probability on the exact fiber, hence the two local Hausdorff estimates by covers and mass distribution. In the notation and parameter range of A8, including its rational scaling,
$$
       9\le k_*\le k_{\rm reg}\le20,\qquad 10\le k_{\rm loc}\le20 .
$$
At nine (7) applies even to transient tuples with common leading slope. Level covers and A8's lower bound give
$s_9\le\dim_H F_9(y)\le s_9+\log_9(1.675)$ for every target. By Parseval the squared root densities integrate to at most $O(1.027^n)$ using $H_{18}$. The set with excess at least $\delta>0$ is covered eventually at level $n$ by at most $O(9^{n(1-2\delta+2\epsilon)}1.027^n)$ cells: such targets eventually require at least $\beta_9^n9^{(\delta-\epsilon)n}$ prefixes. Take the union over starting levels, then $\epsilon\downarrow0$, giving the additional bound $1-2\delta+\log_9(1.027)$ (negative means empty).

[OPEN] **Limit of this transfer.** The base $1.675$ is not 1; exponential upper bounds on $H_{10}$ do not settle A8 (16). More structurally, (10)–(12) only use the current two congruences before abandoning the common phase. The bounds still hold if a new high residual digit is picked separately at every product node with a one-digit residual, since (8) only needs a common $B$ for its immediate children. Such a relaxation admits exponential excess: with one-digit weight $W=N_1>0$ at nine, uniform independent choices give expected total weight $\beta_9^r W$ after $r$ steps; for $9^r>2^9$ this is nonintegral. Some choices give a strictly larger integer, by a uniform factor at fixed $r$ by finiteness of $W$. Iterate. Thus even optimizing **this relaxation** cannot prove zero pressure. A3 additionally uses a common long prefix constraint and the signed exact shell. The transfer is a new upper theorem relative to A8, not a claim to have closed its primary equality.

## 5. Nonlinear rank and the schedule boundary

### N1. Fiber mass, cancellation, and rank on slices

[PROVED — PAPER] Use the additive binary stream model of F8 §A, but allow **any causal Boolean sheets** $P_j(V)$ on a fixed finite number of uniform plaintext streams $V$. Observe $(V,Lz+P(V))$ with independent noise, $\mathbb E(-1)^{z_i}=\delta_i\in[0,1-\epsilon]$, and causal invertible unitriangular linear $L$. First remove $L$ by applying its inverse to this coordinate and the sheets. Put $N=n-1$, $I\subseteq[0,N]$ containing $N$, $a(I)=\sum_{i\in I}-\log_2\delta_i$ (infinite if any fair bit occurs), $P_I=\sum_{i\in I}P_i$ in $\mathbb F_2$. Use Boolean functions on the actual finite prefix, not independent choices of sheets at each depth.

Tests missing the newest noise-coordinate bit vanish by fresh plaintext, as in F8. The others have a fixed noise multiplier $2^{-a(I)}$ and free plaintext linear twists. This yields the following replacements for rank.

* **Exact nonlinear class.** Suppose for each $I$ one can linearly split the uniform bits as $(x,y)$ so $P_I=x\cdot F_I(y)+g_I(y)$. There is no degree restriction on $F_I$. Summing in $x$ gives the exact surviving factor
$$
 M_I=\max_{b,d}\left|\,2^{-\dim y}
            \sum_{F_I(y)=b}(-1)^{g_I(y)+d\cdot y}\right|,\qquad
 B_n=\max_I 2^{-a(I)} M_I .                                               \tag{16}
$$
If $g_I$ is affine on a largest fiber (restriction of some affine function), $M_I$ is exactly the mass of that fiber. Equality with the largest mass requires precisely that condition, by equality in the triangle inequality for signs. Thus on this class the exact replacement for rank is minus the logarithm of the maximum fiber mass: **count preimages**, not Walsh coefficients. A linear $F_I$ recovers rank. For example with a single shear $tXY^m$ and the noise coordinate, the map on $Y$ is $Y^m\bmod t^N$ followed by invertible reverse triangular mixing (newest sheet included). For odd $m$ its largest mass is $2^{-\lceil N/m\rceil}$: the zero fiber has that mass; at order $b$ with $mb<N$ a nonzero value fixes $Y$ modulo $t^{N-(m-1)b}$ by the unit geometric sum for two equal-leading units. This also works when older tests are used.
* **Rank sandwich without a linear side.** For each $I$, after an invertible affine change of plaintext bits, fix $r_I$ of them so that every remaining slice is quadratic or lower. Let $R_I$ be the *least* binary rank of the polar form of a slice. Write $D=\min_I (a(I)+R_I/2)$. Then
$$
 \max_I 2^{-a(I)-R_I/2-r_I}\le B_n\le 2^{-D}.                              \tag{17}
$$
For a quadratic $Q$, square a normalized linear-twisted average and difference by $h$. The inner sum vanishes off the radical of the polar form; on the radical $Q(h)+Q(0)$ is linear. The square is zero or $2^{-\mathrm{rank}}$, and a linear extension attains the latter. This gives the upper bound by averaging slices. Use a maximizing remaining-variable twist on a least-rank slice; Walsh inversion in the fixed bits bounds the value on this slice by $2^{r_I}$ times the largest full coefficient, proving the lower bound. Changes of coordinates concern the free linear tests at a fixed $I$, not a change to what is primitive. With bounded $r_I$ this decides Rajchman by $D\to\infty$ and power by $\liminf D/n>0$; with uniformly $o(n)$ fixed bits it still decides power. It covers, for example, sums of arbitrary quadratics multiplied by functions of a bounded number of shared selector bits.
* **Sharp warning.** Ignoring the signs on fibers can lose a linear exponent. Let $y=(a,b)$ be two $m$-bit strings, $F=0$ and $g=a\cdot b$. The raw mass is one and $M=2^{-m}$ by the same polar computation. One can add the same disjoint genuinely cubic part $x\cdot(y_1 y_2)$ to both $g=0$ and this example (two new scalar bits and their product, with one free $x$); it multiplies both maxima by $3/4$ without changing the ratio. Even the rank of high-order monomials alone cannot distinguish these. The cost of fixing variables in (17) is not harmless when linear: fixing $a$ makes every slice affine and realizes the full factor $2^{-m}$. These are obstructions to the proposed **statistics**, not a theorem that no algorithm can evaluate a finite sheet.

### N2. One nonlinear polynomial list, two laws, and an entry switch

[PROVED — PAPER] Work over $\mathbb F_2[[t]]$. Fix any odd $m\ge3$. First describe hidden coordinates $X,B,Z,U$ with independent fair bit streams $x,b,z$ and an independent noise stream $E$. Use
$$
 U=E+\frac{t}{1-t}\sum_{i\ge0}x_i b_i z_i t^i .
$$
These have the affine recursion with letter $(a,b,c,e)$: prefix $a,b,c$ to the first three streams and set $U=e+tU'+tabc/(1-t)$. Conjugate all branches by
$$
 \Phi(X,B,Z,U)=(X,Y=B+t Z^m,Z,U).
$$
In the observed coordinates the second branch coordinate is
$b+tY'+t^2(Z')^m+t(c+tZ')^m$; the others are as above. These are genuinely nonlinear polynomial branches with affine invertible formal reduction after removing the digit and dividing by $t$. For instance the coefficient of $(Z')^m$ is $t^2+t^{m+1}\ne0$. The map is a triangular polynomial conjugacy, **not** an assertion of nonlinear nonconjugacy. In the observed plaintext the gate involves $x_i z_i(y_i+[t^{i-1}]Z^m)$, with the negative coefficient read as zero. Its cubic part $x_i z_i y_i$ cannot be removed by affine changes of the plaintext. The two letter laws use $\delta_i=1/2$ at a read and 0 otherwise; every letter has probability at least $1/32$. There is no state-dependent choice of the law. This is a fixed scalar-polynomial-coordinate **vector** coding, not one scalar common forward.

With identity entry, off reads $B_{N+1}=0$. At a read $N$ with previous read $J$,
$$
 B_{N+1}=\max\left\{\tfrac12(3/4)^N,\quad
                         \tfrac14(3/4)^{N-J}\right\},                     \tag{18}
$$
omitting the second term if necessary. Indeed $X,Y,Z$ are independent Haar. In (16) the active coordinates for $x_i$ have multiplier $b_i z_i$ whenever an odd number of selected sheets have index $>i$. Under the plaintext law the recovered $B=Y+tZ^m$ and $Z$ are independent Haar, and the maximum fiber is the all-zero one of mass $(3/4)^{\#\text{active}}$. No nonlinear reindexing of the linear twists is presumed: zero twist attains the bound. Any nonempty older selection leaves the segment from its last read to $N-1$ active and costs at least one extra read. Just $J$ attains the second alternative. This proves (18).

For infinitely many reads, Rajchman is exactly divergence of successive gaps and power exactly a positive lower limit of gap divided by the later time. Finitely many reads give eventual zero. Consequently **Rajchman is $\Pi^0_3$-complete and power $\Sigma^0_2$-complete** on these law schedules in the product topology, under continuous reductions from Cantor space. For the upper bounds, at each depth the tests $B_n\le 1/j$ and $B_n\le 2^{-n/j}$ are clopen. Require the first eventually for each $j$, or the second eventually for some $j$. These upper bounds are universal for finite-prefix schedule models.

For completeness, for $\forall i\,\exists j\,\forall l\,C_{ijl}$, with clopen tests and indices starting at 1, at stage $s$ take each row's least $j\le s$ surviving $l\le s$, or $s+1$; initialize at 1. These trackers never decrease and stabilize exactly on successful rows. Start with a read at 1, then append a gap equal to the least $i\le s$ whose tracker increased, or $s+1$ if none. Gaps tend to infinity exactly if all rows succeed. For a $\Sigma^0_2$ test use one row and from time $r$ append gap $\lceil r/j_s\rceil$ with $j_s$ its current tracker. The ratio to the new time has positive lower limit exactly for a stabilizing tracker. Both reductions are continuous because finite stages need finitely many clopen tests and every gap is positive. These normal forms follow by writing closed sets as intersections of clopen neighborhoods. Neither language is recognizable by a finite Büchi automaton: intersect with infinitely many reads, obtaining a nonempty language with no ultimately periodic member, whereas a recurrent accepting loop could be repeated. Even on computable schedules there is no general decision algorithm given a generating program: read at every time until a given machine halts, then never again. Either property would decide halting (the usual diagonal program halting exactly on a negative self-prediction rules this out). This is distinct from finite-depth evaluability.

**Same branches and laws, change only the entry** to
$$
 (X,Y,Z,U)\longmapsto (X,Y,Z,U+tX(Y+tZ^m)^m).
$$
Now **all schedules have power**. In (16) put $h_j={\bf1}_{j\in I}$, $h_N=1$. The $i$-th fiber equation for a prescribed row is
$$
 \left(\sum_{j>i}h_j\right)b_i z_i+
 \sum_{j=i+1}^{N}h_j [t^{j-1-i}]B^m=\text{prescribed bit}_i .            \tag{19}
$$
Let $r=\lfloor N/2\rfloor$. Condition on $Z$ and $B\bmod t^{N-r}$. For $i=r-1,r-2,\ldots,0$, the first term is known and the second successively fixes coefficients $N-r,\ldots,N-1$ of $B^m$. Thus $B^m\bmod t^N$ is specified. Set $b_0=\lfloor r/m\rfloor$. The event $v(B)\ge b_0$ has probability $2^{-b_0}$. Otherwise the revealed order $b<b_0$ makes any two feasible lifts agree modulo $t^{N-(m-1)b}$ by the odd-power difference calculation. The conditional probability is at most $2^{-r+(m-1)b}\le2^{-b_0}$. Hence $B_{N+1}\le 2^{1-b_0}$ uniformly, even before charging the noise. This argument keeps the persistent cubic term in every equation. It proves a contrast between a trivial schedule language and two complete ones on exactly the same branch dynamics.

[OPEN] A computable finite-depth test, a Borel classification, and a finite-state recognition theorem are different assertions. The complete examples do not exclude simpler criteria on restricted models. No exact rank-only rule for arbitrary higher-degree phases or finite-law hardness on a single scalar restricted forward follows.

## 6. Seven-point assessments

[PROVED — PAPER] Numbering for each result and its stated consequences: **1** novelty relative to Round 8; **2** status; **3** infinite scope; **4** explicit open item; **5** capability beyond the compared arguments; **6** relevance to original problems; **7** priority. “Unconditional” means under the displayed hypotheses, without a conjectural input. Numerical inequalities in A1–A3 have the separate exact certificate above.

* **U (including (2), the packet form and the two recoveries).** 1. The point identity, F8 escape and the two recoveries are reused; the extensions are variable-content weighted prefix cuts and a delayed packet returning to full moments. 2. Unconditional. 3. All finite width-one spanning alphabets meeting (1)'s budget, and all independent packets as specified. 4. Answers the requested unification, not necessity. 5. Rates can depend on the remaining precision after paying row-specific content and exceptions. 6. The shell transport version enters A3 directly. 7. External priority unverified.
* **U+ (3).** 1. New relative to the two separate F8 examples, with genuine coupling and repeated projected letters. 2. Unconditional. 3. All integral couplings and positive time-inhomogeneous laws as specified. 4. Demonstrates strict gain over the disjunction. 5. Handles intermediate valuations without a product law or a universal separating pair of row families. 6. A vector extension test, not itself a scalar fiber estimate. 7. External priority unverified.
* **M (4)–(5).** 1. The three/two-level distance bound is the new refinement; qualitative decay already follows from R6-F. 2. Unconditional. 3. All ramification, residue degrees and indicated rational schedules. 4. Yes, F8's single-T question in the stated T/W model, even all-W. 5. No field-dependent torsion count or wild pole lifting for the window. 6. Scalar switching and analytic images in G; not a nine-element-field argument for A. 7. External priority unverified.
* **D (fixed-scale excess).** 1. A same-shell pair-mass equivalence in place of isolated obstruction examples. 2. Unconditional. 3. All vector laws over the local fields of §1. 4. Answers the general arithmetic detection question, not efficient prediction from generators. 5. A positive distance statistic with exact exclusion of lower conductors. 6. Detects failure in varying projections; it does not by itself give a low-order moment bound. 7. External priority unverified.
* **G.** 1. An iff for analytic images rather than the F8 support examples. 2. Unconditional with the uniform conditional estimate. 3. Arbitrary fixed analytic maps and parameter dimension in mixed characteristic. 4. Answers the variety issue in this class only. 5. Nonlinear singular images tested by affine containment. 6. Applies to observables of the M repellers; does not estimate all simultaneous sum histories. 7. External priority unverified.
* **R (6), including projected factors.** 1. Replaces F8's small-coordinate sufficient obstruction by a transition criterion. 2. Unconditional. 3. All indicated finite rational groups, rational digits and positive homogeneous Markov chains. 4. Resolves the bounded rational rotation subclass, not infinite rotation groups. 5. Entropy detects nondecay even without a cone witness, at bounded shell gaps. 6. Excludes arithmetic projections from any proposed ambient decay theorem; no implication of a Fan–Liao counterexample. 7. External priority unverified.
* **A1 (7)–(12), including the tensor rule and the relaxation limit.** 1. The two-column signed twists and depth-dependent stopping improve A8's one-column renewal; the lookahead obstruction is reused. 2. Unconditional, with exact finite arithmetic. 3. All depths and every structural parameter at block base nine. 4. Strictly improves the low-order and recurrent upper bounds, not boundedness at nine or ten. 5. Keeps interference through two constraints and charges each branch at its own depth. 6. Gives the stated upper dimension and exceptional-set improvements and the inputs for A3. 7. External priority unverified.
* **A2 (13)–(14).** 1. Guarding and first differing jets are from A7/A8; closing the active part by a fresh full moment is the gain. 2. Unconditional inequality from any stated sixth-moment bound, with (7) supplying one. 3. All precisions, delays, histories and parameters of A1. 4. Solves a quantitative subproblem of the requested transfer. 5. Beats the one-digit collision cost after logarithmic normalization. 6. Supplies the slope estimate used for twenty outputs. 7. External priority unverified.
* **A3 (15) and geometric consequences.** 1. A8's exact-shell subtraction is reused; summability and local upper endpoint 20 instead of 24 are the new conclusions. 2. Unconditional with (7)'s certificate. 3. Every arity at least twenty, all targets, including asymmetric systems. 4. Improves the explicit upper range, does not decide the exact minima. 5. Closes a contraction that the same rates with the digit-only cost cannot. 6. Direct all-history counts and local regularity for the original rational family under A8's scaling. 7. External priority unverified.
* **N1 (16)–(17).** 1. Nonlinear fibers and quadratic slices replace F8's bilinear rank. 2. Unconditional. 3. Arbitrary causal sheets with the stated decompositions, at every precision. 4. Extends the invariant, not a general efficient compression. 5. Exact mass criterion with an equality condition and quantitative loss when fixing selectors. 6. Tests nonlinear entry effects and failure of rank heuristics, not an odd-prime moment bound. 7. External priority unverified.
* **N2 (18)–(19).** 1. The trackers are F8's; nonlinear polynomial branches, cubic survival and erasure of hardness by an analytic entry are the new tests. 2. Unconditional. 3. Every odd $m\ge3$ and every binary schedule. 4. Resolves the requested beyond-bilinear complexity test, not the separate scalar common-forward question. 5. Changes the schedule language without changing any branch or letter law. 6. Shows why a general finite-memory classification cannot be assumed in symbolic decay problems. 7. External priority unverified.

## 7. Reproduction and limits of the computation

[EXACT COMPUTATION] From the project root run `python3 -B theory-exploration/round9/r9-F/verify_r9_f.py` (exit 0). Standard library only, no input files or floating-point calculations. The only computational dependencies of the transfer proof are the finite inequalities in (12), the delay comparisons and the final rational product. The verifier also cross-checks the following separate finite facts:

* In $\pi^e=2$ arithmetic for $e=1,2,3,4,7,11$, for the W inverse through zero the reciprocal scaled derivatives at arguments 0 and 1 have difference and sum orders $e+1,e$. This probes the reflection issue, not the general torsion proof.
* 33,033 distinct unordered projected generator-string pairs through length five, maximum observed determinant order 2; the hybrid graph determinant and scalar jet differences. The curve test uses exact squared-coefficient histograms for 15,624 primitive rows at $p=5$ through depth three, using equality of coefficients in each last-layer coset to certify vanishing at the primitive root. The large-digit rotation test gives 729 distinct centers at depth six.
* 10,752 compatible first-column cases, including 72 integer wraps, check the carry and separated phase; all 18 lane states and four two-sign updates are checked. The six unit classes are **all** run in the interval certificate. The initial run of the delay check exited 1: the crude $1/2$ bound for five active ratios exceeded $2(2.240/9)$. Keeping four of those signs gives $3/8$ as proved above; the final run checks this stronger bound.
* For all six $g$, the asymmetric cubics with $c_{+,3}=1,c_{-,3}=2$ and output $x+9x^2$ give 48 whole-prefix slope ratio comparisons modulo $9^6$ against the products after cancellation, including additivity of the truncated 3-adic logarithm. At delays $(1,2,1,3,2,1)$ the verifier fixes the individual early signs, then computes the six-lane convolution of the last three digits and checks the sixth power of its peak against the product of six triple-match counts. These tests concern the new return to $\mathcal U$, independently of the rate certificate.
* 60 full Walsh histogram comparisons against (16), over every law mask through depth four, for $m=3$ with both entries, including the zero modes and the gap formula where applicable. These finite checks do not certify the complexity reductions or asymptotics.

## Audit Revision Log (Post R9-RT-F)

M1 permits the prescribed buffer without conditioning later seeds. M2 specifies coordinatewise exposure; M3 clarifies the signed-match instruction. The initial delay check failed (exit 1): at five active lanes $1/2>2(2.240)/9$. The verifier checks the corrected $3/8$ bound down to $\lambda=2$ and the (19) lift and index bounds for $m=3$, $N=12,13$, $b_0=2$.
