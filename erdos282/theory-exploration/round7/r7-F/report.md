<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# R7-F | A common continuation after the last disagreement

[PROVED — PAPER] **Answer to A: yes.** In the notation of R6-F, uniformly in the admissible output, deterministic schedule and positive Markov law,
$$
 B_n(U(X_0))\le C\exp(-cM(n)).
 \tag{1}
$$
There is also a conditional interval version. The exponent is optimal up to constants as a function of the count. The proof keeps the buffered bridges of revised R6-F but uses the random letters **between** them a second way. It takes a collision before paying for the length of the interval.

[PROVED — PAPER] **Answer to B.** A positive carry-matching invariant with chart propagation gives a two-sided test at every shell, even when the answer is zero. There is a logarithmic-copy version for rates and a version discarding certified dissipative histories. This is a finite combinatorial test, not necessarily efficient. For the R6-F three-type system we can go substantially further without computing that invariant: for arbitrary separated exceptions the ordinary start has power decay; for the star start the count through $n$ characterizes all doubling rate envelopes, with an exact lower logarithmic exponent for regular sublinear scales. In particular no lacunarity or burst hypothesis is needed for the power criterion.

[PROVED — PAPER] **C1 only.** Over $\mathbb F_q((t))$, in the full-reduction-degree simple-root class below, **one** step of degree prime to $p$ suffices for power decay under arbitrary further switching with additive wild steps. Even identically zero second derivatives are allowed. An all-wild separable polynomial can fail even Rajchman decay.

Labels apply until the next label. Proofs are mathematical, not machine certifications. The internal references are R4-F §§1–5, R5-F A–B, revised R6-F A–B and R6-redteam FA §3.1. No external priority claim is made.

## A. Dispersion on the scale of the count

### Setup

[PROVED — PAPER] Write $v(p)=1$, and use coefficient order (minimum valuation) and the Gauss norm on restricted series, whose coefficients tend to zero. Write $[F]=F-F(0)$. An admissible series is integral with formal reduction affine of unit slope. Its inverse is admissible by contraction of the nonlinear remainder after removing the affine part. These maps preserve distances, by differencing, and preserve norm by substitution in both directions. A normalized chart also has value zero and derivative one at zero. Write $N(F)=[F]/F'(0)$ when defined with this property.

A type has at least two branches $w=c+p^{e(w)}U_w$ with disjoint image balls, $1\le e(w)\le E$, $U_w$ admissible; they invert one nonconstant restricted series on the disk. The alphabet is finite. Positions start at zero, words act outermost first, and the type schedule is deterministic. All initial and one-step probabilities are at least $\beta>0$, possibly time dependent. The nested balls define $X_i$ from time $i$ onward. Put
$$
 e_{p^n}(x)=\exp(2\pi i(x\bmod p^n)/p^n),\qquad
 B_n(Z)=\max_{p\nmid h}|\mathbb E e_{p^n}(hZ)|.
$$
Power decay means $Ce^{-cn}$, Rajchman means $B_n\to0$. Constants in A depend only on the alphabet, $p,\beta$ (with the R6-F window length fixed).

A word $P$ has precision $t(P)=\sum e$, derivative $p^{t(P)}\Lambda_P$ with $\Lambda_P$ a unit of constant formal reduction, and scales all distances by $p^{-t(P)}$. This follows by expansion at each inner center. An outside admissible output contributes zero precision. Every ball of depth $a$ forces at least $\lfloor a/E\rfloor$ initial choices, so its conditional mass is at most $(1-\beta)^{\lfloor a/E\rfloor}$, also for stopped centers at precision at least $a$. The normalized past forgets older words:
$$
 \|N(AP)-N(P)\|\le p^{-t(P)}.
 \tag{2}
$$
Indeed the terms beyond the linear one in the older normalized Taylor expansion retain a contraction after division. This includes an arbitrary outside output. Thus the closure of the unadorned $N(P)$, including the empty word, is compact by extraction of successively fixed inner suffixes.

As in R6-F take $b=k+1$ with $2^k>w_p$, $w_p=p-1$ for odd $p$ and $w_2=2$. A length-$b$ window is legal if there are normalized charts $C_i$ at its boundaries with
$C_i w=a_{i,w}+d_{i,w}C_{i+1}$ for every branch. Otherwise its start is a defect. $M(n)$ counts windows entirely in the first $\lfloor n/(8E)\rfloor$ letters. We need only the following direction of the rigidity argument. At a defect, for any normalized history $H$, two words $W_1,W_2$ have nonconstant ratio
$$
 R=\Lambda_{HW_1}/\Lambda_{HW_2}.
$$
Otherwise the same constant-ratio property holds at each shorter prefix by appending a common continuation, cancelling and using analytic identity on its ball. A nonzero restricted series has isolated zeros by translation and its first nonzero term. In characteristic zero the property integrates, so at each boundary the normalizations agree, giving the forbidden charts. The proof of (1) in fact only requires this differential obstruction.

For any nonconstant integral $R$ set $q(R)=\operatorname{ord}[R]$ and $d(R)$ the **last positive** index attaining that order. If $w>q$, the set $R(y)\equiv a\bmod p^w$ lies in at most $d$ balls of depth
$$
 D=\lceil(w-q)/d\rceil .
 \tag{3}
$$
The order-$d$ divided difference of $p^{-q}[R]$ is a unit at any nodes: higher monomials contribute integral complete homogeneous polynomials times nonunits. At $d+1$ nodes in distinct such balls, subtract the common residue and use Lagrange interpolation. Each term has order at least $w-q-d(D-1)>0$, impossible. This proof also works in positive characteristic.

For each defect type string choose a witnessing pair at each history in the compact closure. By continuity, a finite cover gives uniform $q\le Q_0,d\le D_0$: the coefficients through the last maximum and the strict tail bound persist under norm errors $<p^{-q}$. Prescribe one arbitrary guard string of $g>Q_0$ letters immediately before each selected window, and choose the pair for **that** guard. In two different older pasts followed by this same guard the resulting ratio still has these bounds. Indeed normalize the two pasts through the guard, use (2), differentiate and substitute, multiply and divide by unit series; apart from constant units the perturbation is $\le p^{-g}$. These arguments do not require a nonvanishing first derivative of the ratio.

### A split with a coupled collision

[PROVED — PAPER] Condition on a past of precision $s$. Use an outer interval of $a$ letters, $s+Ea$ small enough that $n-s-u\ge2w$ for each possible interval precision $u$, where $w\ge1$ is the residual precision. Let $\mathcal O$ be information on this interval such that the future law is fixed given $\mathcal O$ and independent of the remaining choices (in particular fix the final state for Markov laws). Suppose there are at most $J$ possible $u$ for each reveal. Take two conditionally independent draws $P,P'$ of the interval given $\mathcal O$, putting the fixed outside through the past, including output, on both. Write $u,u'$ for their interval precisions. On $u=u'$ sample a single future, stopping its middle $V$ at first precision
$$
 v'=n-s-u-w+j,\qquad 0\le j<E.
$$
Define
$$
 \Gamma=\Pr\{u=u',\ \Lambda_P(V(0))\equiv\Lambda_{P'}(V(0))\pmod {p^w}\}.
$$
Here $\Lambda_P$ removes the full scale $s+u$. This probability averages over the reveal. For the original conditional coefficient $Z$ at any primitive numerator,
$$
 |Z|^{2r}\le J^{2r-1}p^E\,\mathcal M_r(w)\,\Gamma ,
 \qquad
 \mathcal M_r(w)=\sup_\eta\sum_{a_1\bmod p^w}|\widehat\eta(a_1)|^{2r},
 \tag{4}
$$
where $\eta$ ranges over admissibly transformed fresh suffix laws at precision $w$, and hats use probability normalization.

Indeed, for each reveal and each $u$ independently sample $V$ at that threshold from the fixed future law. Taylor modulo $p^n$ leaves, besides a constant phase, the frequency $p^jh\Lambda_P(V(0))\Lambda_V(0)$ at precision $w$ on $N(V)$ of the fresh suffix. The error has order at least $s+u+2v'\ge n$. For fixed $V$ take the sublaw $\nu$ of $\Lambda_P(V(0))$ with the indicator of this $u$, not divided by its mass. Jensen with a zero outcome and Cauchy–Schwarz bound the $2r$ power of the group by
$p^E\mathcal M_r(w)\sum_c\nu(c)^2$, since the frequency map has multiplicity at most $p^E$. Average over $V$, sum powers with the displayed $J$ cost and use Jensen in the reveal. The sum of the collision terms is exactly $\Gamma$. Thus there is no conditioning on a rare width.

For every $\epsilon>0$ a fixed $r$ gives $\mathcal M_r(w)\le C_\epsilon e^{\epsilon w}$. Here is a short proof (R5-F). In an occupied depth-$d$ ball split paths at their first crossing of $d$, overshooting by $<E$. In each crossing two next choices of mass at least $\beta$ separate within the next $2E$ digits. For a fixed block length $l>2E$, every character of block conductor exponent $>2E$ distinguishes these groups pointwise by cyclicity. The independent-copy variance identity and the finite root spacing give modulus $\le\theta_l<1$, also for the mixture. By orthogonality the moment sum equals $p^w$ times the match probability of two sums of $r$ independent samples. Condition on individual lower digits; the carry is fixed. Inversion bounds the next block match by $p^{-l}(p^{2E}+p^l\theta_l^{2r})$. Choose $l$ then $r$ so the parentheses are $\le e^{\epsilon l}$ and ignore a terminal partial block. We will also use the sharper revised R6-F (M) in B.

### Unfreezing the common letters

[PROVED — PAPER] Take any interval inside the first $\lfloor n/(8E)\rfloor$ letters with $m$ contained defects, condition on its entire preceding past and let $w=m$ for $m\ge1$. In particular $v'\ge w$. Pack $N\ge c_0m-C_0$ disjoint slots of fixed length $L=g+b$ consisting of guard and window, leaving **four or more** exterior letters between consecutive slots and four at either end of the interval. Trimming and greedy selection cost only a fixed number of starts per selection. Also $N\le m$. If $m\ge1$ but $N=0$, then $m\le C_0/c_0$; skip (5), since (6) holds trivially for $C\ge e^{c C_0/c_0}$. Henceforth assume $N\ge1$.

First expose all exterior letters. Conditional on them the slots are independent Markov bridges. Expose whether each slot is one of its two prescribed strings, and the contents of every failure. This completes $\mathcal O$. The final interval state is known and $J\le1+(E-1)LN$. Both prescribed strings have bridge probability at least $\rho=\beta^{L+1}$, by multiplying the transitions from the left neighbor through the right neighbor and dividing by a probability at most one. We need no common right endpoint inside a slot. Before exposing success, the probability of disagreement in the coupled draws in that slot is $2ab/(a+b)$ for bridge masses $a,b\ge\rho$, hence at least $\rho$. Conditional on the exterior these experiments factor, so
$$
 \Pr(P=P')\le(1-\rho)^N.
 \tag{5}
$$

Now use a different disintegration of the **same** coupled law. Pin the first and last interval letters, the immediate exterior neighbors of all slots, and both strings in every slot. Call the remaining exterior positions free. Conditional on the pins, the free strings are ordinary Markov bridges. To check this, the marginal density of the exterior is its product of exterior transition factors with each slot replaced by its summed endpoint kernel. In detail let $K_j(x)$ be the product from the fixed left neighbor through slot string $x$ to the right neighbor. Let $C_j(x)$ be its reveal class (the two-element success class or a singleton failure). With $w_{\rm ext}$ the product of the factors not touching a slot, the joint mass of the exterior and strings $x_j,y_j$ is
$$
 w_{\rm ext}\prod_j
 \frac{K_j(x_j)K_j(y_j)\,\mathbf 1_{\{C_j(x_j)=C_j(y_j)\}}}
 {\sum_{z\in C_j(x_j)}K_j(z)} .
$$
When $i_0=0$, $w_{\rm ext}$ begins with the pinned initial probability $\pi_0(x_0)$ rather than an incoming transition, leaving the disintegration unchanged. Indeed the class mass occurs once, the conditional normalization twice. Every factor beyond $w_{\rm ext}$ depends only on pinned data. In any free stretch the conditional probability of any specified next letter, even given the fixed right endpoint, is at most $1-\beta^2$: each alternative costs at least $\beta$ for its incoming transition times at least $\beta$ for subsequently reaching the endpoint (use the last transition), divided by a probability at most one. The future beyond the interval is still an ordinary chain from the pinned last state.

For distinct draws the last differing slot is now fixed. Fix also all free letters before it. The two words there use the prescribed pair. The ratio $R$ through this pair has $q\le Q_0,d\le D_0$ up to a constant unit as proved above. The entire continuation after it is common. In testing for collision:
* drop the equal-total restriction for the upper bound, generating a common infinite future independently of the free letters from the pinned last state;
* replace $V(0)$ by the infinite future point at its start, since $v'\ge w$ and the normalized derivatives are integral;
* cancel the derivative of the common word after the pair.

More explicitly on equal totals the test is $R(Y)\equiv1\bmod p^w$, with $Y$ the point coded from **immediately after the pair**, including all remaining interval letters. This new test is defined without either total or stopping time. The preceding replacement uses only congruence, not independence of $V$ after fixing a total. By (3) the test specifies at most $D_0$ balls of depth $\ge(w-Q_0)/D_0$. Each forces the next $\lfloor D/E\rfloor$ letters, of which at least $c_1\lfloor D/E\rfloor-C_1$ are free or beyond the interval. Indeed the slots and their two pinned neighbors have bounded length and consecutive such groups have at least two free letters between them; the two endpoint pins cost at most two more. Thus the conditional cost is $\le C e^{-c_2w}$, including bounded $w$ by changing $C$.

Together (5) and this bound give $\Gamma\le C e^{-c_3m}$. Apply (4) with $\epsilon<c_3/2$, fixed $r$, and absorb the polynomial in $m+1$. This proves
$$
 \left|\mathbb E(e_{p^n}(hU(X_0))\mid\text{past before interval})\right|
 \le C e^{-cm}
 \tag{6}
$$
also when $m=0$. The whole initial interval gives (1).

**Why this changes the rate.** With the exterior frozen through the collision estimate, the argument of $R$ varies only through a common contraction of precision $\ell$ after the differing window. Testing at $V(0)$ alone loses $\ell$ digits and forces the moment cost to refer to the span. First-success trials instead bound a mixture by the probability of no hit plus the cost of one run. Multiplying such bounds would reuse the same later letters after conditioning on their behavior. Here there is just one comparison and one fresh suffix moment. The exterior fixes the width groups for (4); inside its collision probability we integrate the exterior back out **except at the Markov interfaces**. The guard deals with all possible older histories before this integration. A bounded fraction of the continuation digits are random whatever the spacing. The argument works unchanged after replacing $w=m$ by any fixed comparable positive integer in the allowed range.

[PROVED — PAPER] **Sharpness.** In the star family analyzed below put $m$ isolated exceptions at fixed spacing $>4b$ starting well after the initial boundary, then no more through a conductor exponent $n$ much larger than their last position and $m$. The defect count is $\asymp m$ by the chart test below and the primitive coefficient at one is $\gg2^{-m}$. For example $i_j=2^{j+j_0}$ with sufficiently large $j_0$ and $n=i_{j+1}$ give this lower bound on one infinite schedule by (15), and all but $O(1)$ of the exceptions already count up to bounded multiplicity inside $n/8$. Thus no universal superlinear exponent in $M$ is possible; there is no assertion that each schedule attains this worst case.

## B. Chart propagation and a carry-matching test

### What to retain about the past

[PROVED — PAPER] Here is one invariant with two levels of resolution. The first is a tree with metric and differential labels, useful for deleting large pieces **without** computing their sum distributions. The second measures the residual arithmetic obstruction by matching positive path weights. It involves no search for a numerator, trigonometric product or complex matrix. It need not reduce to a bounded-state automaton.

Keep at a node the time, last state, probability and
$$
 (z,s,\lambda,H),\qquad UP(x)=z+p^s\lambda H(x),\quad H=N(UP).
$$
Start with $(U(0),0,U'(0),N(U))$. On appending $w$ the new entries are
$$
 z+p^s\lambda H(w(0)),\quad s+e(w),\quad
 \lambda (Hw)'(0)/p^{e(w)},\quad N(Hw).
 \tag{7}
$$
Retain defect starts and, on a legal run, its charts. At entrance use $D=HC_i^{-1}$, not $H$ alone. If the run up to the next boundary is $A(x)=a+p^l u x$ in these charts, the incoming map there relative to the new chart is exactly
$$
 D_{\rm next}=N(D A),\qquad
 D_{\rm next}'(x)=D'(a+p^l u x)/D'(a).
 \tag{8}
$$
The new scaled slope is $\lambda uD'(a)$ and the center is $z+p^s\lambda D(a)$. Formula (8) can be used on branchwise affine stretches even if other choices make the schedule defective. Genuine legal $b$-windows have the unique overlapping charts of R6-F: equal widths follow by ruling out a strict affine contraction preserving the common forward function in charts, and slopes differ by torsion by its finite affine symmetry group (finite fibers, no translation torsion). In two presentations of a $k$-block, the change of chart conjugates the maps between corresponding word balls, by identity. Among $2^k>w_p$ words two inter-ball maps from a reference have the same slope. Their quotient is a nonzero translation conjugated to an affine map with torsion slope. Iterating through its order gives a nonzero period of the derivative of the chart change. Multiplying the period by $p^j$ and taking differences forces the derivative constant, hence the normalized change is identity. One word then forces all subsequent charts.

Store the following **split tests** on pieces of the tree. For two histories through a split, measure $q,d$ of the ratio of their scaled derivatives, with $q=\infty$ for a constant ratio. A common later word of precision $\ell$ pulls back each ball in (3) to at most one ball, losing at most $\ell$ digits. Thus for a comparison at residual $w$ the usable depth is
$$
 \left(\left\lceil (w-q)/d\right\rceil-\ell\right)_+
 \tag{9}
$$
when $q<w$, zero otherwise. This tests the transported histories, including any competing cancellations. It does not add up the curvatures of individual steps.

For clarity, one implementable deletion rule is the following. At a prefix use its conditional probability law and any split (4) before the remaining precision is exhausted. For each reveal and each pair with the same precision use the last differing block and (9) with the common suffix of the outer interval. Charge the pair the lesser of one and $d(1-\beta)^{\lfloor\text{depth}/E\rfloor}$, using one on identical pairs or unavailable tests. Indeed the remaining random middle is a fresh stopped center at precision $\ge w$. Average the charges with the two conditional path probabilities, using zero on unequal totals. This bounds $\Gamma$. Substitution into (4), with a moment majorant as proved there, gives an upper certificate for the conditional modulus. One can also use (6) directly, or the propagation rule below. Certificates can be averaged on any partition on which their hypotheses hold; an arbitrary restriction on the middle is not permitted. No certificate is needed to keep a node. To work solely at finite precision, ambiguous or untested splits may always be charged one.

### Residual matching and two-sided bounds

[PROVED — PAPER] Stop paths at $s\ge n$ and use their centers modulo $p^n$, adding masses at coincident leaves. Remove any disjoint collection of certified pieces with total error budget $e$ (sum of their probabilities times their conditional bounds). Call the retained sublaw $\nu$, **without** renormalization. For example, for a chosen $0<\tau\le1$ stop and remove at the first prefix on each path whose available conditional bound is at most $\tau$; then $e\le\tau$. No deletions gives $e=0$.

For integer $k\ge1$ take $k$ independent copies of the retained tree with product weights. Add the center digits low to high with ordinary carries. If $a_{ij}$ is copy $i$'s digit at $j$, start at $c_0=0$ and set
$$
 b_j+pc_{j+1}=c_j+\sum_i a_{ij},\qquad 0\le b_j<p .
$$
In each common lower string $b_0,\ldots,b_{n-2}$ write $m_b$ for the masses in the $p$ possible last digits. Match each bin to the next cyclic bin in a second copy of this array, splitting masses freely. Let $T_{n,k}$ be the unmatched mass, summed over lower strings:
$$
 T_{n,k}=\sum_{\rm lower}\sum_{b\bmod p}(m_b-\min(m_b,m_{b+1})).
 \tag{10}
$$
The score is $I_{n,k}=-(\log T_{n,k})/k$, infinite at zero. This is the least mismatch probability (in mass units) of a coupling with a prescribed last-digit displacement and identical lower sums. Different lower histories interact **before** the minimum is taken. Taking separate minima at every legal run would miss such alignments. For finite arithmetic one can equivalently convolve the center histograms with reduction after every addition. Only the terminal labels of (7) enter (10); the differential labels allow a priori bounds and simplification of this computation.

Put $s_p=\sin(\pi/p)$. The following quantitative test holds:
$$
 \max\{0,(T_{n,k}p^{-n/2})^{1/k}-e\}
 \le B_n\le e+(T_{n,k}/s_p)^{1/k}.
 \tag{11}
$$
The normalization in the lower bound matters: a point mass at $p=2,n=1$ has $T_{1,k}=1$ and modulus one, so putting $2T_{n,k}$ in place of $T_{n,k}$ there would be false. In particular with $k=n$ and no deletions this determines the modulus up to constant factors, and $-\log B_n=I_{n,n}+O_p(1)$ off zeros. A sharper low-copy test uses $r_n=O_{p,E,\beta}(\log(2+n))$. For $k>r_n$ the left side can be replaced by
$$
 \max\{0,(T_{n,k}/C_0)^{1/(k-r_n)}-e\}.
 \tag{12}
$$
Thus $k=2r_n$ suffices for two-sided rate classes, $k/r_n\to\infty$ gives relative logarithmic precision at diverging scores when unpruned, and a power-small deletion budget preserves the equivalence for power decay, stretched upper bounds and Rajchman decay. More precisely for any clock $1\le f(n)\le n$ and $e\le C e^{-\delta n}$, $B_n\le C'e^{-c f(n)}$ for some $C',c>0$ iff $I_{n,2r_n}\ge c'f(n)-O(1)$ for some $c'>0$. Rajchman is equivalent to $I_{n,2r_n}\to\infty$.

Proof. In this paragraph only, let $b_*$ denote the primitive maximum of the sublaw. The removed pieces give $|B_n-b_*|\le e$. Twice (10) is the counting $\ell^1$ norm of the difference of the $k$-fold sum histogram and its translate by $p^{n-1}$. This kills precisely the nonprimitive modes, and multiplies each surviving transform by a factor of magnitude in $[2s_p,2]$. Testing the largest such mode gives the lower inequality below. For the upper bound, if $D$ is this histogram difference then $2T_{n,k}=\|D\|_1\le p^{n/2}\|D\|_2=\|\widehat D\|_2$ for counting norms. The shift multiplier costs at most two, cancelling the factor two on the left. Thus
$$
 s_p b_*^k\le T_{n,k}\le
 \left(\sum_{p\nmid h\bmod p^n}|\widehat\nu(h)|^{2k}\right)^{1/2}
 \le p^{n/2} b_*^k .
$$
For (12) the $2r$ moment over all modes of a sublaw cannot exceed that for the original measure: orthogonality counts equal sums with nonnegative weights. Revised R6-F (M) bounds the latter by $p^L(1+p^L\theta^{\lfloor r/L\rfloor})^n$ with $L=2E$, $\theta=(1-4\beta^2p^{-2L})^{1/2}$. Take $r_n=L\lceil\log((n+1)p^L)/(-\log\theta)\rceil$, and $C_0=(p^L\exp(1))^{1/2}$. Pull out $b_*^{2(k-r_n)}$ before taking the root. This use of (M) is on the **unrestricted** law, not on a possibly singular conditioned tree.

The comparison is via a norm inequality, not an identity renaming a Fourier coefficient. The test uses positive masses, integer carries, and local matching under one fixed shift, including in nonreflection and nonproduct systems. For instance at $p=5,n=1$ a law uniform on $\{0,1\}$ and one uniform on $\{0,2\}$ have identical primitive maxima by permutation but (10) for $k=1$ gives $1/2$ and $1$. The cost of this generality is that the number of bins can be exponential. No bounded-memory necessary-and-sufficient local rule is inferred.

### A propagation rule for long runs

[PROVED — PAPER] The following proof supplies a structural way of avoiding (10) on whole families. We state the calculation with uniformizer $\pi$ ($p$ here, $t$ in C1). A reset followed by a run of $g\ge1$ affine choices is viewed in coordinates in which its scaled derivative, up to a constant unit, is
$$
 F(\pi x),\qquad F\in\mathcal O[[Z]],\quad F(0)\in\mathcal O^\times .
$$
We allow formal series because substitution below is at arguments divisible by $\pi$. Suppose the run maps are $z+\sigma\pi^g x$ with $\sigma=\pm1$ and distinct translation residues modulo $\pi^g$ for distinct words. The same proof works with a **common** admissible $J_g(x)$ replacing $x$ in the run. Assume for two competing pasts that their series $F_1,F_2$ agree modulo $\pi^{g+1}$ up to constant units. This is assured in our applications by a common guard of $g+1$ letters before the reset, or identical older pasts. For $f=\bar F_1$ assume:
* $f'/f$ has a nonzero positive coefficient of index $\le D_*$;
* if opposite orientations occur, $f(Z)/f(-Z)$ also has such a coefficient.

Then the derivative ratio through two distinct run words has
$$
 q\le g+D_*(g+1),\qquad d\le D_* .
 \tag{13}
$$
Indeed put $Z=\pi z_1+\sigma_1\pi^{g+1}J_g(x)$, $\epsilon=\sigma_2/\sigma_1$, $\Delta=\pi(z_2-\epsilon z_1)$. The ratio, ignoring constant units and cancelling $J_g'$, is $F_1(Z)/F_2(\epsilon Z+\Delta)$. For opposite orientations its reduction before the $Z$ substitution is the indicated nonconstant quotient. For equal orientations $1\le v(\Delta)\le g$; choose constant scalings making $F_1\equiv F_2\bmod\pi^{g+1}$. Subtract one and divide by $\Delta$. The reduction is $-f'/f$ by formal differencing, including in positive characteristic. In either case after removal of a constant and at most $g$ powers we have an integral formal series with a surviving positive coefficient at index $\le D_*$. Translation by $\pi z_1$ preserves that coefficient modulo $\pi$, and dilation by $\pi^{g+1}$ makes all indices $>D_*$ strictly smaller than the witness. Unit signs and substitution by an admissible $J_g$ preserve the last maximal positive index: center and scale, then reduce and substitute an affine polynomial of unit slope. This proves (13). No derivative of $f'/f$ is required.

Here is the packing argument used with (13). Suppose the outer interval consists of reset positions and intervening runs, with reset locations and letters fixed under the current reveal. For each run of length $g$ enlarge it to the left to include its reset and $g+1$ preceding letters, clipping at the fixed start (for an initial phase no reset letter is needed). Greedily choose disjoint enlarged intervals in order of decreasing length. The total selected run length is a fixed positive fraction of the total run length: every rejected interval lies in the threefold enlargement of a selected one intersecting it, and each selected enlarged length is at most $4g$. Hide the selected run choices only, fixing the guards. At the last differing selected run the two histories satisfy (13), regardless of earlier disagreements. With outer length $a$, the common word after that run has precision at most $a$ in the width-one applications. Choose
$$
 w=(4D_*+6)a,\qquad a=\lfloor N/(100(D_*+1))\rfloor
 \tag{14}
$$
for available residual exponent $N$ at the fixed start. Then $N-a\ge2w$ and (9) is at least $a$ for $a\ge1$. If the probability of identical selected runs in two conditional draws is $O(e^{-c a})$, (4) with $J=1$ and a sufficiently small moment exponent gives $Ce^{-c'N}$. Bounded cases cost a constant. This is a use of dispersion at the **span** scale when the propagated variation actually supplies linearly many hidden choices. It is different from the count-scale proof of A.

### The three-type system at 17: all separated schedules

[PROVED — PAPER] Put $p=17$, $P(x)=x(x-1)(x-2)(x-3)/(-6)$, $L(x)=P(px)/p$ and $H=L^{-1}$. Write $\phi_r$ for the integral formal inverse of $P$ at $r=0,1,3$ (simple roots), and $b_r(y)=\phi_r(P(py))$. Thus $b_0=py,b_3=3-py$. For the nonlinear branch write $b_1(y)=\Phi(py)$, so $P(\Phi(Z))=P(Z)$, $\Phi(0)=1$. The original ordinary and exceptional lists are $L b_r H$ for $r\in\{0,3\}$ and $\{0,1\}$ respectively, with forward $L(H(x)/p)$. The star first step uses $b_r H$, $r\in\{0,3\}$, and forward $L(x/p)$. These are restricted forwards and direct substitution gives the inverse identities. Telescoping leaves the $b$ code, with output identity at the star start and $L$ at the ordinary start. Choices are independent fair, exceptions are at positions $i\ge2$ with successive distances at least two. Write $m(n)=\#\{i<n:i\text{ exceptional}\}$, not the early defect count. A hit means choosing $b_1$.

A run of ordinary steps uses chart $H$ in the original coordinates. An exceptional step bracketed by $k$ ordinary steps on each side forces a defect in that neighborhood: otherwise overlap uniqueness forces the two charts at that step to be $H$, making $b_1$ affine. All ordinary windows are legal. This proves the comparison needed for isolated exceptions in A; we do not assume this comparison for tightly spaced exceptions.

**Uniform reset estimate.** At the ordinary start, and conditionally immediately after the first hit in the star system with arbitrary earlier affine choices, the remaining exponent $N$ gives modulus at most $Ce^{-cN}$. For the latter assertion take $N=n-j-1$ after a hit at $j<n$; the hit itself has already consumed one digit. Here is the verification, also for any later resets inside this calculation.

If the older normalized past before a hit is $A$, the new scaled derivative in the run coordinate is proportional to
$$
 F(py),\qquad F(Z)=A'(\Phi(Z))\Phi'(Z).
$$
Thus $\bar F=\overline{\Phi'}$ up to constant units; $A$ is restricted, so the substitution is coefficientwise valid by uniform approximation by polynomials. Histories agreeing on the guard of (13) give congruent $F$ to the stated order by (2). At the initial ordinary phase take $F=P'$. For the first star hit the past is affine. In these coordinates all the maps used in (2) are scaled admissibles.

The explicit data are
$$
 \Phi(Z)=1-3Z+10Z^2-60Z^3+460Z^4+O(Z^5),\qquad
 \frac{\Phi''}{\Phi'}=-20/3+(680/9)Z-(25280/27)Z^2+O(Z^3).
$$
The linear coefficient vanishes modulo 17 but the quadratic one does not. For $P''/P'$ the constant and linear coefficients are $-11/3,-67/9$. The nonzero constants in both logarithmic derivatives imply a nonzero linear term for the opposite-orientation quotient (twice the constant). Thus $D_*=2$ works. The quadratic witness matters; using a nonzero reduced linear term for both resets would be false.

In the first $a$ remaining letters of (14), condition on the hit pattern, fixing all exceptional letters there. The runs consist of the intervening affine letters, including forced $b_0$'s, and end just before hits or at the cut. A run of $g$ has slope $\pm p^g$, and all distinct choices have distinct translations modulo $p^g$ by disjointness. At least $\lfloor a/2\rfloor$ letters are ordinary. Every nonempty run starting just after a hit starts with an ordinary letter, and the initial ordinary phase starts at an ordinary letter. Exceptions cannot be consecutive. Hence at least $g/2$ choices are fair in each such run. Packing (13)–(14) leaves $\gg a$ fair choices hidden. Given all other choices, the identical-draw probability is at most $2^{-c a}$, and the future after the interval is independent. The proof of (14) gives the reset estimate uniformly in the pattern. In particular the ordinary start has power decay **for every schedule here**, not just for the lacunary schedules.

**Star survivor and backward records.** At numerator one the no-hit law through $n$ has real part at least $\kappa=\cos(2\pi\,3/16)>0$: its signed centers have representatives of magnitude $\le3(p^n-1)/16$. Its weight is $S_n=2^{-m(n)}$. A first hit at $j<n$ has weight $2^{-m(j+1)}$. The reset estimate therefore gives, with constants independent of the schedule,
$$
 \kappa S_n-R_n\le B_n^{(*)}\le S_n+R_n,\qquad
 R_n=C\sum_{j<n\ {\rm exceptional}}2^{-m(j+1)}e^{-c(n-j-1)}.
 \tag{15}
$$
At all numerators the earlier-hit pieces are bounded individually; the lower bound only needs one numerator. This is a chart deletion in (11): for instance discarding just first hits before $\lfloor n/2\rfloor$ costs $O(e^{-cn/2})$ up to fixed rounding factors. The retained paths can still hit later.

Two useful upper bounds follow:
$$
 B_n^{(*)}\le C'e^{-c'm(n)},\qquad
 B_n^{(*)}\le 2^{-m(l)}+Ce^{-c(n-l)}\quad(0\le l\le n).
 \tag{16}
$$
For the second partition at $l$, using the total weight of all first hits before $l$ at most one. For the first take $l=n-\lfloor m(n)/2\rfloor$, so $m(l)\ge m(n)/2$.

Fix $\eta>0$ small and call $n$ a record when $m(n)-\eta n$ is minimal through $n$, including time zero. Then $m(n)-m(j)\le\eta(n-j)$ for all $j\le n$. Every $j$ in (15) has $n-j\ge1/\eta$. Consequently
$$
 R_n/S_n\le C e^c\sum_{h\ge1/\eta}\exp(-(c-\eta\log2)h)\le\kappa/2
$$
by fixing $\eta$ sufficiently small. Thus on records $B_n^{(*)}\asymp 2^{-m(n)}$. For any $n$ a minimizing record $l\le n$ satisfies $n-l\le m(n)/\eta$. This proves:
* Rajchman holds exactly for infinitely many exceptions. Power holds exactly for $\liminf m(n)/n>0$.
* For any nondecreasing $1\le f(n)\le n$ with $f(n)\le C_f f(\lfloor n/2\rfloor)$ eventually, $B_n^{(*)}\le C'e^{-c'f(n)}$ for some positive constants iff $m(n)\ge c'' f(n)-O(1)$. Necessity follows either from $m(n)\ge\eta n/2$ or a record $l\ge n/2$ and its lower bound. Sufficiency is (16).
* If $f(n)\to\infty$, $f(n)=o(n)$ is nondecreasing and $f(\lfloor(1-\epsilon)n\rfloor)/f(n)$ has lower limit tending to one as $\epsilon\downarrow0$, then
$$
 \liminf_n\frac{-\log B_n^{(*)}}{f(n)}
 =(\log 2)\liminf_n\frac{m(n)}{f(n)} .
 \tag{17}
$$
For the lower bound on the left use (16) at $l=\lfloor(1-\epsilon)n\rfloor$, then let $\epsilon$ decrease. If the right side is finite, take a realizing subsequence; $m(n)=o(n)$ there, so the minimizing records have $l/n\to1$, $f(l)/f(n)\to1$ and $m(l)\le m(n)$. Their lower modulus bound proves the reverse. Infinity is already covered.

For example, at $i_j=(j+1)^2$ the lower logarithmic exponent on the $\sqrt n$ scale is $\log 2$, even though discarding an absolute error at just the last gap would require comparing unknown exponential constants. At $i_j=2^{j+j_0}$ the exponent on the $\log n$ scale is one. The ordinary start instead has power throughout. Formula (17) is a lower-exponent identity, not a pointwise equivalence at nonrecords.

**Markov form of the same criterion.** The survival cost, rather than fair entropy per hit, is intrinsic. Allow the original positive time-dependent Markov laws and set
$$
 S_l=\Pr(\text{no hit before }l),\qquad A_l=-\log S_l .
$$
It is computable by multiplying the original stochastic matrices with the hit column zeroed at exceptions, retaining total mass. At each exception the increment lies in $[-\log(1-\beta),-\log\beta]$, and elsewhere it is zero. To see the reset estimate in this case pack runs only in the first $a-1$ letters of (14), and fix the last letter too. The case $a\le1$ has bounded $N$ and is absorbed into $C$. Expose the exceptional choices in the packed region and all nonselected choices, using the same deterministic packing from the hit pattern. The hidden ordinary stretches are bridges, including possibly an initial stretch with the given first law. They have the same exponential identical-draw bound by the sequential estimate in A. The extra buffer is part of the common word in (9). Thus (15) holds with $S_n$ as just defined and $2^{-m(j+1)}$ replaced by the exact first-hit weight $S_j-S_{j+1}$. The second inequality of (16) holds with $S_l$, and the first with adjusted constants. At minimizing records of $A_l-\eta l$ the relative error is now bounded by
$$
 C e^c\sum_{h\ge-\log(1-\beta)/\eta}e^{-(c-\eta)h}
$$
because $(S_j-S_{j+1})/S_n\le\exp(A_n-A_j)$. This again makes the lower projection positive. The doubling-clock conclusions are unchanged, and (17) holds with right side $\liminf A_n/f(n)$. This gives a scalar, frequency-free description for these schedules even under nonproduct laws.

### Aperiodic legal switching

[PROVED — PAPER] At 17 put $L_a(z)=z+pz^2/a$, $H_a=L_a^{-1}$ for $a=1,2$. Use $a_i=1+(\text{binary digit sum of }i\bmod 2)$, or any sequence of these values. The digit-parity sequence is not eventually periodic: for a proposed period $d$ compare $2^j-d$ and $2^j$ for arbitrarily large $j$; the first digit sum is $j$ minus the digit sum of $d-1$ and alternates in parity. Take maps $L_{a_i} A H_{a_{i+1}}$ with $A(y)=py$ or $-a_{i+1}-py$ and forward $L_{a_{i+1}}(H_{a_i}(x)/p)$. Reflection in the quadratic verifies inversion. In the second version remove $L_{a_0}$ and the corresponding $H_{a_0}$ from the first step. Every window is legal in both versions. With fair choices:
* In the first version the entering phase is $L_{a_0}$; (8) starts with $q(D')=1,d(D')=1$. Already one affine run of length $a=\lfloor n/8\rfloor$ supplies power. Group by its sign without renormalizing, or condition on the sign (fair for $a\ge1$). Distinct translations $z$ modulo $p^a$ remain distinct under $D'(z)=1+2pz/a_0$ modulo $p^{a+1}$. For fixed middle $V$, the argument is $z\pm p^aV(0)$, the extra term invisible in $D'$ at this precision. Thus the collision is at most $2^{1-a}$ with $w=a+1$ in (4). The matching score grows at least linearly by (12) and its proof.
* In the second version (8) stays exactly affine. Signed translations have absolute representatives $\le 2(p^n-1)/16$. The no-wrap projection gives $B_n\ge\cos(2\pi\,2/16)>0$ and (11) gives a bounded matching score with no deletions. This is arithmetic alignment, not a conclusion from legality alone.

[OPEN] The residual test does not give a fixed-size local formula for general Markov resonances. In particular the error estimate in (15) need not yield a positive lower bound at an arbitrary crowded terminal cluster. The universal two-sided test there is (10)–(12), not the count alone.

## C1. Positive characteristic: differential separation and additive exceptions

### Statements and the digit condition

[PROVED — PAPER] Let $K=\mathbb F_q((t))$, $\mathcal O=\mathbb F_q[[t]]$, $q=p^f$, $v(t)=1$. Here $q$ without an argument denotes residue size; in ratio estimates $q(R)$ or a bound on the ratio's $q$ still denotes coefficient order. Use the same finite-alphabet, output and positive Markov assumptions with $t$ in place of $p$, **width one**, and require that at each type the selected root residues affinely span $\mathbb F_q$ over $\mathbb F_p$. For $q=p$ two distinct roots suffice. Take the supremum over all additive characters trivial on $t^n\mathcal O$ but not $t^{n-1}\mathcal O$. For estimates one may fix any such character and multiply its argument by units: all characters modulo $t^n$ are obtained by multiplication by residues, since every nonzero ideal there contains the last layer, giving injectivity and then bijectivity by counting.

Use the following types:
* **T:** $G(x)/t$, $G\in\mathcal O[x]$, $\deg G=\deg\bar G=d\ge2$, $p\nmid d$, with the selected simple residue roots. Here “tame” refers to the degree at infinity, not a claim about all finite ramification.
* **W:** $(x^q-x)/t$, selecting residues as above. This type is separable but wild at infinity.

Simple roots lift by successive digits; formal inversion at a lift gives $w(y)=\phi(ty)$ with $G(\phi(Z))=Z$, $\phi\in\mathcal O[[Z]]$ of unit linear coefficient. Thus all are scaled admissibles. The mixed-alphabet assertion is
$$
 \boxed{B_n\le C e^{-c(n-i-1)_+}\quad\text{if position }i\text{ is T}.}
 \tag{18}
$$
The constants are uniform in the schedule, law and admissible output, with the finite alphabet and positivity floor fixed. In particular take the **first** T. No hypothesis on $\bar G''$ is imposed. For an all-W schedule there are fixed uniformly positive independent laws and the identity output with a uniform positive lower bound on every shell, even using all residues. Thus occurrence of T is necessary and sufficient for power decay **for all admissible outputs and all uniformly positive laws**, with constants allowed to depend on the floor and onset. This is not necessity for each prescribed law or for a floor forcing every digit to be uniform on the whole field.

Here the R6 extension-field moment argument cannot be imported by treating $\mathcal O$ as a finite-rank $\mathbb Z_p$ lattice. Conditional on each individual lower string the next digit has residues forming an affine spanning set, after a common translation and nonzero residue scaling by the normalized chart. Width one and disjointness identify the past. Every nontrivial one-digit character separates two of these choices, hence has modulus at most a common $\theta<1$ by positivity and the finite field. Orthogonality digit by digit gives
$$
 \mathcal M_r(w)\le (1+(q-1)\theta^{2r})^w .
$$
There are no additive carries in the coefficient basis. The split (4) uses $t$ and $j=0$, with frequency multiplicity one, and needs only integral Taylor **coefficients**, not division by factorials. The proof of (6) therefore applies verbatim to any fixed length of windows where for every normalized history two scaled derivatives have nonconstant ratio. Compactness and (3) suffice even if the ratio is a series in $x^p$.

### Short gaps: descend through a translation group before going to infinity

[PROVED — PAPER] Write $A(x)=(x^q-x)/t$ and
$$
 L(x)=-\sum_{j\ge0}(t x)^{q^j}.
$$
Then $L(x)^q-L(x)=tx$, $L$ is $\mathbb F_q$-linear, and the W branches are $a+L(x)$ with residue representatives $a\in\mathbb F_q$. Their derivative is $-t$. A run of $g$ has maps $z+L^{\circ g}(x)=z+t^g J_g(x)$ with common admissible $J_g$. Distinct choices give distinct centers modulo $t^g$.

We claim **every** string T, W repeated $g$ times, T has differential separation for every $g\ge0$ and every normalized admissible $H$. Uniformity of the finite-cover constants will be needed only for bounded $g$. Take polynomials $G_0,G_1$ at the two T steps, of degrees $d_0,d_1$. Suppose all the scaled word derivatives have constant ratios. Fix a first inverse $w_b=\phi_b(t x)$ at a selected residue $b$ of $G_0$, and write
$$
 g_b(x)=H'(w_b(x))w_b'(x)/t=F_b(t x),
 \quad F_b(Z)=H'(\phi_b(Z))\phi_b'(Z)\in\mathcal O[[Z]].
$$
Here $F_b(0)$ is a unit and $\bar F_b=\bar\phi_b'$. This reduction is nonconstant because $\deg\bar G_0'=d_0-1>0$ and $\bar\phi_b$ is an inverse germ.

Compare the prefixes through W by appending the same last T inverse, cancelling its derivative and using identity. Since the W word derivatives are identical, $g_b$ under translation by any difference of W centers is proportional to itself on a ball, hence on the disk. Iterating $p$ times makes the proportionality constant one (there is no nontrivial $p$th root of unity). These differences generate the entire kernel $\Lambda$ of $A^{\circ g}$: varying position $j$ generates $L^{\circ j}(\mathbb F_q)$ by the span assumption, and the resulting $g$ lines are independent by their distinct valuations $j=0,\ldots,g-1$. They lie in the kernel by $A L=x$ and $A(\mathbb F_q)=0$. This gives $Q=q^g$ elements, the degree bound.

Put $S=1+q+\cdots+q^{g-1}$ (zero for $g=0$), $e=S+Q$ and
$$
 B(Z)=t^e A^{\circ g}(Z/t).
$$
This is monic integral, additive, and reduces to $Z^Q$: $t^S A^{\circ g}$ is integral monic by induction, and the extra rescaling kills all lower terms on reduction. Every integral formal series in $Z$ has a unique expression
$\sum_{r=0}^{Q-1} Z^r h_r(B(Z))$ with $h_r\in\mathcal O[[Z]]$. Modulo $t$ this just sorts powers by residue modulo $Q$; lift the error recursively in $t$, and use the same reduction for uniqueness. For $F_b$ translation invariance under $t\Lambda$ is a formal identity: substitute $Z=tx$ and use injectivity, since translations by $t\Lambda$ converge coefficientwise. The polynomial in $X$ given by $\sum_r X^r h_r(B(Z))-F_b(Z)$ vanishes at all $Q$ distinct $X=Z+t\lambda$, $\lambda\in\Lambda$, over the fraction field of $\mathcal O[[Z]]$. It has degree $<Q$, so $F_b=h_b(B)$ for some integral formal $h_b$. In particular
$$
 \bar\phi_b'(Z)=\bar h_b(Z^Q),\qquad
 g_b(z+L^{\circ g}(x))=h_b(t^e x).
$$
The case $g=0$ is the identity descent.

Choose two distinct selected roots $\alpha,\gamma$ of $\bar G_1$. Write $h_b=\sum_{j\ge0}a_j Z^j$. Comparing the two last inverses with a common W word, using $w'(z)=t/G_1'(w(z))$, gives on their paired balls for a constant unit $c_b$
$$
 h_b(t^e y)G_1'(x)=c_b\,h_b(t^e x)G_1'(y),\qquad G_1(y)=G_1(x).
 \tag{19}
$$
The same branch of the correspondence is used for every $b$.

We give details of the continuation and pole comparison, since ordinary integration of (19) is unavailable. Work over $k=\overline{\mathbb F}_q$. Let $y_0$ be the germ through $(\alpha,\gamma)$ of $\bar G_1(y_0)=\bar G_1(x)$, and use the function field $K_1=k(x,y_0)$ inside $k((x-\alpha))$. The germ is defined recursively by the unit derivative at $\gamma$. Lift $y_0$ to $Y=\sum_{l\ge0}t^l y_l$ in $K_1[[t]]$ solving $G_1(Y)=G_1(x)$ by the same recursion; its coefficients are regular at that germ. Equation (19) holds coefficientwise in this field. Indeed the lift in $k[[x-\alpha]][[t]]$ is unique since the derivative has invertible constant there. On the actual small ball it agrees with the paired second inverse, by uniqueness in the residue class. Substituting $x=\alpha+t u$ gives a zero restricted series by identity. The substitution on the double formal ring is injective (each coefficient of $(x-\alpha)^j$ is multiplied by $t^j$), so the formal identity follows, and the germ embedding is injective.

At infinity the equation for $y_0/x$ has $d_1$ distinct constant roots $\zeta^{d_1}=1$ in $k$, each lifting in $k[[1/x]]$ by the simple-root recursion. Thus the minimal polynomial for $y_0$ has an embedding at infinity with
$$
 y_0=\zeta x+O(1),\quad \zeta\ne1 .
$$
Indeed the branch with leading ratio one is exactly $x$ and is not on this irreducible factor. Fix one such embedding, independently of $b$. Each $y_l$ has pole order at most one there: at order $t^l$ the known error terms have pole order at most $d_1$ by induction and the full-degree hypothesis, and $\bar G_1'(y_0)$ has pole order $d_1-1$. Hence every coefficient of $G_1'(Y)$ has pole order at most $d_1-1$.

Compare the coefficient of $x^{j+d_1-1}$ in the $t^{ej}$ term of (19). Only $\bar a_j$ can contribute from $h_b$, since every lower index has strictly smaller possible pole order. After removing the common leading derivative coefficient we get
$$
 \bar a_j\zeta^j=\bar c_b\,\bar a_j\zeta^{d_1-1}.
$$
At $j=0$ this fixes the scalar; for all $j$ we obtain $\bar h_b(\zeta Z)=\bar h_b(Z)$. Let $\xi^Q=\zeta$ in $k$, so $\xi\ne1$. Descent gives
$$
 \bar\phi_b'(\xi Z)=\bar\phi_b'(Z) \quad\text{for every selected }b .
 \tag{20}
$$

Here is the other place where tameness matters. Put $P=\bar G_0$ and $y=\bar\phi_b(\xi P(x))$ as a germ at $b$. It satisfies $P(y)=\xi P(x)$ and $dy/dx=\xi$ by (20). Differentiating gives $P'(y)\xi=\xi P'(x)$, hence $P'(y)=P'(x)$ in $k(x,y)$, an identity preserved under conjugation over $k(x)$. It is **not** generally legitimate to conclude affine linearity from the derivative alone. But $y-\xi x$ is integral over $k[x]$ by the polynomial equation with constant leading coefficient. Every conjugate has at most a simple pole at infinity by the same simple-root expansion, now with leading ratios $\omega^{d_0}=\xi$. All conjugates have derivative zero after subtracting $\xi x$: implicit differentiation is unique in this separable extension and commutes with each embedding. A Laurent series with derivative zero only has exponents divisible by $p$; in particular it cannot have a simple pole. Thus all these conjugates are bounded at infinity. The coefficients of their monic minimal polynomial are rational functions integral over $k[x]$, hence polynomials (a reduced denominator must divide a power of its coprime numerator), and bounded at infinity, hence constants. Since $k$ is algebraically closed, $y-\xi x$ is constant. Evaluation at $b$ now yields
$$
 P(\xi x+(1-\xi)b)=\xi P(x).
$$
Two distinct $b$'s give a nonzero translation preserving $P$. This is impossible already in the coefficient of $x^{d_0-1}$ since $p\nmid d_0$. This proves the claimed differential separation, with no restriction on the finite gap length.

For instance over $\mathbb F_p$ for odd $p$ take $G=x^{p+1}-2x^p+x$, roots $0,1$ with derivatives $1,2$. Here $G''=0$ identically. From the identity output every inverse word has vanishing second derivative by implicit differentiation and composition, and every derivative ratio has zero derivative. In the all-T case the length-two result, (3) and (6) nevertheless give power decay. This is why we used divided differences of the ratio itself rather than shrinking to a cylinder with nonzero first derivative.

### Long gaps: avoiding cancellation at finitely many digit positions

[PROVED — PAPER] The short-gap argument alone gives no uniform estimate as $g$ grows. For $\bar G''\ne0$, (13) already applies to the preceding T reset, since
$$
 (\bar\phi_b')'/\bar\phi_b'=-\bar G''(\bar\phi_b)/\bar G'(\bar\phi_b)^2
$$
is nonconstant by degrees. Here is a substitute even if this expression vanishes identically. It uses a formal translation difference rather than a first jet.

At the reset $F=F_b$ has nonconstant reduction $f=\bar\phi_b'$ with $f(0)\ne0$. Some mixed coefficient $[Z^j Y^h]$, $j,h\ge1$, survives in
$$
 E_F(Z,Y)=F(Z+Y)F(0)-F(Y)F(Z).
 \tag{21}
$$
Indeed both pure parts vanish. If the reduction were zero, $f/f(0)$ would take addition to multiplication. Substitute successively $Y=Z,2Z,\ldots,(p-1)Z$ to get $(f(Z)/f(0))^p=1$, impossible in a domain. Choose $D\ge1$ bounding both witness indices for the finite list of types and roots. This witness persists for every translate of $F$ by $t\mathcal O$.

Consider a W run of length $g$ just after this reset. Reserve a common guard of $Dg+1$ letters before the reset, or all available earlier letters back to a fixed past if shorter. By (2) the competing reset series $F_1,F_2$ agree up to constant units modulo $t^{Dg+1}$ with a template chosen from the fixed guard and reset alone. Indeed apply (2) to the normalized inputs of the reset, differentiate and substitute $\phi_b$; if clipped the entire earlier input is fixed. Pin the first $\lfloor g/2\rfloor$ W choices and let $z_0$ be their center. Translate the template by $t z_0$, calling the result $F$ again. Use the same translation on $F_1,F_2$ and choose the constant scalings just specified.

Choose the witness $j,h$ in (21) and write $[Z^j]E_F=\sum_{i\ge1} c_iY^i$, so $v(c_h)=0$. For positive integer $d$ consider the minimum of $v(c_i)+i d$ for $1\le i\le h$, ignoring zeros. Mark as bad every $d$ giving a tie for the minimum. There are at most $D^2$ bad values since different slopes tie at most once per pair. Pin also the W letter at position $d-1$ within the run (zero based) for each bad $d\le g$. These positions are determined before looking at the still hidden choices. For all other $d\le g$ and every $\Delta$ of valuation $d$,
$$
 v([Z^j]E_F(Z,\Delta))\le hd\le Dg.
 \tag{22}
$$
Terms with $i>h$ are strictly higher and the minimizing term is unique.

For distinct surviving W words let $z_1,z_2$ be their full centers. Then $\Delta=t(z_2-z_1)$ has valuation one plus the first differing index by width one and disjointness. It is a good $d$. Put $R(Z)=F_2(Z+\Delta)/F_1(Z)$. After centering, its numerator on the denominator $F_1(Z)F_1(0)$ agrees with (21) at $Y=\Delta$ modulo $t^{Dg+1}$. Since the denominator is integral with unit constant, (22) implies **some** positive coefficient through index $j$ of $R$ has order at most $Dg$. This need not be its first coefficient.

In the actual ratio the argument is $Z=B_0+t^{g+1}J_g(x)$, $B_0=t(z_1-z_0)$ with $v(B_0)\ge g/2$. The common W derivative cancels. Translation by $B_0$ leaves a positive witness of order $\le Dg$ through index $j+2D$: otherwise translating back, all contributions to any positive index $\le j$ from above $j+2D$ have order $>Dg$ by the factor $B_0^{\,2D+1}$, a contradiction. After dilation all indices above $4D$ are strictly smaller in norm than this witness. As in (13), substitution by $J_g$ preserves the centered order and last maximal index. We have proved for the derivative ratio through the run
$$
 q\le Dg+3D(g+1),\qquad d(R_{\rm run})\le4D .
 \tag{23}
$$
Reciprocation is harmless since the ratio on the disk reduces to a constant unit. The common half-run avoids any assumption that a large coefficient at a moving center remains large at the origin.

### Completion of (18)

[PROVED — PAPER] Condition through the T at $i$, $N=n-i-1>0$. Use $D_*=4D$ in (14), treating bounded $a$ by a constant. In the first $a-1$ remaining letters, distinguish maximal W runs of length $g\ge G_*=4D^2+4$. Each starts just after a T, possibly the fixed one.

If these long runs cover at least $(a-1)/4$ letters, apply the packing argument with guards $Dg+1$ instead of $g+1$. Each enlarged interval has length at most $(D+3)g$, still a fixed multiple. Pin all letters outside selected runs through $a$, including the last buffer. Pin the half-runs and bad positions as just described. At least $g-\lfloor g/2\rfloor-D^2\ge g/4$ letters per selected run remain hidden. The bad positions were determined from already exposed data, not from these letters. The free stretches are Markov bridges, so the probability of any specified joint hidden string is at most $(1-\beta^2)^{\#\text{hidden}}$. This bounds the identical-draw probability as well. At the last differing run (23) gives $q\le4D(a+1)$, $d\le4D$. With (14) the depth (9) after a common word of precision $\le a$ is at least $a$. Apply (4) exactly as in the packing argument.

Otherwise the number $r$ of T letters there is $\gg a$ for large $a$: outside long runs there are at most $r+(r+1)(G_*-1)$ positions. The number of long runs is at most $(a-1)/(4G_*)$, whereas $r\ge 3(a-1)/(4G_*)-1$. Thus $\gg a$ consecutive pairs of T letters in their ordered list have fewer than $G_*$ W letters between them. Discarding the single boundary pair $(i,t_1)$ leaves at least $\frac{a-1}{2G_*}-2$ short-gap T-pairs strictly inside the residual interval $[i+1,i+a-1]$. The short-gap proof supplies the differential obstruction on each such string. Pigeonhole one fixed length, then apply (6) in the residual interval with its positive-characteristic moment bound. There are only finitely many lengths here and the subinterval lies before $N/8$. This proves (18) uniformly in the conditioned past. It uses neither separability of the **ratios** nor a deterministic bound on the total number of wild steps.

**All-W obstruction and boundary.** For all W the code is $\sum_{i\ge0} L^{\circ i}(a_i)$ with $a_i\in\mathbb F_q$. The vectors $L^{\circ i}(1)$ for $0\le i<n$ form a triangular $\mathbb F_q$ basis modulo $t^n$ with diagonal $(-1)^i$. The character taking a nontrivial one-digit character on the last coordinate is primitive. With independent identical digits of law $(1-\delta)\operatorname{Unif}(\mathbb F_q)+\delta\delta_0$, $0<\delta<1$, its modulus is $\delta$ at every $n$. In fact the maximum equals $\delta$ by the product in these coordinates. At $\delta=0$ the law is Haar at every depth. For any prescribed floor $\beta<1/q$ the biased full list is allowed for sufficiently small $\delta$. On any proper list, some nontrivial digit character has nonzero mean even for the uniform law by finite inversion. For varying lists use that law on proper lists and the biased law on full ones; finiteness gives a common positive lower bound by choosing the last-coordinate character separately at each depth. Thus the dichotomy here concerns the uniform guarantee, not decay failure of every all-W law.

The obstruction is separable. A purely inseparable forward series with derivative identically zero cannot have the required analytic right inverse, by the chain rule; the Frobenius map itself also multiplies valuations of differences by $p$ rather than adding a fixed width. It would be outside this coding model. Already $x^q-x$ has a whole group of translations, invalidating injection of symmetries by slope. Finite fibers still imply finiteness of the affine stabilizer on one disk; it is the characteristic-zero **bound and translation argument** that fail. Even on larger disks one cannot use $p^j a\to0$ as a sequence of distinct periods. The proof above replaces these steps by a pole-order comparison and an additive digit test.

[OPEN] This does not treat arbitrary wild polynomials, unequal widths in positive characteristic, or general deficient digit spans. In particular there is no claim of flattening from two distinct digits alone in a nonprime residue field.

## Verification record

[EXACT COMPUTATION] From the project root, `python3 -B theory-exploration/round7/r7-F/verify_r7_f.py` exited 0 with assertions enabled. The verifier uses only standard-library integer and rational arithmetic. The following are finite checks, not evidence of a numerical decay exponent.

* **Disintegration.** On two unequal-width inverse balls of $x(x-1)(x-4)/27$ over $\mathbb Q_3$, the direct conditional collision and the reweighted pinned calculation agree at $4430103509/5908203125$, including $17794584/5908203125$ off the diagonal. There were 4,608 reveals, 18,432 paired interval paths and 1,152 pin classes. This probes the coupled bridge identity with two movable slots, not the existence of analytic guards at every defect.
* **Arithmetic and propagation.** Forty ternary cyclic carry and primitive-energy cases include sublaws. Forty-five binary tests check the normalization of (11) directly. The two reset models at 17 gave 651 run pairs each through length five. Their last maximal indices in this sample were all one; the index-two bound uses the separate exact series calculation. The verifier checks 5,461 short packing patterns, 377 record tests with a model exponential kernel, 512 aperiodic centers and 34 Markov survival recursions against direct path enumeration. No numerical value of the reset decay constant is assumed.
* **Positive characteristic.** For the two ternary T polynomials $x^2-x$ and $x^4-2x^3+x$, the four consecutive-type comparisons have first reported $(q,d)$ witnesses $(2,1),(2,1),(6,3),(6,3)$. With one and two W steps inserted the zero-second-derivative first type gives $(9,3)$ and $(12,3)$ respectively. There are 39 translation-kernel and descent checks through three W levels and 3,630 transported quadratic-reset comparisons. The wild depth-five last-coordinate functional is $(0,0,2,0,1)$, with modulus $1/4$ for weights $(2,1,1)/4$. A synthetic characteristic-three template in (21) forces a real cancellation at valuation nine; the 15 retained moved-center checks pass.
* **Precision correction.** The first expanded gap test exited 1 at `assert any(witnesses)` with truncation modulo $t^{16}$. Four levels use four orders in normalizing the derivative, leaving only orders below 12. A diagnostic at precision 32 found the order-12 witness. The final test uses precision 24 and asserts the full eight-entry list of gap witnesses, rather than omitting an inconclusive case.

## `xhigh` / Next-Step Recommendation

[PROVED — PAPER] Send (1), the reset/record result (15)–(17), and (18) for independent verification before further extensions. The count loss in revised R6-F is not needed. The main points to challenge are the conditional law **after** the second disintegration and the two distinct uses of the tame leading degree in C1.

[OPEN] For further research prioritize a structural substitute for residual matching (10) on general single-disk schedules. In particular, determine when the mass of histories which evade all bounded-cost transported splits already gives a lower bound at backward records, without the signed-digit projection of the 17-adic example. The current matching test is two-sided but does not answer this compression question.

## Mechanism Classification

[PROVED — PAPER] Classification is relative to the four inputs, not a literature priority statement.

* **Genuinely new self-developed mechanisms in this comparison:** unfreezing the common continuation in the squared bridge law while keeping the small width-group cost; guarding whole affine runs in proportion to their lengths and propagating a translation witness, then comparing first-hit errors at backward records; in C1, translation-kernel descent followed by a tame pole comparison, and removing tied displacement valuations after fixing a half-run.
* **Natural applications of existing theory:** orthogonality, conditional digit moments, divided differences, interpolation, elementary matching by overlap of positive histograms, Parseval and convolution powers, formal inversion at simple roots and separable implicit differentiation. The logarithmic number of copies in (12) uses revised R6-F (M). No new general spectral theorem is claimed.
* **Reorganization or reuse:** normalized history compactness, the finite chart language and gluing, the revised R6-F and R6-RT-FA buffered interfaces and unnormalized precision groups, the three-type and aperiodic alphabets, and the affine-coordinate recursion. The new step in A is not the bridge repair itself.

## Handoff Candidates

- [ ] [PROVED — PAPER] Equations (3)–(6): reconstruct the coupled measure with varying endpoints, total precisions and stopping times. Verify the random-letter density after fixing the last differing slot.
- [ ] [PROVED — PAPER] Equations (7)–(12): check both directions of the shift-matching test, especially the mass convention for deleted histories and the use of the unrestricted moment.
- [ ] [PROVED — PAPER] Equations (13)–(17): check the translated jet at 17, the common guard when clipped, the first-hit kernel under Markov conditioning and the minimizing-record argument.
- [ ] [PROVED — PAPER] Equations (18)–(20): check the integral formal quotient by the translation kernel, continuation of the paired germ, the pole bound at each lifting order and the simple-pole exclusion for all conjugates.
- [ ] [PROVED — PAPER] Equations (21)–(23): verify the order of the pinning operations, stability under the two center translations, and the long-versus-short run exhaustion.
- [ ] [EXACT COMPUTATION] Reproduce the verifier independently, including the off-diagonal collision and the order-12 witness. Do not infer compactness, uniformity or decay from finite enumeration.


## Post-Audit Revision Log (R7-RT-F)

- **A3.** Absorbed zero-slot intervals into (6) and specified the pinned initial factor at $i_0=0$.
- **B5.** Excluded bounded $a\le1$ from reset packing by enlarging $C$.
- **C1.2.** Made the conjugate identity $P'(y)=P'(x)$ explicit.
- **C1.4.** Counted interior short-gap pairs after removing the boundary pair.
