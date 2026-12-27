<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# R6-F | Defective windows, moving charts and additive rank

[PROVED — PAPER] **Main conclusion.** For a finite alphabet of single-disk forward series over $\mathbb Q_p$, exact chart compatibility is a finite-window constraint on the types. Infinitely many violations imply Rajchman decay, even uniformly in the admissible output. Positive lower density gives power decay. No universal rate tending to zero in the conductor alone is possible in the infinite-violation assertion. With finitely many violations, all possible obstructions reduce to finitely many **affine** tails, without a cancellation loophole between tails. A fixed three-type example has power, stretched exponential, polynomial in the conductor exponent, arbitrarily slow Rajchman, and nondecaying schedules. Here and below "power" means power of the conductor, not of its exponent.

[PROVED — PAPER] Two further conclusions are a necessary and sufficient additive-rank condition for uniform output decay for rational systems over finite extensions, and an explicit guard bound in terms of prime, degree and width for bounded-degree simple-root polynomials, with a separate small-jet estimate useful at small primes. The proofs concern prescribed laws. Novelty comparisons are internal, not claims of priority. Labels scope the following argument until changed; no machine proof is asserted.

## Common setup and antecedents

[PROVED — PAPER] Initially use $v=v_p$, $v(0)=\infty$. Restricted series have coefficients tending to zero; norm means Gauss norm and order means minimum coefficient valuation. Brackets remove the constant. Admissible means integral with formal reduction affine of unit slope. A normalized chart is admissible with value zero and derivative one at zero. Normalize by $N(F)=[F]/F'(0)$ when this gives such a chart. Integral substitutions, differentiation and divided differences have norm at most one as operations on the outer series (expand monomials). Admissibles have admissible inverses by successive substitution of the nonlinear remainder of norm at most $1/p$ after removing the affine part. They preserve distances and act isometrically by substitution. A nonzero restricted series has isolated zeros by translation and the first nonzero Taylor coefficient, hence finitely many on the compact disk.

Unless specified otherwise fix a finite alphabet. Take at least two disjoint branches $w=c+p^e U$ per type with $U$ admissible, $1\le e\le E$, deterministic type schedule and arbitrary time-inhomogeneous Markov transitions and first probabilities bounded below by $\beta>0$. Words act outermost first. Use $t(W)=\sum e$, $\Lambda_W=W'/p^{t(W)}$, $H_W=N(W)$; the empty word is the identity. Each word has the same scaled form by Taylor expansion; its image is a whole depth-$t$ ball. The suffix point $X_i$ is the unique limit of its nested balls. Any depth-$a$ ball fixes at least $\lfloor a/E\rfloor$ letters, so has mass at most $(1-\beta)^{\lfloor a/E\rfloor}$, also conditionally from a given past, after an isometry, and for stopped centers at enough precision. Put
$$
 B_n(Z)=\max_{p\nmid h}|\mathbb E e_{p^n}(hZ)|,\qquad
 e_{p^n}(x)=\exp(2\pi i(x\bmod p^n)/p^n).
$$
Rajchman means $B_n\to0$. Uniform estimates at a shell include numerators varying with $n$.

For an older word $A$, also with an arbitrary admissible output on its outside,
$$
 \|N(AW)-H_W\|\le p^{-t(W)}.
$$
In the normalized outer Taylor expansion each higher term retains at least one contraction. Thus the closure $\mathcal H$ of unadorned histories is compact by extracting fixed inner suffixes. These facts, guarded ratios, and the basic split are from R4-F §§1–5 and R5-F A–B. In particular R5-F (6) already characterizes failure of alphabet-wide separation, and R5-F already proves nonlinear images of affine codes decay for fixed non-affine phases. We use the cautions of R5-redteam §4: prescribed guards, unnormalized restrictions, common endpoints in hidden strings, and averaging over rather than fixing random gap losses.

## A. A finite language and a quantitative alternative

[PROVED — PAPER] Number positions from zero. Here each type's branches invert one nonconstant restricted series $f$ over the disk. Its coefficients need not be integral. No common analytic continuation of arbitrary compositions is assumed. Set $w_p=p-1$ for odd $p$, $w_2=2$, choose $2^k>w_p$, and set $b=k+1$. A block is legal if normalized charts exist at its boundaries satisfying
$$
 C_i w=a_{i,w}+d_{i,w} C_{i+1}
$$
for all branches (juxtaposition of maps denotes composition). Equivalently all $N(C_0 W)$ at the end agree for some normalized $C_0$. Indeed constant derivative ratios descend by appending a common continuation, cancelling its derivative and using identity on its image; integrate in characteristic zero. Call an illegal length-$b$ start a **defect**. This definition uses only the type string, not a Fourier transform, law or sampled history.

**Rigidity of the entrance.** At a legal step widths are equal. Otherwise a strict affine contraction between two chart images preserves $f C_i^{-1}$ first on one ball then on the disk, impossible by iteration. At equal width the maps between these images belong to a finite affine symmetry group: the images of two points have finite choices by finite fibers, and slopes inject since translations are torsion free. Unit torsion has size at most $w_p$ by reduction modulo $p$ or modulo 4 at 2 and binomial expansion. Thus step slopes differ by torsion and so do products at any common length.

There is **at most one** initial normalized chart for any legal length $\ge k$. Indeed for two presentations put $F=\widetilde C_0 C_0^{-1}$. From a reference word to each other word there are affine maps $A_j,\widetilde A_j$ between its images in the respective coordinates. On the reference ball and hence everywhere
$$
 F A_j=\widetilde A_j F.
$$
There are more than $w_p$ distinct $A_j$ with torsion slopes. Two have the same slope, so for some nonzero translation $a$ one has $F(x+a)=u F(x)+c$ with $u$ torsion. Iterating through its order gives a nonzero period of $F'$. Multiplying that period by successive powers of $p$ shows $F''=0$, and normalization gives identity. All later charts are then forced by normalization along one word. In particular legal $b$-windows glue along their $k$-overlaps, and only finitely many charts occur on such runs. Infinite legal tails are precisely tails with no defects. This is a finite list of analytic tests, not a decision algorithm for arbitrary series given by oracles.

**Quantitative invariants.** A history-dependent defect depth for a block $I$ is
$$
 s_I(H)=\min_{W,W'}\operatorname{ord}\left[\frac{(HW)'/p^{t(W)}}{(HW')'/p^{t(W')}}\right].
$$
Infinity is exact alignment. For a defective window the maximum on $\mathcal H$ is finite by continuity and compactness. The proof below uses a divided-difference refinement to avoid evaluating the ratio only at its critical points. At a legal entrance use instead
$$
 D=H C_i^{-1},\qquad q_D=\operatorname{ord}[D'],\qquad
 d_D=\max\{j\ge1:v([x^j]D')=q_D\}
$$
when $q_D<\infty$. The second index is needed for phases of unbounded order. It is the **incoming** chart mismatch, not the curvature of a single branch. For original output at time zero this tests $C_0^{-1}$.

Use natural logarithms unless a base is indicated. Write $M(n)$ for the number of defects whose full windows lie in the first $\lfloor n/(8E)\rfloor$ letters. With constants depending only on the finite alphabet, $p,\beta$, for any admissible output $U$,
$$
 \boxed{ B_n(U(X_0))\le C\exp\left(-c\max\left\{
 \frac{M(n)}{1+\log(2+n/(1+M(n)))},
 \sqrt{\frac{M(n)}{\log(2+M(n))}}\right\}\right). }
 \tag{A}
$$
We give more local versions below. The second saving is independent of the spacing. The conclusion is one-sided; low density need not preclude power decay.

### A sharper moment lemma for arbitrary widths

[PROVED — PAPER] Over $\mathbb Q_p$ there is no need to pay a fixed loss at every long deterministic block boundary as in R5-F (2). For the law $\eta$ of any isometric suffix image modulo $p^w$, put $L=2E$,
$\theta=(1-4\beta^2 p^{-2L})^{1/2}$. For **every** $r\ge1$,
$$
 \sum_{a\bmod p^w}|\widehat\eta(a)|^{2r}
 \le p^L (1+p^L\theta^{\lfloor r/L\rfloor})^w. \tag{M}
$$
The hat at $a$ uses denominator $p^w$ and probability normalization. The exponential approach to one in the base will allow $r$ logarithmic in inverse defect density.

Use two banks of $r$ independent paths, with opposite signs, and orthogonality for equality of the sums. For each path at a known prefix the **next split digit** (digits begin at zero) is $t+$ the minimum valuation of two next center differences. All lower digits are known, including after the isometry. Revealing the next letter advances this digit strictly and by at most $L$. At the split there are two differing digits each with probability at least $\beta$ (or two groups with that mass). For the block starting there of any length $1\le l\le L$, each nonzero character separates the two groups pointwise. Distinct roots have distance at least $2p^{-L}$, so the squared modulus is at most $\theta^2$ by the independent-copy variance identity.

Here are the adaptive boundaries in detail. In the first bank choose a most frequent split position $d<L$ (fixed tie rule), and advance paths with earlier splits until their splits are at least $d$, leaving the chosen paths untouched. Advance the other bank to at least $d$ as well. Ignore the possible cost of matching the first $d$ digits. At the start of a round, one bank has at least $\lfloor r/L\rfloor$ splits exactly at $d$, all splits in both banks are at least $d$, and those of the other bank are at most $d+L-1$. In the other bank advance splits at $d$ past $d$. Now its splits lie in $[d+1,d+L]$. Choose a most frequent $d'$ there and advance earlier splits of that bank to at least $d'$. This choice reads **nothing further from the paying bank**. Use $d' \wedge w$ as next boundary. Given everything exposed, all individual lower digits through position $d-1$ and the carry are known, and the other bank's next block is fixed. The paying paths still have independent futures. Inversion bounds the conditional probability of a match through the new block of length $l$ by
$$
 p^{-l}(1+p^L\theta^{\lfloor r/L\rfloor}).
$$
Expose the paying bank up to splits at least the new boundary to decide the event, never overshooting it by more than $L-1$ (initially its splits were also at most $d+L-1$). Exchange banks. Earlier matches are measurable from exposed prefixes, so no conditioning on a future choice was used. Backward induction on remaining digits gives the product bound with at most $w$ factors, even for random boundaries; initially $d\ge w$ is trivial. Multiplication by $p^w$ proves (M). This argument uses cyclicity in the split-digit assertion.

### Local estimate from many defective windows

[PROVED — PAPER] In any interval of $a$ letters ending within the first $\lfloor n/(8E)\rfloor$, with $m$ defective windows contained there, uniformly given all preceding letters,
$$
 |\mathbb E(e_{p^n}(hU(X_0))\mid\text{preceding letters})|
 \le C\exp\{-c m/(1+\log(2+a/(1+m)))\}. \tag{W}
$$
Take primitive $h$. For each defective type window and guard history the ratio in $s_I$ can be chosen nonconstant. Its derivative is nonzero somewhere on every infinite future code. On a small continuation cylinder its first divided difference has fixed valuation $b_*\le b_0$ including the diagonal. Compactness of $\mathcal H$ times future schedules gives finite $b_0$ and a padded continuation length $a_0\ge1$, by continuity in norm. Prescribe a guard of $b_0+1$ letters and choose the pair for **that guard**. In $[i_0,i_0+a)$ greedily pack disjoint slots $S_1,\dots,S_N$ of length $L_0=b_0+1+b+a_0$ around defective windows, leaving at least one letter between slots, after the last and, if $i_0>0$, before the first. Trimming the ends costs $O(L_0)$ starts and each earliest selection removes at most $L_0+1$ starts, so $c'_0m-C'_0\le N\le m$. For two realizations differing only on successful slots, the last differing pair gives for the ratio $\mathcal R$ of the two normalized word derivatives, including the past,
$$
 v(\mathcal R(y)-\mathcal R(z))=b_*+\ell+v(y-z).
$$
Here $\ell\le Ea$ is the common precision after the pair. Indeed guard forgetting perturbs the two derivatives up to constant units by norm at most $p^{-b_0-1}$ after scale removal. Products, unit inversion and first differences preserve this error; the common suffix derivative cancels and its argument scales exactly.

Following **R6-RT-FA**, condition on the past and the tuple $\mathcal O_{\mathrm{out}}$ of all interval letters outside the slots **before grouping by $u$**. The Markov path product factors into independent slot bridges between fixed neighbors. For either prescribed string $GW_iT$ the bridge probability is at least $\beta^{L_0+1}$: the numerator is at least $\beta\cdot\beta^{L_0-1}\cdot\beta$ and the endpoint probability is at most one. The transitions $T(y_{\rm in}\to G_0)$ and $T(T_{\rm last}\to y_{\rm out})$ cancel between alternatives, so each relative weight is at least $\beta^{L_0}/2$. At time zero use the common initial probability instead of the incoming transition. The fixed last interval letter makes the future independent of the slots; for each fixed precision threshold this includes the middle $V$ and suffix. Only slot precisions vary, giving at most $(E-1)L_0N+1\le EL_0m+1$ values of $u$.

Let $s$ be preceding precision, $u$ interval precision, $w=2Ea$. Given $u$ stop a middle $V$ at first precision $v'\ge n-s-u-w$, overshoot $j<E$. We have $v'\ge w$ and $s+u+2v'\ge n$. If $F$ is the whole outside through the interval with output, Taylor leaves frequency
$$
 p^j h c\bmod p^w,\qquad c=\frac{F'(V(0))}{p^{s+u}}\Lambda_V(0)
$$
on $H_V$ of the fresh suffix. For each $u$ sample $V$ independently from the fixed last state at that threshold. Write $\nu_V$ for the sublaw of $c$ with the indicator of this precision in the conditional bridge product, without renormalizing.

Reveal which slots realize either prescribed string and the full contents of failures. Each slot succeeds independently with probability at least $2\beta^{L_0+1}$. Given the reveal, successful choices remain independent; two draws disagree at each success with probability at least $\beta^{L_0}/2$ since $2q(1-q)\ge\min(q,1-q)$. Thus the mean identical-draw probability is at most $(1-\beta^{2L_0+1})^N$. Convexity bounds the squared mass sum by within-reveal collisions with both precision indicators inserted. For different surviving draws the eligible $V(0)$ lie in one ball of depth at least $Ea-b_0$ if positive, by the ratio identity. Thus
$$
 \mathbb E_V\sum_c\nu_V(c)^2\le (1-\beta^{2L_0+1})^N+
 (1-\beta)^{\lfloor (Ea-b_0)_+/E\rfloor}\le C e^{-c_1m}.
$$
By suffix averaging, Jensen on a subprobability and Cauchy–Schwarz, each group contribution to power $2r$ is bounded by this last quantity times $p^{E+L}(1+p^L\theta^{\lfloor r/L\rfloor})^w$; the frequency map has multiplicity at most $p^E$. Choose $r\le C(1+\log(2+a/m))$ making $w p^L\theta^{\lfloor r/L\rfloor}\le c_1m/2$ for $m>0$.

**Group-cost qualification.** Put $x=1+\log(2+a/m)$ for $m>0$. Sum the $2r$-th roots over $O(m+1)$ groups for each fixed $\mathcal O_{\mathrm{out}}$, then average over $\mathcal O_{\mathrm{out}}$. This proves (W) directly when $\log(2+m)\le c_2m/x$ for sufficiently small fixed $c_2$. For the remaining case one needs the spacing-independent estimate below; the polynomial group count cannot simply be absorbed for arbitrarily sparse defects. We first use only this qualified version.


### A long legal run as a second source of dispersion

[PROVED — PAPER] Suppose $l\ge1$ legal steps with compatible charts begin at precision $s$. Condition on the past. In entrance coordinates the outside map has the form constant plus $p^s$ times a unit times $D=H C_i^{-1}$ with $H$ the normalized outside. Let $u$ be the common precision of the run. For finite $q=q_D$, $d=d_D$, take **any** integer
$$
 1\le w\le u,\qquad u+q+w+1\le n-s.
$$
Then the conditional modulus to power $2r$ is at most
$$
 \beta^{-1} w_p^{2r}\, d (1-\beta)^{\lfloor\lceil w/d\rceil/E\rfloor}
 \ p^{E+L}(1+p^L\theta^{\lfloor r/L\rfloor})^w. \tag{J}
$$
For bounded $d$ choose fixed $r$ large enough that the moment base is smaller than $(1-\beta)^{-1/(Ed)}$. The original modulus is then $\le C\exp(-cw)$. The proof below needs only a common run precision and at most $w_p$ slope units in the affine coordinates, not a forward continuation on the run. Use one when no $w$ is available or $q=\infty$. In particular with an infinite legal tail take $u$ at the first crossing of $\lfloor(n-s-q-E)/2\rfloor=w$ when positive. This gives $Ce^{-c(n-s-q)_+}$, uniformly even as charts approach identity for bounded $d_D$. For a finite run with $s+3El\le n$ and bounded $q,d$ this gives $Ce^{-cl}$, using $w=u$ for large $l$.

To prove it, the run acts by $z+p^u\lambda C_{i+l}$ with at most $w_p$ possible units $\lambda$. Modulo $p^u$, $z$ has the metric mass bound, including after restricting to one unit. For $G=p^{-q}[D']$, the order-$d$ divided difference is a unit on arbitrary nodes since the last maximal coefficient is at $d$. If $d+1$ nodes in different depth-$\lceil w/d\rceil$ balls gave the same $G$ residue modulo $p^w$, the Lagrange divided difference after subtracting that residue would have valuation at least $w-d(\lceil w/d\rceil-1)>0$. Thus every residue costs at most the displayed mass factor. Put $a=q+w$. Stop an arbitrary middle $V$ at first precision $v'\ge n-s-u-a\ge1$ with overshoot $j<E$, applying the exit chart to its outside. Expand $D$ about $z+p^u\lambda C_{i+l}(V(0))$, not about $z$ when dropping the constant phase. At every integral center $x_0$, the Taylor coefficient of $D$ of degree $k\ge2$ has valuation $\ge q-v_p(k)$ by translating the derivative. Thus the remainder has order at least $s+2(u+v')+q-1\ge n$, since $(k-2)(u+v')+1\ge v_p(k)$ and $n-s\ge q+2w+1$. The derivative agrees with $D'(z)$ modulo $p^{q+u}$ by differencing, sufficient even when $a>u$.

Sample the middle from the mixture over the last-state probabilities given the pre-run past. For each fixed $V$ the conditional run law has total one and is bounded by $\beta^{-1}$ times the original run law: its likelihood ratio is the first-transition ratio. The fresh suffix given $V$ is independent of the run. Restrict the run by total unit without normalizing.

**Frequency precision refinement.** Keep residual precision $a$, not $w$. Use $N(C_{i+l} V)$ on the fresh suffix. The normalized middle slope is a unit and the frequency at precision $a$ has the form $p^j h\lambda D'(z)$ times common units. Its support for fixed $\lambda$ lies in a coset modulo $p^{q}$, up to the extra $p^j$. The squared masses for $\lambda D'(z)$ modulo $p^a$ are bounded by the preceding $\beta^{-1}$ times the mass factor because $a-q=w$. On such a coset the moment sum for the suffix is at most $p^j$ times the bound in (M) at $w$: write the characters as a fixed unit-modulus twist times characters modulo $p^w$, and expand the moment by orthogonality. Discard the twist in absolute value on the equal-sums event. Multiplication by $p^j$ costs at most $p^j$ even if $j>w$. For each unit group apply Jensen and Cauchy–Schwarz as in (W), sum the roots over at most $w_p$ groups and average over the middle. This proves (J); for independent levels the Markov factor is unnecessary. Both the weighted Taylor remainder and the coset localization are needed to avoid charging the initial derivative depth twice.

**Sharp onset up to constants in scale.** Use the exact ordinary affine sign code at $17$ constructed below, denoting its variable by $Y$. For the admissible output $D(x)=x+p^q x^2$, $q\ge1$, one has $q_D=q,d_D=1$. For $n\le q$ the primitive coefficient at one is bounded below by $\cos(2\pi\,3/16)>0$ by signed digits. For $n>q$ the bound just proved is $Ce^{-c(n-q)}$. The onset cannot be independent of chart depth.

**Trials.** In the time range of (W), consider a defect followed immediately after its $b$ letters by $l$ steps glued from legal windows. At the end of the defective block at least one of the branch words has $N(HW) C^{-1}$ non-affine, $C$ the entrance chart of the run: otherwise all end normalizations equal $C$. For $H\in\mathcal H$ the best such word has bounded $q$ and $d$, uniformly. Indeed minimize $q$ among the finitely many words; the minimum is bounded by compactness, and the derivative tails are uniformly small by compactness again. This persists for all sufficiently small perturbations of $\mathcal H$, hence for arbitrary initial outputs after a fixed number of preceding letters by forgetting. Skip that many initial starts. Select this word predictably from the past. It occurs with probability at least $\beta^b$. On that event (J) gives $Ce^{-cl}$ conditionally at the entrance. For $R$ disjoint trials of this size,
$$
 B_n\le (1-\beta^b)^R+Ce^{-cl}. \tag{T}
$$
Partition by **first** success and no success, so later trials never condition a successful suffix. Only the chosen stretches need be legal; subsequent switching is unrestricted.

**Completion of (W) and (A).** For $m$ large let $l=\lfloor\sqrt{m/\log(2+m)}\rfloor$. List consecutive defect starts in the interval. Each gap at least $b+l$ supplies a disjoint trial: the $l$ starts immediately after the defective block are legal and glue. Skip a bounded number as above. If at least $l$ trials remain, (T) suffices. Otherwise the short gaps form at most $l+O(1)$ chains, so one has $m'\gg m/l$ starts spanning $a'\le (b+l)(m'+1)$ letters including windows. Here $\log(2+m')=O(\log m)$ and $m'/(1+\log(2+a'/m'))\gg l$. Apply the qualified (W) to this inner interval and average its earlier past. The same proof works conditionally given the original past. Thus $Ce^{-cl}$ always holds.

**R6-RT-FA** identified and repaired the intermediate-window gap in the original $O(a+1)$ grouping: for $\sqrt{c_2m}<x\ll\sqrt{m\log(2+m)}$, e.g. $a=m\cdot2^{\lceil\sqrt m\rceil}$, the old qualification can fail while $m/x$ outgrows $l$. With the buffered bridges, failure of the strengthened qualification gives
$$
 m/x<c_2^{-1}\log(2+m)=o(\sqrt{m/\log(2+m)})=o(l).
$$
Thus $Ce^{-cl}$ covers the remaining case of (W), and combining the two bounds gives (A), adjusting bounded cases. In particular the relevant density can be local rather than global.


### Finitely many defects: the remaining arithmetic problem

[PROVED — PAPER] Cut just beyond the last defect (or at zero). The resulting infinite legal tail has its unique charts. For each possible prefix $P$ at the cut set $t_P=t(P)$ and $D_P=N(UP)C^{-1}$, $C$ the first tail chart. Call it surviving if $D_P=x$. For each survivor let $Y_P=C(X_{\rm cut})$ with the Markov state left by $P$, and $\rho_P$ its prefix probability. For all sufficiently large $n$,
$$
 \max_{\rm surviving}\rho_P B_{n-t_P}(Y_P)
 \ \le B_n(U(X_0))\le
 \sum_{\rm surviving}\rho_P B_{n-t_P}(Y_P)+C_U e^{-c_U n}. \tag{R}
$$
An empty maximum is zero. Indeed all nonsurvivors have fixed finite $q,d$ and (J) applies with $l$ proportional to $n$. Each surviving restriction is an affine rescaling of its tail. For the lower bound multiply the original measure by its prefix ball indicator in output coordinates. Its character expansion has coefficient absolute sum one and shifts frequencies only by conductors $\le p^{t_P}$, preserving primitivity. Thus even a rare surviving branch cannot be cancelled at **all** primitive numerators. Constants for the exponential error are not uniform in the cut or in outputs tending to alignment.

Here are arithmetic tests for (R). Write $d_{i,w}=p^{e_i}u_i\zeta_{i,w}$ with fixed step unit $u_i$ and $\zeta$ in the finite torsion group. At shell $n$ use levels with $s_i=\sum_{j<i}e_j<n$ starting anew from the cut, and $U_i=\prod_{j<i}u_j$. For a transition from state (previous letter $a$, orientation $g$) to $(w,g\zeta_{i,w})$ assign phase
$$
 \varphi_i(g,w)=h p^{s_i} U_i g a_{i,w}/p^n\bmod 1
$$
using residue representatives. For a block of levels group paths by common start and common end state. Define its loss as the minimum over starting states of
$$
 \sum_{b:\,P_b>0} P_b
 \sum_{\gamma,\gamma'\to b} p_{\gamma|b}p_{\gamma'|b}
 \sin^2\big(\pi(\varphi_\gamma-\varphi_{\gamma'})\big),
$$
where $P_b$ is end probability, $p_{\gamma|b}$ conditional path probability, and phases add. For any partition into blocks, minimize the sum of losses over unit $h$. The exponential of minus this minimum bounds $B_n(Y_P)$ above. Indeed each complex transition matrix of the block has row absolute sum at most one minus the loss by $1-|z|\ge(1-|z|^2)/2$ and independent copies. Multiply the row norms. Conversely if a unit $h$ and state potentials make the sum of maximal circular step errors from a telescoping potential difference less than $\epsilon<1/4$, with constant final potential, the modulus is at least $\cos(2\pi\epsilon)$ by projection. These are one-sided alignment tests, not an equivalence for general Markov weights.

For a two-branch fair independent reflection tail $a_{i,\sigma}=A_i+B_i\sigma$, $d_{i,\sigma}=p^{e_i}u_i\sigma$, $\sigma=\pm1$, there is an **exact** variational criterion. Let $D_i=p^{s_i}U_i$ in this paragraph and $c_j=D_{j-1}B_{j-1}+D_j A_j$ for $j\ge1$. In the dyadic case use the additive character on $\mathbb Q_2$ trivial on $\mathbb Z_2$ evaluated after division by $2^n$, since the individual constants may be half-integral. The independent cumulative signs $\epsilon_j=\prod_{i<j}\sigma_i$ give $Y=A_0+\sum_{j\ge1}c_j\epsilon_j$ by triangular inversion. For $x\in\mathbb R/\mathbb Z$ put
$$
 L(x)=-\log|\cos(\pi x)|,\qquad
 \mathcal E(n)=\min_{p\nmid h}\sum_{j:s_{j-1}<n}L(2hc_j/p^n).
$$
Use infinity at zeros. The circle arguments use residues of $2c_j$; even at $p=2$ those are integral, and the phase ratio for the two signs only uses $2c_j$. Then $B_n=e^{-\mathcal E(n)}$. Equivalently the cost is comparable with absolute constants to the sum, minimized over $h$, of
$\|x\|_{\mathbb R/\mathbb Z}^2+\log^+(1/(4\operatorname{dist}(x,1/2+\mathbb Z)))$ at those arguments: use the quadratic expansion at zero, the simple zero at $1/2$, and compactness elsewhere. Thus rare near-zeros cannot just be rounded off. Combined with (R), take the minimum shifted cost among survivors. Positive linear lower growth is equivalent to power decay, lower growth $\gg n^\gamma$ to the corresponding stretched upper bound ($0<\gamma<1$), divergence to Rajchman, and bounded liminf to non-decay. This classification uses digits and unit products, not the original nonlinear orbit sum. The ternary reflection calculation of R5-F is the constant-coefficient antecedent.

### A finite single-disk example with sharp sparse rates

[PROVED — PAPER] Put $p=17$,
$$
 P(t)=t(t-1)(t-2)(t-3)/(-6),\quad L(z)=P(pz)/p,\quad H=L^{-1}
$$
on the unit disk. $L$ is admissible and normalized. For $r=0,1,3$ let $b_r(y)$ solve $P(b_r)=P(py)$ in class $r$. These are width-one scaled admissibles by simple-root inversion, $b_0=py,\ b_3=3-py$ by reflection. Use:

* an initial type $f_*=L(x/p)$ with branches $b_0 H,b_3 H$;
* ordinary and exceptional types with the same series $f=L(H(x)/p)$ and respective lists $L b_0 H,L b_3 H$ and $L b_0 H,L b_1 H$.

Types include the selected list. These are single restricted forward series since the outer $L$ is polynomial. Direct substitution verifies all inversions. Use fair independent choices. The original coordinate after starting with $*$ is exactly coded by the $b$'s, with the initial pair ordinary. A schedule is specified by exceptional positions $i\ge2$, separated by at least two. A choice of $b_1$ is called a hit. The other choices are all affine.

**A hit is uniformly visible.** Implicit differentiation gives
$$
 b_1'(0)=-3p,\qquad
 b_1''(0)/b_1'(0)=p(-11/3)-(-3p)(-1)=-20p/3 .
$$
The coefficient of degree $j\ge1$ in $b_1$ has valuation at least $j$ by formal inversion of $P(1+z)$ with integral coefficients in $py$. Consequently its normalized derivative has a linear coefficient of order one and all higher terms of order at least two. The immediately preceding affine letter forces the derivative of the normalized past to be constant modulo $p^2$ by expansion of an admissible at a width-one argument. Thus after any hit the normalized composite has $q=d=1$ in these coordinates. No earlier history can undo it. An ordinary interior stretch of length $k$ has unique chart $H$ in original tail coordinates. Hence an exceptional step with at least $k$ ordinary steps on both sides forces a defect somewhere in that bounded neighborhood: a legal gluing would make $b_1$ affine. Long ordinary intervals are legal. In particular sparse isolated exceptions really can have zero defect density and infinitely many defects.

For any $R$ exceptional positions $i$ each followed by at least $l$ ordinary steps with $i+1+3l\le n$, (J) and first-hit partition **among those positions** give
$$
 B_n\le 2^{-R}+Ce^{-cl}. \tag{S}
$$
If the last exception before $n$ is $i$, and there have been $m$ exceptions, then
$$
 |\mathbb E e_{p^n}(X_0)|\ge
 \cos(2\pi\,3/(p-1))\,2^{-m}-C e^{-c(n-i-1)}. \tag{F}
$$
Indeed partition by the last hit $j\le i$, fixing the prefix through $j$. All later exceptions before $n$ are forced to $b_0$; all ordinary letters are still independent fair. Replace everything from $n$ onwards by ordinary pairs since it is invisible. Attach each forced letter to the **following** ordinary pair, giving affine two-choice types of widths at most two, disjoint even when the first digit is common. Thus (J) applies in chart coordinates with $q=d=1$, $s=j+1$, and $l=\lfloor(n-j-1)/6\rfloor$, at cost $Ce^{-c(n-i-1)}$ after adjusting constants. This uses no mass bound at a fictitious random forced letter. With no hits, the signed affine centers have integer representatives of absolute value at most $3(p^n-1)/(p-1)$ by the digit expansion, giving the asserted positive projection. For no exceptions omit the error.


**A gap estimate and memory of the initial chart.** Let $i$ be an exception followed by at least $g\ge1$ ordinary positions with $i+1+g\le n/4$. Let $m_i$ count exceptions through $i$. Then
$$
 B_n^{(*)}\le 2^{-m_i}+Ce^{-cg},\qquad
 B_n^{(\mathrm{ordinary\ start})}\le Ce^{-cg}. \tag{G}
$$
For the second schedule replace $*$ by the ordinary type. The two original variables then differ by application of $L$. Partition by the last hit $j\le i$ as above, not by the last hit before $n$. After fixing its prefix, the constrained letters from $j+1$ through $i$ and the following $g$ steps compress to a legal affine run of at least $g$ steps of width at most two. Later steps remain arbitrary. Use (J) on its first $\lfloor g/2\rfloor$ steps with $q=d=1$; $j+1+6\lfloor g/2\rfloor\le n$. Here the affine-run proof only needs its torsion slope count and the metric setup, not a forward series for the compressed pairs. In the ordinary-start case the past includes $L$, which is admissible and does not change the last-hit computation. Even on the no-hit event through $i$, the same compression from zero works with initial phase $L$, whose derivative has $q=d=1$ since $P''(0)$ is a unit. In the $*$ case pay the probability of that event instead. Short gaps are absorbed into the constant. This proves (G), including the no-hit branch that a guard-only argument would discard.

**Regimes, with lower bounds.**

* Repeat exceptions at a fixed distance $D>4b$. Disjoint defect neighborhoods give power decay by (A). With finitely many exceptions (F) gives non-decay at numerator one. The prolonged ordinary tail after a single exception at position $i$ therefore need not repair non-decay.
* For any $0<\gamma<1$, in epoch $[2^a,2^{a+1})$ place $\lfloor 2^{a\gamma}\rfloor$ exceptions starting at $2^a$, spaced by $D$, for all sufficiently large $a$. The burst fits in the first quarter of the epoch. A completed burst at scale comparable to $n$ lying before $n/8$ has $\gg n^\gamma$ defects in an interval of length $O(n^\gamma)$. Apply (W) there. At $n=2^{a+1}$, (F) has $m\asymp n^\gamma$ and final gap $\gg n$. Thus $B_n\le C e^{-c n^\gamma}$ everywhere and $B_n\ge e^{-C n^\gamma}$ infinitely often. This rules out a larger stretched exponent even though the alphabet is fixed.
* For $i_{j+1}\ge2i_j$, $i_1\ge2$, write $m(n)=\#\{j:i_j<n\}$. Take $i$ last before $\lfloor n/8\rfloor$. If $i<n/16$, the run through $\lfloor n/8\rfloor-1$ suffices; otherwise the next exception is at least $2i$ so one can use $i-1$ ordinary positions. In either case $g\gg n$ for large $n$ and $m(n)-m_i=O(1)$. Consequently (G) gives $B_n^{(*)}\ll 2^{-m(n)}$ and (F) gives $\gg 2^{-m(n)}$ at $n=i_{j+1}$. At $i_j=2^{j+j_0}$ this is $O(1/n)$ with matching subsequence. For **any** prescribed positive rate tending to zero choose the next position large enough that the rate there is $\le 2^{-2j}$. These are Rajchman laws with no universal rate even allowing a schedule-dependent multiplicative constant.
* For exactly the same infinite lacunary exceptions but the ordinary start, (G) gives **power**. Thus two schedules differing only at time zero, with exactly the same defective windows outside the initial boundary and with infinitely many defects of zero density, can have power and arbitrarily slow Rajchman decay respectively. In particular even the asymptotic locations of all defects do not determine power decay.


[PROVED — PAPER] **Genuine aperiodic legal switching.** Take two different units $a=1,2$ and $L_a(z)=z+p z^2/a$, $H_a=L_a^{-1}$. For an arbitrary sequence $a_i\in\{1,2\}$ use type $(a_i,a_{i+1})$ with forward $L_{a_{i+1}}(H_{a_i}(x)/p)$ and branches
$L_{a_i}(pH_{a_{i+1}}(x))$, $L_{a_i}(-a_{i+1}-pH_{a_{i+1}}(x))$.
For odd $p\ge5$ the symmetry of $L_a$ about $-a/(2p)$ verifies inversion. All windows are legal. The initial inverse $L_{a_0}$ gives uniform identity power by (J) for odd $p\ge 5$. Replace only $H_{a_0}$ by identity in the first forward formula and $L_{a_0}$ by identity in its branches: at $p=17$ all signed digits now have size at most two, so even nonperiodic switching has non-decay by the same positive projection. This illustrates why exact charts by themselves give neither outcome.

[OPEN] (A) is not asserted optimal. A two-sided rate test in the infinitely defective case and a two-sided local block-loss criterion for general Markov affine tails remain open here.


## B. Finite extensions: the missing additive hypothesis

[PROVED — PAPER] Let $K/\mathbb Q_p$ be finite, $\mathcal O$ its integers, $\pi$ a uniformizer, $v(\pi)=1$, $v(p)=e_K$, residue size $Q=p^f$. Use the standard free $\mathbb Z_p$-lattice of rank $D=[K:\mathbb Q_p]=e_K f$ and $p\mathcal O=\pi^{e_K}\mathcal O$ ([local field background, valuation rings and ramification](https://www.dpmms.cam.ac.uk/~jat58/all.pdf#page=9)). Measure norms by $Q^{-v}$. A character has conductor exponent $n$ if trivial on $\pi^n\mathcal O$ but not on $\pi^{n-1}\mathcal O$. At each $n$, a primitive $\chi_n$ exists by finite abelian group duality, and $a\mapsto\chi_n(a\,\cdot)$ identifies the residue ring with its additive dual: a nonzero $a$ generates an ideal containing the last nonzero layer. No choice of an unadjusted trace character is implicit.

**Axioms for the uniform theorem.**

1. Use the common metric and Markov setup with $\pi$ instead of $p$, formal affine reduction over the residue field, and a finite alphabet. Put $\mathcal H_\infty=\bigcap_j\overline{\{H_W:|W|\ge j\}}$ (letter lengths). Only such limiting pasts are tested.
2. For each finite type string its forward undoing on the word balls is one nonconstant quotient of restricted series on the disk, regular on those balls after cancellation. Rational maps without poles on the selected balls satisfy this. A weaker alternative for the decay implication is simply that for some fixed length no $H\in\mathcal H_\infty$ and type string have all end normalizations equal.
3. **Full additive rank (AR):** for every $H\in\mathcal H_\infty$ and every future schedule $\omega$, differences of points of $H(K_\omega)$ span $K$ over $\mathbb Q_p$, where $K_\omega$ is the coded support. This is an affine span test in the base-field vector space, not over $K$.

Under 1–2, (AR) is **equivalent** to uniform constants $C,\delta>0$ such that
$$
 |\mathbb E\chi_n(U(X_0))|\le C Q^{-\delta n}
$$
for all admissible outputs, schedules, allowed laws and primitive characters. Failure even gives a single admissible output and schedule with modulus one at unbounded conductors. Indeed a proper affine span has a nonzero $\mathbb Q_p$-linear functional constant there. Scale it to map $\mathcal O$ onto $\mathbb Z_p$ and compose with $e_{p^m}$; the conductor exponents tend to infinity since the functional maps $p^{m-1}\mathcal O$ onto $p^{m-1}\mathbb Z_p$. Use $U=H$. This necessity concerns **uniform admissible outputs**, not just the identity.

**Why separation is automatic.** The disk-affine symmetry group of a nonconstant quotient is finite and injects by slope into unit torsion as in A: clear denominators, remove common disk zeros by linear division, and use two finite regular fibers. Put
$$
 h_0=\lfloor e_K/(p-1)\rfloor+1,\qquad
 w_K=|\mu(K)|\le (Q-1)Q^{h_0-1}.
$$
On $1+\pi^{h_0}\mathcal O$ raising to the $p$th power increases the valuation of the difference from one by exactly $e_K$ for nonidentity elements, since $p v(x)>e_K+v(x)$ for $1+x$ there and the intermediate binomials are divisible by $p$. Prime-to-$p$ powers leave it unchanged. Thus reduction modulo $\pi^{h_0}$ injects torsion. Choose $2^k>w_K(1+k(E-1))$. In one precision class there are more than $w_K$ words. Constant derivative ratios would integrate to distinct disk-affine maps between their chart images preserving the common forward quotient composed with $H^{-1}$, first on a ball, then by identity on the whole disk. This is impossible. This generalizes the symmetry count, but **not** the cyclic digit argument.

**Finite rank certificate.** Equivalently to (AR), there exist integers $A\ge0,J\ge A+e_K$ such that for every past word of length at least $J$ and every length-$J$ future type string, the differences of
$$
 H_W(T(0)),\qquad |T|=J
$$
span a $\mathbb Z_p$-module containing $\pi^A\mathcal O$. In the forward implication take a full-rank tuple of differences at each limiting pair. In lattice coordinates a nonzero determinant of valuation $a$ over $\mathbb Q_p$ gives containment of $p^a\mathcal O$ by the adjugate, stable under perturbations modulo $p^{a+1}$. The coded points vary continuously in the future types and admissible letter paths by contraction, so the same tuple of finite prefixes works on a neighborhood. A finite cover gives a common bound; long pasts uniformly approach $\mathcal H_\infty$ by compactness, and long future centers approximate the chosen paths by contraction. For the reverse implication use $J\ge A+e_K$. Then perturbations in $\pi^J\mathcal O$ lie in $p$ times that lattice, so its generators still generate it by matrix inversion modulo $p$. Pass to an infinite past by approximation and replace centers by coded points. This proves equivalence. Checking only pasts of length $J$ suffices under this convention, since forgetting costs $\pi^J$. One can take $A$ a multiple of $e_K$. The test is finite residue linear algebra at a proposed $J,A$.

**Flattening proof.** For the suffix law transformed by $H_V$ with $|V|\ge J$, condition on an occupied ball of depth $d$. It is a mixture over first crossings $T$ at $d$, with $0\le t(T)-d<E$ (empty crossing at zero). Inside each, subtract the fixed low digits and divide by $\pi^d$. The variable is a translate of $\pi^{t(T)-d}$ times a unit times $H_{VT}$ of a future. The conditional support differences span at least $\pi^{A+E}\mathcal O$ as a lattice. More precisely, at any fixed block size $B>A+E$ take future words of length $\max(J,B)$, each of probability $\ge\beta^{\max(J,B)}$ at that length. Their centers have the stated spanning property and fix the residues. Every block character of conductor exponent $>A+E$ thus separates two positive-mass residues. Finite roots and the variance identity give a uniform modulus $\theta_B<1$, preserved in the mixture. Merely separating two points by valuation would not suffice here.

In a $2r$ moment, condition on all individual lower digits of independent samples; the additive carry is then fixed, regardless of the chosen representatives. Fourier inversion bounds block-match probability by
$Q^{-B}(Q^{A+E}+Q^B\theta_B^{2r})$.
For any $\epsilon>0$ choose $B$ then $r$ making the parentheses $\le Q^{\epsilon B}$. Iterating and bounding a terminal partial block trivially gives moment sum $\le Q^B Q^{\epsilon w}$ at depth $w$. This argument uses (AR) only for long histories. No conclusion is needed for moments after an arbitrary unrelated isometry.

**Closing the estimate.** Guarded separation uses the proof of (W), with compact $\mathcal H_\infty$ instead of $\mathcal H$ if using the weaker axiom: sufficiently long guards approach this set uniformly and the finite cylinder certificates persist. Each $k$-block is available. Take an outer interval of $a=\lfloor n/(8E)\rfloor$ letters at the start, $w=2Ea$, and middle at $n-u-w$. Then $|V|\ge J$ for large $n$. The same last-difference argument gives $\mathbb E\sum\nu_V^2\ll e^{-ca}$: the collision is equality of multipliers in $\mathcal O/\pi^w$ before overshoot, not membership in the kernel of one additive character. After overshoot the frequency map has multiplicity $\le Q^E$ by duality. Choose $\epsilon$ with $2E\epsilon\log Q<c$, apply Jensen and Cauchy–Schwarz as in (W) with the preceding moment, and absorb $O(a+1)$ groups. This proves sufficiency. In particular separation, contraction and positivity alone were not a sufficient axiomatization over extensions.

**Examples on both sides.** At width one suppose at every level the residues of selected centers affinely span the residue field over $\mathbb F_p$. In the first $e_K$ levels, hold older choices fixed and vary the next one: differences at layer $j$ after an admissible chart have leading residues scaled by one common unit at that node. This spans each layer $\pi^j/\pi^{j+1}$ for $0\le j<e_K$, hence the differences span modulo $p\mathcal O$ by successive subtraction, and span the lattice. For instance take $G(x)=\prod_{a\in S}(x-a)$ for lifts of zero and an $\mathbb F_p$-basis, with forward map $G/\pi$, by simple-root inversion. This allows thin ramified or unramified systems when $f+1<Q$. In contrast in a proper unramified extension take $x(x-1)/p$ with the two simple-root branches. Their codes from zero stay in $\mathbb Q_p$, and so do histories applied to them by coefficient descent and limits. The identity itself has modulus one at arbitrarily high conductors although the rational symmetry argument succeeds.

### Sparse orbit graphs over these fields

[PROVED — PAPER] For rational types satisfying (AR), take at most $s$ deterministic distinct times $i_j\le m$, centered norm-one integral polynomials $G_j$ of degree $\le M$, with all positive exponents at nonfinal observations nonmultiples of the corresponding outgoing rational degree. Fix an additive character $\psi$ on $K$ trivial on $\mathcal O$ and nontrivial on $\pi^{-1}\mathcal O$ (choose a lattice coordinate detecting that layer and compose with the fractional-part character of $\mathbb Q_p$, scaling a linear functional to be integral on $\mathcal O$). For deterministic $n_j\ge1$ or aligned $n_j=t_j+l_j\ge1$ with deterministic $l_j$, $t_j=t(i_j,m)$, set $R=\max(n_j-t_j)$. For any multiplier $|A|\le1$ measurable before $m$,
$$
 \left|\mathbb E A\,\psi\left(\sum_j\pi^{-n_j}G_j(X_{i_j})\right)\right|
 \le\Pr(R<b)+C Q^{-\delta b},\qquad b\ge1.
$$
The new input is the all-direction extension-field bound, not a new projective induction. Here are the details ensuring the R5-F transfer.

* For compact integral nonconstant phases, derivative exceptions of order $\ge h$ have probability $\ll Q^{-\eta h}$ by finite Taylor cover: order zero at a nonzero derivative value gives an empty exception at large $h$; otherwise fix a surviving divided difference of order $d$ and valuation $c$ locally. At most $d$ balls of depth $\lceil(h-c)/d\rceil$ can meet the local exception by interpolation as in (J). Characteristic zero is used. Splitting at first precision $\ge r/2$ at conductor exponent $r$, Taylor leaves a scaled admissible output; discard derivative order $\ge\lfloor r/4\rfloor$ on whole such cylinders and apply the uniform theorem at residual exponent $\ge r/4-O(E)$. This proves oscillatory decay for the compact family.
* For an infinite history $H$ and any nonconstant polynomial $V$, $V(H)$ cannot agree with a rational function $D_0$ on a ball. Extract an inner suffix $J$ of precision $t$ and older limiting chart $C$. On $|z|\le Q^t$ the inverse extends meromorphically as
$$
 P_J C^{-1}\big(C(J(0))+C'(J(0))J'(0)z\big)
$$
where $P_J$ is the forward rational composition. This agrees on the unit disk by normalization. It has at least $2^{|J|}$ regular zeros there on the **enlarged** disk by all alternative words evaluated at zero. The claimed relation would extend $V=D_0\circ H^{-1}$ there by clearing denominators, excluding a pole at zero of $D_0$ and forcing arbitrarily many roots of $V-D_0(0)$.
* Across a gap $W$ of precision $t$ act by $\pi^{-t}[\Phi\circ W]$, tracking content and normalizing nonzero directions to norm one. The initial directions form a compact family. For diverging gaps extract limits of directions, centers and histories. In the expansion in powers of $H_W$ the scalar of degree $j$ before common division is $[x^j]\Phi(W(0)+x) W'(0)^j$. Some positive order $k$ has nonzero limiting Taylor coefficient. Isometric substitution shows that after normalization the part above $k$ tends to zero, so the limit is a nonconstant $V(H)$. For bounded positive gaps freeze the word; nonconstant limits remain nonconstant by identity. Pulled to the start of a cluster of bounded gaps, a limit is, modulo constants, a sum of scaled surviving tests at rational forward compositions and possibly a $V(H)$ there. It cannot equal a new endpoint polynomial: the history term would be rational; without it the earliest surviving test would factor through its outgoing map, impossible by the degree rule. Indeed rational degrees multiply by substitution of homogenized coprime pairs without common projective zero. When adding, divide both terms by their smaller valuation power and extract relative scalars with at least one unit. Their limit is nonzero by this exclusion, so additional order is uniformly bounded and renormalization preserves compactness and the cluster description. This induction includes vanished terms and requires only compactness, not a further exclusion, at an unobserved terminal gap.
* At modulus $\pi^R$ the insertions are $\pi^{R+t_j-n_j}G_j$. Relative exponents through a given observation are predictable since $t_a-t_j=t(i_a,i_j)$ for $a<j$, or by alignment. Loss at least $h$ across a gap forces order $\ge h$ of the old direction's derivative throughout the gap cylinder by differentiation. Average the random gap and a continuation given the preceding past to use the derivative exception bound. From a unit insertion onward, total loss is bounded by a fixed addition cost plus at most $s$ gap losses. Outside probability $\ll Q^{-\eta b/(4s)}$ each loss is at most $b/(4s)$. For large $b$ and $R\ge b$ this leaves at least $b/2$; condition at $m$ and use the oscillatory estimate. Increase constants for small $b$. There is no assumption of independence after conditioning on the total.


## C. Explicit guards without a compactness oracle

[PROVED — PAPER] Work over $\mathbb Q_p$. At each step choose **any** integral polynomial $G$ of degree at most $d\ge2$, a width $1\le e\le E$, and at least two distinct simple residue roots. Use the corresponding branches of $G/p^e$, with Markov lower bound $\beta$. Even an infinite alphabet of this form is allowed. We give a priori bounds depending on $p,d,E$ alone, with no nonzero low-jet assumptions. They are intentionally coarse.

Write $k$ for the least positive integer with $2^k>p(p-1)$ and set
$$
 T=Ek,\quad D=d^k,\quad S=E\sum_{j=0}^{k-1}d^j,\quad
 L_*=T+2S+1,\quad M_*=L_*+T(D+L_*),\quad B_*=2M_*+2.
$$

**Coefficient control.** Each root lifts to $a$ by simple digit lifting. The inverse $w$ at it has $[x^j]w\in p^{ej}\mathbb Z_p$ for $j\ge1$: invert $G(a+z)$ formally by its unit linear term and substitute $p^e x$. Its normalization has coefficient valuations at least $j-1$. In fact any history ending in this letter has the same bound, even with an admissible outside: expand the preceding normalized map about $a$ and divide by a derivative of valuation $e$. The class of normalized series with these bounds is closed under inversion, by formal recursion after the change $pH(x/p)$ (integral with linear term $x$). Thus for a history $H$ including the empty one, $H^{-1}$ satisfies them too.

**Quantitative substitute for affine symmetry.** Let $P$ undo the next $k$ levels, common precision $t\le T$. Then $P_0=p^S P$ is integral of degree at most $D$ by the denominator recurrence $S_{j+1}=d S_j+E$. Set $F=P_0 H^{-1}$. Its coefficient of degree $j>D$ has valuation at least $j-D$ by multiplication of the inverse coefficients. For every word $W$ of this block put $Z_W=HW$; then $F Z_W=p^S x$ and $F'$ has order at most $S-t$ by evaluation at $Z_W(0)$.

Two distinct words have $Z'_i(0)/p^t$ equal modulo $p^2$. For that ordered pair put $u=Z'_2(0)/Z'_1(0)$,
$A(x)=Z_2(0)+u(x-Z_1(0))$. The affine difference $A-x$ has order $r\le t-1$ by disjointness. We claim
$$
 \operatorname{ord}(F A-F)\le L_* .
$$
Indeed $A^{\circ p^{S+1}}-x=(A-x)(1+u+\cdots+u^{p^{S+1}-1})$ has order $h=r+S+1$. The geometric sum has valuation $S+1$ by successive binomial expansion at $u\equiv1\bmod p^2$, including $p=2$ and directly at $u=1$. Taylor about $x$ now gives order exactly $h+\operatorname{ord}F'$ for the iterated difference, since $2h$ is larger and Gauss norms multiply by reduction. This is at most $L_*$. Telescoping by integral substitutions proves the claim.

The tail past degree $D+L_*$ of $F A-F$ vanishes modulo $p^{L_*+1}$, also after translating by $Z_1(0)$. Translation preserves norm, so a coefficient through that degree has valuation at most $L_*$. Substituting $Z_1=Z_1(0)+p^t U$ with $U$ admissible first rescales coefficients then preserves norm. Hence
$$
 \operatorname{ord}((F A-F) Z_1)\le M_* .
$$
But this is $F(A Z_1)-F(Z_2)$ and integral differencing shows $\operatorname{ord}(A Z_1-Z_2)\le M_*$. There is a nonzero coefficient at degree $j\le M_*+1$ witnessing this: the constants and linear terms cancel, and $Z_i$ have coefficient valuations at least $j$ in degree $j\ge1$ by the last-letter estimate. Differentiation costs at most $v_p(j)\le M_*+1$. Dividing by $Z'_1$, a scale times a unit, gives
$$
 \operatorname{ord}[R]\le B_*,\qquad R=Z'_2/Z'_1.
$$
This is a pair selected for the actual history, with a uniform coefficient witness. It does not analytically continue a small-ball **inequality** without a loss.

**Continuation and guard.** The coefficient of degree $j$ in $R$ has valuation at least $j$ by normalized history bounds and unit inversion. Thus $R'$ has order $\le2B_*$ (differentiate a witnessing positive coefficient of index $\le B_*$), and its last maximal index $m$ is at most $2B_*$. Choose $a$ least positive with $2^a>2B_*$, and put
$$
 b_0=2B_*(1+Ea),\qquad a_0=\max(a,b_0+1).
$$
Take one extension to $a_0$ letters of each prefix of the next $a$ levels and evaluate at zero. Among these centers some has $v(R')\le b_0$. Otherwise use $m+1$ centers in the order-$m$ divided difference, of valuation exactly $\operatorname{ord}R'$ by the last maximal index. Center differences have valuation at most $Ea$, so Lagrange interpolation would give valuation $>b_0-mEa\ge2B_*$. This includes $m=0$. The choice of extended centers before interpolation matters because a large derivative at an unextended center need not persist through its whole cylinder. Select the successful extended center. On its whole ball the first divided difference of $R$ has the witnessed valuation, by integral Taylor expansion at depth $>b_0$. A guard of $b_0+1$ letters now suffices by forgetting. All selections require only finite coefficient and residue data; the proof also applies when the jets at every root vanish through several orders.

**A computable power and onset.** With $L=2E$, take
$$
 L_0=b_0+1+k+a_0,\quad
 \lambda=\min\{\beta^{2L_0}/L_0,\beta\},\quad
 r=L\left\lceil\frac{p^{2L}}{2\beta^2}
 \log(4E p^L/\lambda)\right\rceil,\quad
 \delta_0=\frac{\lambda}{64 E r\log p}.
$$
For $n\ge 8E$ and every admissible output,
$$
 B_n\le C_* p^{-\delta_0 n},\qquad
 C_* = p \left[p^{E+L}
 \left(e^{1}+\exp\{\beta(1+b_0/E)\}\right)\right]^{1/(2r)} ,
$$
where $e^1$ denotes Euler's number. Indeed in the first $a'=\lfloor n/(8E)\rfloor$ letters take $\lfloor a'/L_0\rfloor$ consecutive slots. Here $u$ is deterministic and only the last state, with at most $p$ possibilities, is grouped. With $w=2Ea'$ the collision bound of (W) is at most $(e^1+\exp(\beta(1+b_0/E)))e^{-\lambda a'}$ by $1-x\le e^{-x}$. Formula (M) costs in its variable part at most $\exp(\lambda a'/2)$ by the chosen $r$. Take the $2r$-th root and use $a'\ge n/(16E)$. For a prefactor-free half-exponent take $n\ge\max(8E,\lceil 2\log C_*/(\delta_0\log p)\rceil)$. These constants are finite but can be impractically large; the following family does not use that search.

### A usable two-jet family

[PROVED — PAPER] Let $p$ be odd, width one, two fair independent roots per level, and
$$
 G_i(x)=c_i(x-a_i)(x-b_i)+p^2 R_i(x),
 \qquad c_i(a_i-b_i)\in\mathbb Z_p^\times,\quad R_i\in\mathbb Z_p[x]
$$
with integral parameters. Degrees and switching are unrestricted. The proof generalizes the specialized reflected calculation of R4-F §10; here no exact reflection and no finite parameter set are required.

Write $w$ for a chosen inverse branch, $\alpha=w(0)$, $u_\alpha=1/G_i'(\alpha)$ and $\kappa_\alpha=-G_i''(\alpha)/G_i'(\alpha)^2$. For its normalized derivative, the coefficient of $x$ relative to the constant is $p\kappa_\alpha$ by implicit differentiation. The two $\kappa$'s agree modulo $p^2$ and are units, and the $u$'s are opposite modulo $p$. Moreover the two series $w'(x)/w'(0)$ agree modulo $p^3$: coefficients at degree $j$ are $p^j$ times integral expressions in the Taylor data at the root and the inverse linear unit (invert formally in $px$). The lifted roots agree with $a_i,b_i$ modulo $p^2$ up to ordering, so these expressions agree modulo $p^2$ with the pure quadratic data, whose relative derivatives coincide by reflection.

If there is at least one preceding letter, the normalized older derivative has the form $1+p\kappa_{\rm prev}x\bmod p^2$, with common nonzero $\kappa_{\rm prev}\bmod p$ for either preceding branch. Indeed still older admissible derivatives have constant reduction, so after the preceding width-one substitution their variation is zero modulo $p^2$. On the current $w$ the relative older factor is therefore
$$
 1+p^2\kappa_{\rm prev}u_\alpha x\bmod p^3
$$
by differencing the remainder. Thus for any two older histories ending in different current letters the derivative ratio after dividing by its constant is $1+p^2 v_* x\bmod p^3$ with $v_*$ a unit. Its first divided difference has valuation **exactly two everywhere**. No guard selection, common previous letter, or successful-string probability is required.

Put $m=\lfloor n/3\rfloor\ge1$, take $m$ outer, $n-2m$ middle and $m$ residual digits. The identical outer draws or draws agreeing on the last $m-1$ letters cost at most $2^{1-m}$. A last difference with $\ell\le m-2$ following letters has probability $2^{-\ell-1}$ and collision probability over the middle at most $2^{-(m-\ell-2)}$. The total is at most $2m\,2^{-m}$. For a conditional fair split at one digit the exact moment factor is
$$
 D_{p,r}=\frac p{4^r}\sum_{|j|\le r,\ p\mid j}\binom{2r}{r+j}.
$$
Expand the magnitude to power $2r$ and sum over the digit characters. The nonzero digit difference permutes the characters; Hölder on the $2r$ individual factors with arbitrary carry bounds each conditional match by $D_{p,r}/p$. The same split and Cauchy–Schwarz therefore give
$$
 B_n\le (2m)^{1/(2r)}(D_{p,r}/2)^{m/(2r)}. \tag{C}
$$
At $p=5,r=5$, $D=5(252+2)/1024=635/512$, so the asymptotic exponent allowing the displayed polynomial prefactor is $\log_5(1024/635)/30$. A clean estimate is $B_n\le 5^{-n/200}$ for $n\ge 300$:
it suffices that $(2m)^{20}635^{20m}5^{3m+2}\le1024^{20m}$ for $m\ge100$. Check the start and successive-ratio bound at 100; $(1+1/m)^{20}$ decreases. In particular for any such schedule the integral survivor set has dimension $\alpha=\log_5 2$ by the disjoint equal masses. At boundary $5^n$ there are exactly $2^n$ residues. R4-F §8 completion at $5^n\asymp X^{200/199}$ gives
$O(X^{(200\alpha-1)/199}\log(2X))$ integer starts in an interval of length $X$, already through that boundary: Fourier inversion and the geometric sum cost $O(2^n 5^{-n/200}\log(2\cdot5^n))$ besides the zero mode, increasing the fixed constant for small exponents. This uses exhaustion by the two simple residue roots, not just selected branches.


## Verification and scope

[EXACT COMPUTATION] From the repository root run `python3 -B theory-exploration/round6/r6-F/verify_r6_f.py` with assertions enabled. Only integer, finite combinatorial and rational computations are used. The initial run exited 1 in the no-hit comparison: the branch solver retained a lift modulo $17^{12}$ for forward division while the reference used $17^{11}$. Comparing both residues at the stated precision fixed the check, without removing the higher-precision inversion test. The corrected run, including the additional forced-letter test, exited 0.

* Switching: 1,536 paths, with direct inverse checks, last-hit derivative depths and no-hit counts; 1,288 forced-letter configurations (full product laws for short cases, selected patterns for longer ones) and two lacunary gap schedules.
* Arithmetic: 27 cumulative-sign laws including dyadic half-integral terms, 6,480 localized Taylor congruences and twisted fourth-moment checks. Adaptive two-bank enumeration for random widths one and two agrees with independent convolution, giving depth-seven match probability $354025/33554432$.
* Rank: 162 ramified residual chart tests, plus the missing direction for a subfield. This tests two small lattice models, not all extensions.
* Effectivity: 744 two-jet differences; outer collision masses through six letters $1/2,1/4,1/8,17/256,65/2048,513/32768$. The exact moment and the start and ratio inequalities for the $5^{-n/200}$ threshold pass. For the flat quartic at seven, 62 paired samples gave depths from three through seven, compared with the coarse $B_*=87472,\ b_0=3323936$. The verifier does not enumerate the huge guard or certify any compactness or asymptotic assertion.

[PROVED — PAPER] **Internal boundary.** R4-F §§2–7 and R5-F A–B supply the original history normalization, torsion obstruction, guarded collision argument, nonlinear affine-image principle and sparse direction induction. R5-F's final open question concerned schedules when (6) is possible. The finite-window uniqueness, alternating-bank estimate, depth-localized coset estimate, trial/chain argument, persistent sparse example, extension-field additive rank criterion and degree-based approximate symmetry bounds above are the claimed additions relative to those inputs. The near-quadratic estimate uses the older reflected mechanism with a new stability hypothesis and explicit constants. No claim is made for unrestricted dense graphs, arbitrary locally analytic patching in the finite-language theorem, or arbitrary infinite analytic alphabets.

## xhigh Recommendation

[OPEN] **Yes.** Target one question: can the spacing-independent term of (A) be improved to $C\exp(-cM(n))$ for all single-disk finite alphabets and uniformly positive Markov laws, or can one exhibit an obstruction to that bound? The lacunary example permits no superlinear universal saving in defect count. The loss in (A) comes from using either one dense chain or many separated trials, not multiplying their gains: conditioning on a later success can reveal the middle or the suffix used by an earlier collision estimate.

## Handoff Candidates

- [ ] [PROVED — PAPER] Finite-window rigidity and (A): check overlap uniqueness, end margins, and the small-count alternative to absorbing Markov group costs.
- [ ] [PROVED — PAPER] Two-bank moment (M) and localized run estimate (J): verify the exposed-prefix filtration, translated derivative coefficients and moment restricted to a frequency coset.
- [ ] [PROVED — PAPER] Affine survivor reduction (R) and the reflection energy: verify primitive-shell localization and the dyadic phase convention.
- [ ] [PROVED — PAPER] The $17$-adic three-type family, especially (F) and (G): check last-hit conditioning and compression, matched stretched exponents and the different rates with identical later defects.
- [ ] [PROVED — PAPER] Additive rank equivalence, finite lattice certificate and sparse rational graph consequence over finite extensions.
- [ ] [PROVED — PAPER] Degree-only approximate-symmetry guard and the stable two-jet family (C).
- [ ] [EXACT COMPUTATION] Reproduce the independent finite checks; do not treat them as a proof of decay.

