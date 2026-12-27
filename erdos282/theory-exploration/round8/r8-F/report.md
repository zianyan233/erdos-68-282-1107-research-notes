<!--
SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
-->

# R8-F — Rank of a surviving relation and transport of a primitive row

[PROVED — PAPER] **Results.** A gives an exact, projectively compatible rank-and-noise invariant on a triangular class, and a complexity obstruction even for two fixed laws on one fixed affine coding. B proves a single local-field theorem for arbitrary dimension, then verifies its hypothesis for adjacent tame inverse steps by one argument in both characteristics. C gives two different sources of row dispersion: a coupled cubic **common forward** with singular graph digits, and a noncommuting affine system with no curvature at all. A finite rotation example separates one-step invertibility from dispersion. The positive results concern these specified classes; there is no general equivalence between decay and derivative separation.

[PROVED — PAPER] **Conventions and dependencies.** Labels scope the following text until changed. The two inputs are sections A–C1 of `round7/r7-F/report.md` and the A1–C1.4 audit in `round7/r7-redteam/report_F.md` (paths relative to `theory-exploration/`). R7 (4), (7)–(12), (17), (19)–(20) are the comparison points. We do not use the red-team numerical experiments as lemmas. There is no machine-proof or external priority claim.

Write $\mathcal O$ for the integers of a complete discretely valued local field $K$, $\pi$ for a uniformizer, $k=\mathbb F_q$ for its residue field of characteristic $p$, $v(\pi)=1$. Use minimum valuation on vectors or series coefficients. $B_n$ is the maximum modulus of the expectation of an additive character on $(\mathcal O/\pi^n)^d$ nontrivial on the last layer. Thus Rajchman means $B_n\to0$, power means $B_n\le Ce^{-cn}$. A scalar character of conductor $n$ identifies all such vector characters with primitive rows $h$ via the dot product: every nonzero ideal of the scalar quotient contains the last layer, proving injectivity, then count. Primitive means at least one unit. Times start at 0, the last digit is $N=n-1$, and branches act outermost first.

## A. An exact obstruction in the distribution, not the local geometry

### A1. Projected bilinear rank

[PROVED — PAPER] Use $K=\mathbb F_2((t))$. Take two independent uniform streams $x,y$ (any fixed positive numbers of bits per time), and an independent stream of noise bits $z_i$ with $\Pr(z_i=0)=(1+\delta_i)/2$, $0\le\delta_i\le1-\epsilon$. Output the two plaintext streams and a third stream
$$
 u=Lz+c+Ax+Dy+\mathcal B(x,y).
$$
All linear maps are causal, $L$ unit lower triangular, and $\mathcal B$ is bilinear and causal: its sheet at $j$ only uses indices $\le j$. The constant and other linear terms may use the present. All arrays at precision $n$ restrict to the arrays at smaller precision (discard high outputs and pad lower sheets with zeros). This is a law on one boundary, not a new optimizer's choice of distribution at each shell. Uniformity of the two inputs and independence of noise are substantive hypotheses.

At each precision first apply $L^{-1}$ to the third stream. This and removal of affine terms are invertible affine maps preserving the filtration in both directions, so preserve $B_n$. Form the nested list of binary matrices $M_j$ of $(L^{-1}\mathcal B)_j$. Give a sheet cost $a_i=-\log_2\delta_i$, with $a_i=\infty$ for a fair bit. Compute the distance to older sheets in the following weighted rank problem:
$$
 D_n=\min_{S\subseteq\{0,\ldots,N-1\}}
 \left\{\operatorname{rank}_{\mathbb F_2}\left(M_N+\sum_{i\in S}M_i\right)
             +a_N+\sum_{i\in S}a_i\right\}.
 \qquad \boxed{B_n=2^{-D_n}} \tag{A1}
$$
In particular the invariant uses row reduction, subset addition and probabilities, no convolution powers, matching or character evaluations. The rank term measures the number of independent plaintext constraints a surviving relation imposes; the cost measures how much independent noise must survive to implement that relation. Arbitrary sums matter, not just pairwise coincidence of sheets. Changes of bases on either input preserving the uniform law and filtration do not change these ranks. The minimum need not be cheap.

Indeed a primitive test missing the newest third bit vanishes by the fresh uniform plaintext. For one using that bit and older bits $S$, independence gives exactly the indicated noise factor; the remaining signed average has exponent $x^T M y+b^T x+d^T y$. Summing in $x$ forces $My=b$, of mass at most $2^{-\operatorname{rank}M}$, and equality is attained with $b=d=0$. This proves (A1), including infinite costs. Consequently divergence of $D_n$ is exactly Rajchman, positive $\liminf D_n/n$ exactly power, a bounded subsequence exactly failure of Rajchman, and every pointwise logarithmic rate is given without a loss of constants.

[PROVED — PAPER] **Dynamical realization and entry.** For one bit per stream, put $X=\sum x_i t^i$, similarly $Y,Z$. A polynomial branch with independent letter $(a,b,c)$ at time $i$ is
$$
 (X',Y',Z')\longmapsto
 (a+tX',\,b+tY',\,c+tZ'+t\,G_{i,a,b}(X',Y')) .
$$
Take $G$ bilinear in the two augmented inputs $(a,X'),(b,Y')$, with integral coefficients. The scaled map has unitriangular linear part and an integral triangular inverse. The contributions are causal: e.g. a contribution $t^{i+1}X'Y'$ at $j$ uses original indices at most $j$ and can involve the present if the other tail index is zero. A factor $t$ on every term involving either tail makes the sheets strictly past; this is optional because when the newest third bit is omitted only older sheets occur. The branch need not have affine formal reduction after scaling in this general triangular model, unlike the class used in B.

The sheets are obtained by adding these transported contributions and the **entry** polynomial before taking rank. In original coordinates one may use $C_i^{-1}w_i C_{i+1}$ for any fixed list of invertible analytic isometries with analytic inverses; the intervening charts cancel, and one must evaluate the outside map relative to $C_0$, requiring the resulting output to have the displayed form. For example with $G=0$, $\delta_i=1/2$, identity entry gives $D_n=1$. Entry $(X,Y,Z+tXY)$ gives $D_n=n$: the newest sheet on indices $0,\ldots,N-1$ is anti-diagonal with ones, older sheets lie strictly on one side, and the remaining row and column vanish. The control words and their affine normalized charts are identical. Conversely take $G_{a,b}=(a+tX')(b+tY')-tX'Y'$ at every time. The recursion telescopes to $Z+tXY$, so the same incoming shear cancels the accumulated sheets in characteristic two and restores $D_n=1$. Constancy or smallness of a normalized derivative alone does not decide (A1). This gives separate roles to history, entry, resonance, chart degeneracy, projective consistency and probabilistic cancellation.

### A2. A finite alphabet that needs unbounded memory

[PROVED — PAPER] Take $G_{i,a,b}=g_i ab/(1-t)$, $g_i\in\{0,1\}$, with identity entry. Call $i$ a read if $\delta_i=1/2$, otherwise use a fair noise bit. Every branch is now affine. Equivalently these are scalar similarities on $\mathbb F_8[[t]]$ by grouping the three coordinates in a residue basis; no multiplicative compatibility of that grouping is needed for additive characters. Distinct digits give disjoint balls and every letter probability is at least $1/16$. These branch systems need not invert a single restricted forward. We distinguish that restriction below.

Write $G[l,r)=\sum_{l\le i<r}g_i$. Off reads $D_n=\infty$. At a read $N$ with previous read $J$,
$$
 D_n=\min\{1+G[0,N),\ 2+G[J,N)\}. \tag{A2}
$$
Omit the second alternative if no such $J$ exists. Indeed the sheet at $j$ is diagonal with entries $g_i$ for $i<j$. Any nonempty older selection leaves the segment from its latest read through $N-1$ untouched, and selecting just $J$ cancels everything earlier. Even one extra noisy bit can therefore erase an arbitrarily long nonlinear history. With $g_i=1$ always, there is just **one branch list and two fixed strictly positive product laws**. For infinitely many reads, Rajchman is equivalent to successive gaps tending to infinity; power is equivalent to their ratios to the later read time having positive lower limit. Finitely many reads give eventual zero. For $J\ge 1$ the second alternative realizes the minimum, including a possible tie.

[PROVED — PAPER] **Complexity theorem.** With $g_i=1$, on binary law schedules with the product topology, Rajchman is $\Pi^0_3$-complete and power is $\Sigma^0_2$-complete under continuous reductions from Cantor space. Here the classes mean countable intersections of countable unions of closed sets, and countable unions of closed sets, respectively. Upper bounds follow from the finite-prefix tests $D_n\ge k$ eventually for every integer $k$, and $D_n\ge n/k$ eventually for some $k\ge1$. These upper bounds apply to any fixed finite alphabet with shell laws determined by finite prefixes.

For hardness write a general first-class test as $\forall i\,\exists j\,\forall l\ C_{ijl}$ with clopen tests (a closed set is the intersection of its finite-prefix neighborhoods). Initialize $t_i(0)=1$ for every row before stage $s=1$. For row $i$ at each stage $s\ge1$ track as $t_i(s)$ the least $j\le s$ surviving $l\le s$, or $s+1$ if absent. It is nondecreasing and eventually constant exactly when that row succeeds. Let $k_s$ be the least $1\le i\le s$ whose tracker increased since the previous stage, or $s+1$ if none. Then $k_s\to\infty$ exactly on success of all rows. Start with a read at time 1 and append gaps $k_s$. This is continuous, since every stage uses finitely many clopen tests and gaps are positive. For the second class take one row only, with tracker $j_s\ge1$ (index witnesses from 1). From a read at $m\ge1$ append gap $\lceil m/j_s\rceil$. Its ratio to the new time stays bounded below if the tracker stabilizes and tends to zero otherwise. This proves both reductions without a hierarchy assumption.

Neither language is even recognizable by a nondeterministic finite-state Büchi automaton. Intersect with the condition of infinitely many reads (track the two recurrent visits by a cycling flag). Each intersection is nonempty, e.g. reads at powers of two, but contains no ultimately periodic word. A nonempty Büchi language contains one by repeating a return path to a recurrent accepting state. This excludes fixed-window rules with finite-state aggregation, not rules allowed unbounded counters. Even all limiting finite-block frequencies together with recurrent blocks up to any prescribed length fail: after a common starting read use gaps $2^j$, $j+1$, or a fixed large gap alternating with $2^j$ (for the last comparison restrict tested block lengths to below that fixed gap). All have zero read density, and for any prescribed window bound the gaps can all start above it. They give power, Rajchman without power, and non-Rajchman respectively. For the first two the recurrent languages coincide at **all** lengths. In particular the distinction between power and slower decay is not encoded even by all those recurrence and frequency data.

[PROVED — PAPER] **Within the common-forward restriction.** R7-F (15)–(17) and its audited star criterion alone already give $\Sigma^0_2$-complete power on a fixed star start with separated binary exceptions: power iff the lower exception density is positive. For the one-row tracker append at stage $s$ a block of length at least $s$ times the previous total length plus $2s$, placing exceptions every $2j_s$ positions starting at the second position of the block (take a multiple of $2j_s$, with two ordinary positions initially). Bounded trackers give bounded gaps; unbounded trackers give endpoint densities tending to zero. The finite-prefix upper bound applies as above. For Rajchman the unrestricted time-dependent positive-law common-forward model already realizes the first reduction by R7's all-W basis: use full digits with bias $\delta_i=2^{-k_{i+1}}$ at zero-based time $i\ge0$. The primitive maximum is exactly $B_n=\delta_{n-1}$. This latter reduction uses infinitely many probability values; we do **not** infer finite-law common-forward $\Pi^0_3$ hardness from it.

## B. A common local-field theorem

### B1. Escape on singular trees

[PROVED — PAPER] A full-span tree in $\mathcal O^d$ has, in each occupied ball, conditional next digits of mass at least $\beta$ on a set affinely spanning $k^d$ **over $\mathbb F_p$**. Extra digits are allowed. Coordinates in a depth-$l$ ball are obtained by subtracting a center and dividing by $\pi^l$. This condition survives all invertible affine residue changes. It does not imply a single uniform coordinate conditional on the others.

**Escape lemma.** Let integral restricted series $f$ in $d$ variables have coefficient order $\le Q$, and after dividing by that order's power of $\pi$, reduction of total degree $\le D$. Uniformly for such nonzero series and full-span laws,
$$
 \Pr\{v(f(Y))\ge w\}\le C e^{-cw}. \tag{B1}
$$
Constants depend only on $K,d,\beta,Q,D$. The statement for a vector requires only one such component, which may depend on the comparison.

First, no nonzero polynomial over $K$ vanishes on an entire infinite spanning subtree. Otherwise choose a vanishing polynomial of least degree. At every path point $x$ of this subtree and arbitrarily deep levels $l$, the differences $(y-x)/\pi^l$ to paths in that ball include $d$ vectors independent modulo $\pi$. Taylor expansion at $x$ shows the gradient is zero: after clearing coefficients its products with these vectors are $0\bmod\pi^l$, and the matrix is invertible. Thus all partials vanish as polynomials by minimality. In characteristic zero this is impossible. In characteristic $p$ write the polynomial as $\sum b_j P_j^p$ using a basis of the finite span of its coefficients over $K^p$. The $b_j$ are independent over $K^p$, so each $P_j$ vanishes, again impossible. This is the only algebraic repair needed for inseparability in this argument.

For polynomials of degree $\le D$ with integral coefficients and at least one unit, some fixed $L\ge1$ always supplies a depth-$L$ descendant on the spanning subtree where the polynomial is nonzero modulo $\pi^L$. Otherwise take counterexamples with $L\to\infty$, extract coefficient limits by compactness and identical trees through each fixed depth by diagonal selection. Every path in the limiting spanning tree would be a zero of the limiting unit-norm polynomial. The descendant has conditional mass $\ge\beta^L$ by choosing the heavy children throughout.

After dividing $f$ by its content, translate to any center $b$ and dilate by $\pi^s$. Translation preserves the top homogeneous part of the reduction, so the new coefficient order is at most $Ds$. Terms of degree $j>D$ after renormalization have order at least $1+(j-D)s$, by integral binomial expansion. For $s\ge L$ the normalized series thus agrees modulo $\pi^L$ with a unit-norm polynomial of degree $\le D$. In every such ball with $Q+Ds+L\le w$, a conditional fraction at least $\beta^L$ escapes. Iterate in blocks of length $L$, starting at $s=L$; for $D=0$ the normalized reduction is already a nonzero constant. This proves (B1). No scalar line slicing or assumption about smooth zero sets was used.

### B2. Tangent transport, cancellation and count scale

[PROVED — PAPER] Take a finite family of width-one types with branches $w=b+\pi U$, $U$ an integral restricted vector series with **formal** affine invertible reduction. Distinct branches of a type have distinct residues and these affinely span $k^d$ over $\mathbb F_p$. Branch selection is a time-inhomogeneous Markov chain with initial and transition probabilities $\ge\beta$. Types are scheduled deterministically. Allow an outside output of the same admissible form as $U$. Such $U$ are isometries onto the disk by the invertible affine part and contraction of the remainder. For a word $P$, write
$$
 P(x)=P(0)+\pi^{|P|} A_P H_P(x),\qquad
 A_P=\pi^{-|P|}DP(0),\quad H_P(0)=0,\quad DH_P(0)=I .
$$
An output counts as length zero. The scaled derivative $J_P=\pi^{-|P|}DP$ has invertible constant reduction. A word maps the disk onto one depth-$|P|$ ball. The induced code and every admissibly transformed fresh suffix have the full-span property: a lower prefix identifies letters and the next residue is changed by an invertible affine map. The $H_P$ for pure words have compact closure $\mathcal H$: for an older admissible normalized map through a common suffix $P$, Taylor expansion at $P(0)$ gives
$$
 H_{\mathrm{older}\circ P}\equiv H_P\pmod{\pi^{|P|}}
 \quad\text{in coefficient norm}. \tag{B2}
$$
Indeed terms of order at least two retain at least this much precision after division, and the linear matrix cancels in normalization. Extract constant inner suffixes of each fixed length, or a bounded-length subsequence.

**Row separation condition.** For each good type block of a fixed bounded length and every $H\in\mathcal H$ there are two word choices $W,W'$ of that block such that
$$
 u J_{H\circ W}(x)-u' J_{H\circ W'}(x)\not\equiv0
 \quad\text{for every pair of primitive rows }u,u'. \tag{B3}
$$
This tests intersection of two families of analytic rows, not invertibility of a difference at a point. The rows are allowed to be different because the earlier pasts need not agree. If $m$ good starts have blocks contained in the first $\lfloor n/4\rfloor$ letters, then
$$
 \boxed{ B_n\le C\exp(-cm). } \tag{B4}
$$
Constants are uniform in the schedule, admissible output and law with fixed data. Section C2 uses the same moment inequality for affine systems in which (B3) fails identically.

**One moment estimate over all fields.** Let $\eta$ be any full-span suffix law, hats using a fixed primitive character and probability normalization. For some $\theta<1$ depending only on $q,d,\beta$,
$$
 \sum_{b\bmod\pi^w}|\widehat\eta(b)|^{2r}
 \le (1+(q^d-1)\theta^{2r})^w . \tag{B5}
$$
The sum is over rows. The variance identity and full span give modulus $\le\theta$ for every nontrivial one-digit character at every conditional digit. By orthogonality the left side is $q^{dw}$ times the probability that two sums of $r$ independent samples match. Given all individual lower digits with a match so far, the next constraint is a fixed translated equality in $k^d$: choose lifts of the lower residues, subtract the sums, divide by the current power of $\pi$ and reduce. This fixes the carry without any splitting of the additive group. Inverting on $k^d$ gives the factor $q^{-d}(1+(q^d-1)\theta^{2r})$. Iterate. Equal characteristic permits carry-free coefficient lifts; mixed characteristic does not require them. Full span is sufficient, not claimed necessary in mixed characteristic.

**Common-middle inequality.** Use an outer word $P$ of length $a$, including the output, $n-a\ge2w$. Reveal information on the outer random source so that the last state is fixed, then draw $P,P'$ independently conditional on this reveal. Use one common future, with middle word $V$ of length $n-a-w$; let $Y$ be the infinite future point just after $P$. Put
$$
 \Gamma_h=\Pr\{hJ_P(Y)=hJ_{P'}(Y)\bmod\pi^w\}.
$$
For any primitive $h$ the original coefficient $Z_h$ satisfies
$$
 |Z_h|^{2r}\le (1+(q^d-1)\theta^{2r})^w\Gamma_h. \tag{B6}
$$
Indeed $Y\equiv V(0)\bmod\pi^w$. Expand $P$ about $V(0)$: the error has valuation at least $a+2(n-a-w)\ge n$. For fixed reveal and $V$, the fresh law is that of $H_V$ of the suffix, the test row is $hJ_P(V(0)) A_V$ modulo $\pi^w$, and the constant phase can be discarded by the triangle inequality. If the row distribution is $\nu$, Jensen at power $r$, then Cauchy–Schwarz, bounds the $2r$ power by $\sum\nu^2$ times (B5). Right multiplication by $A_V$ is bijective. Average by Jensen. More generally a common future law independent of remaining choices suffices. Thus any uniform $Ce^{-cw}$ collision estimate gives power on scale $w$ by taking $r$ sufficiently large and fixed.

**How to obtain (B4) without conditioning on a last disagreement.** By compactness of primitive rows and continuity, (B3) supplies a common coefficient order bound $Q$ and a reduction-degree bound $D$ for at least one component of every comparison for the chosen pair. More explicitly, the vector series form a compact nonzero family for fixed $H$ and the chosen pair. Its norm has positive minimum and its coefficient tails tend to zero uniformly. The same bounds persist for histories in a sufficiently small neighborhood on **either** side; take a finite cover of $\mathcal H$ and the finite type list. Put a common prescribed guard of $g>Q$ letters immediately before a tested block. For the normalized guard $H_G$, choose the witnessing pair attached to a finite-cover ball $B(H^{(i)},|\pi|^{Q_i+1})\ni H_G$. By (B2) both actual histories are within $|\pi|^g$ of $H_G$, hence in that same ball by ultrametricity. Thus $(Q,D)$ transfers directly to both histories: coefficient errors have order at least $g$, including after differentiation and substitution of the scaled derivative of a word. The two matrices $A$ of the histories are absorbed into the two primitive rows. This works for arbitrary earlier outputs.

For $m=0$ simply use $B_n\le1$. For $m>0$ take $a=\lfloor n/4\rfloor$, $w=m$. Trim up to $L_{\max}$ candidate start positions at the right end of $[0,a-1]$ to leave room for the one-letter buffer even when good-block lengths vary. Greedily pack disjoint slots consisting of guard, tested block and **one following buffer letter** in the outer interval. There are $s\ge c_0m-C_0$ and $s\le m$ slots: lengths are bounded and each selection rules out boundedly many starts. Small $m$ is absorbed into $C$.

At each time generate an independent random function from previous state to next state with the prescribed transition marginals. Reserve a tagged constant function for each possible next letter with mass $\beta/2$, and realize the remaining row marginals, after normalization, by a product of row choices. Include the initial law with a dummy predecessor. In a slot call it success if all seeds are the reserved constants spelling the prescribed guard, one of the pair, and a prescribed common buffer. Reveal success but not which of these two lists occurred; reveal every seed of a failure and every exterior seed. The last state is fixed, because the buffer resets the state after either successful choice. Successful alternatives are fair and independent. In the twin experiment the **pairs of seed lists** are independent across slots; the probability of no differing list is at most $(1-\rho)^s$ for fixed $\rho>0$ (one half the minimum success probability).

On a last differing slot all letters from the common buffer onward agree. Cancel the invertible scaled derivative of this entire common continuation in the congruence defining $\Gamma_h$. What remains is exactly a comparison through the differing block evaluated at the first path's point immediately after it, including the buffer. For an upper bound, sum over possible slots, retain the disagreement there, and **erase the requirement of equality at all later slots** in this new single-path test. This is an inclusion of events, not a claim about a conditional law. Given seeds through the slot, the first path after its fixed buffer has the ordinary Markov law: integrate later seed pairs with no constraints, using their first marginals. The common infinite future can throughout be generated by independent future random functions starting from the first endpoint (both endpoints agree even off the last-disagreement event). Thus no future bias was introduced. For (B1) the fixed buffer costs at most $\beta^{-1}$ by conditioning an ordinary continuation on one specified letter. Consequently
$$
 \Gamma_h\le(1-\rho)^s+C s e^{-cw}.
$$
Equation (B6) proves (B4). This seed construction replaces the second disintegration in R7 for equal widths. Erasing the diagonal **before** cancellation would not justify the bound. It also explains why a small count need not pay for the entire intervening span.

### B3. A characteristic-free algebraic certificate: two tame steps

[PROVED — PAPER] In dimension one let T be the common forward $G(x)/\pi$ with $G\in\mathcal O[x]$, $\deg G=\deg\bar G=d_0\ge2$, $p\nmid d_0$, and at least two selected simple residue roots, affinely spanning $k$ over $\mathbb F_p$. Use any finite list. **Every adjacent T,T block satisfies (B3) over every $K$ above.** In particular any all-T switching has power decay, and other full-span width-one types may be interspersed at the count cost (B4). No coefficient field inside $\mathcal O$, and no nonvanishing second derivative, is required.

Use subscripts 0 and 1 for the two polynomials, degrees $d_0,d_1$. Simple roots lift by successive digits and the inverses are $\phi_b(\pi x)$ with $G_0(\phi_b(Z))=Z$ and $\phi_b\in\mathcal O[[Z]]$ of unit linear coefficient, similarly for $G_1$. If (B3) fails for $H$, then all scaled word derivatives are proportional. Fix two distinct second roots $\alpha,\gamma$. For every first root $b$ put
$$
 F_b(Z)=H'(\phi_b(Z))\phi_b'(Z),\qquad
 \bar F_b=\bar\phi_b'.
$$
Substitution here is legitimate by uniform approximation of $H'$ by polynomials. Comparing the two final choices gives a unit $c_b$ with
$$
 F_b(\pi y)G_1'(x)=c_b F_b(\pi x)G_1'(y),\qquad G_1(y)=G_1(x) \tag{B7}
$$
on the paired balls $x\equiv\alpha,y\equiv\gamma$. We need the *same* branch at infinity for all $b$.

**Transfer through a residue factor.** Enlarge the residue field by a finite extension containing the $d_1$-st roots of unity if needed. This can be done by adjoining a root of a monic lift of a residue irreducible polynomial: the finite free ring is complete, has field reduction, and every element after stripping its common $\pi$ power is a unit by geometric inversion. Denote the enlarged residue field still by $k$. Use the $\pi$-adic completion $R$ of $\mathcal O[x]$ localized at the polynomials with nonzero reduction. This is a complete valuation ring with residue $k(x)$: extract the minimum coefficient valuation of the numerator before localization. In $R[Y]$ make $G_1(Y)-G_1(x)$ monic by a constant unit. The reduction is separable in $Y$ since $x$ is transcendental and $\bar G_1'$ is nonzero. Choose the irreducible residue factor $P$ of the germ through $(\alpha,\gamma)$. It is not $Y-x$. Lift the factorization into $P$ and its complement to monic factors over $R$: recursively correct the product modulo each next power using Bézout for the coprime reductions, with corrections of degrees below the respective factors. Write $\widetilde P$ for the lifted factor.

For precision about this transfer, use the complete rings
$$
 S_u=\varprojlim_m(\mathcal O/\pi^m)((u)),\qquad
 S_z=\varprojlim_m(\mathcal O/\pi^m)((z)).
$$
They have field reductions and kernel of reduction generated by $\pi$ (divide coefficients compatibly); their elements can have increasingly long principal parts at higher precisions. Map $x$ respectively to a lift of $\alpha$ plus $u$, and to $z^{-1}$. Both maps extend from the localization to $R$ since nonzero residue polynomials go to units. At the first point the paired branch is the unique integral formal lift $y\in\mathcal O[[u]]$ through $\gamma$ by the unit derivative. Equation (B7) holds there: substitute $u=\pi v$ to get a zero restricted series on the disk, and this substitution is injective. A nonzero one-variable series cannot vanish on the disk by the lowest term near zero. The reduction of $y$ belongs to the chosen factor, hence $\widetilde P(y)=0$ since the complementary factor is a unit. Thus $R[Y]/(\widetilde P)\to S_u$ is injective: it is injective modulo $\pi$ by irreducibility, and the source is finite free and separated. Both sides of (B7) belong to that finite free algebra, by convergence of the $\pi$-scaled substitutions. So (B7) holds in it.

At infinity, putting $Y=z^{-1}T$ and multiplying the equation by $z^{d_1}$ gives at $z=0$ a unit times $T^{d_1}-1$. All residue roots are simple and lift uniquely to $\mathcal O[[z]]$. These account for every residue branch at infinity; pick one on $P$, with leading ratio $\zeta\ne1$ (ratio one gives $Y=x$). Again the complement is a unit in $S_z$, so this maps the same algebra to $S_z$. We now have $y=x(\widetilde\zeta+O(z))$ with integral coefficients, $\widetilde\zeta\bmod\pi=\zeta$. This replaces coefficientwise lifting in a field of constants, which would not be available in mixed characteristic.

In (B7) reduce modulo $\pi^{j+1}$ and take the coefficient of $x^{j+d_1-1}$ at infinity. Terms of $F_b$ above index $j$ disappear by valuation, those below by pole order. Cancel $\pi^j$ and the common leading derivative coefficient to obtain
$$
 [Z^j]\bar F_b\cdot\zeta^j
 =\bar c_b\,[Z^j]\bar F_b\cdot\zeta^{d_1-1}.
$$
The index zero fixes the scalar. Hence $\bar\phi_b'(\zeta Z)=\bar\phi_b'(Z)$ for every selected $b$.

**Residue contradiction.** Over an algebraic closure put $P_0=\bar G_0$, $y=\bar\phi_b(\zeta P_0(x))$ as a germ at $b$. Then $P_0(y)=\zeta P_0(x)$, $dy/dx=\zeta$, and critically $P_0'(y)=P_0'(x)\ne0$. Both polynomial identities hold on every conjugate. At infinity every conjugate has at most a simple pole by the same simple-root calculation with leading ratios $\omega^{d_0}=\zeta$. Differentiating the conjugate identities shows that after subtracting $\zeta x$ its derivative is zero, excluding a simple pole even in characteristic $p$. The difference is integral over the polynomial ring, so its monic minimal polynomial has polynomial coefficients (the polynomial ring is integrally closed by the coprime denominator test); they are bounded at infinity and thus constant. The difference is constant. It follows that
$$
 P_0(\zeta x+(1-\zeta)b)=\zeta P_0(x).
$$
Two distinct $b$ give a nonzero translation preserving $P_0$, impossible in degree $d_0-1$ of the difference because $p\nmid d_0$. This proves the certificate. Full reduction degree prevents extra pole terms, and primeness to $p$ is used at both simple leading equations and at the final translation. This is one transfer proof, not a deduction of characteristic zero by identifying the two integer rings.

### B4. A strict boundary at the very same forward polynomial

[PROVED — PAPER] Take $q>2$ and **all roots** of $W=(x^q-x)/\pi$, with the same width and digit hypotheses. In mixed characteristic all-W has power for every admissible entry and positive Markov law. In equal characteristic identity entry and a fixed positive independent law can have $B_n=\delta>0$ on every shell.

For mixed characteristic put $e=v(q)$. The scaled inverse derivative is $1/(q w(x)^{q-1}-1)$, constant modulo $\pi^{e+1}$ as a function of $x$ in coefficient norm, since $w(x)\equiv b\bmod\pi$. After a fixed word of $e+1$ W letters, the older derivative evaluated on that word is also constant to that precision. Thus for the normalized past $A$ through this word, $A'\equiv1\bmod\pi^{e+1}$. Append either root 0 or 1. Before the final dilation the two derivative series are $A'(\phi_b(Z))\phi_b'(Z)$ with
$$
 \frac{\phi_b''(0)}{\phi_b'(0)}
 =-\frac{q(q-1)b^{q-2}}{(qb^{q-1}-1)^2},\qquad b=0,1.
$$
Their linear coefficients divided by their constants differ at order exactly $e$, unchanged by the $A'$ factors. After $Z=\pi x$ the order is $e+1$, so the derivatives cannot be proportional. This witnesses (B3) for a block of $e+2$ letters and proves the assertion by (B4).

In equal characteristic $L(x)=-\sum_{j\ge0}(t x)^{q^j}$ with $\pi=t$ gives branches $b+L(x)$. The code is $\sum_i L^{\circ i}(b_i)$; $L^{\circ i}(1)$ form a triangular $\mathbb F_q$ basis at each precision with diagonal $(-1)^i$. Under $(1-\delta)\mathrm{Unif}(k)+\delta\delta_0$, $0<\delta<1$, every nontrivial digit test has mean $\delta$. A primitive character uses the last coordinate, and using just it attains $\delta$. At $\delta=0$ the same maps give Haar. The polynomial is separable with wild degree at infinity; all branch derivatives coincide and an additive translation kernel survives at every length. In characteristic zero no nonconstant polynomial has a nonzero translation period by its next-to-leading coefficient. Ordinary nondecay itself is not exclusive to characteristic $p$.

[PROVED — PAPER] **Other boundaries.** Frobenius has zero derivative and multiplies difference valuations by $p$; no analytic right inverse exists by the chain rule. But the separable $x^{p+1}-2x^p+x$ at $0,1$ over $\mathbb F_p$, $p$ odd, has identically zero second derivative and simple roots there. B3 still applies to its repeated forward divided by $t$. Thus neither vanishing second jets nor separability alone decides power. Over $\mathbb F_{p^f}((t))$, $f>1$, use just digits in $\mathbb F_p$ in the W basis: a last-coordinate functional annihilating that subspace gives $B_n=1$. This is why the digit proof needs additive span, not just a nonzero vector over the residue field. In mixed characteristic the last layer is still elementary abelian, while the full quotient can have larger exponent. These are different claims: (B5) handles carries in either case; extending it to deficient one-layer span by longer blocks needs additional hypotheses.

## C. Two-dimensional benchmarks

### C1. Coupled inverse branches with no scalar analytic coordinate

[PROVED — PAPER] Over $\mathbb Z_{17}^2$ set
$$
 g(s)=s^3-s,\qquad B=\begin{pmatrix}1&1\\1&2\end{pmatrix},\qquad
 T(x)=17^{-1}B^{-1}\binom{g(x_1)}{g(x_2)}.
$$
Select only the three inverse balls with residues
$$
 a=(0,1),\qquad b=(1,0),\qquad c=(-1,-1).
$$
They form a graph over **either** coordinate, with affine determinant $-3$. For every positive time-varying Markov law as above and every admissible output, there is power decay simultaneously in **all** primitive directions.

Indeed the inverses are $w_r(y)_i=\phi_{r_i}(17(By)_i)$, where $g(\phi_s(Z))=Z$ and $\phi_s(0)=s$. Put
$$
 u_s=\frac1{3s^2-1},\qquad v_s=-\frac{6s}{(3s^2-1)^3}.
$$
For any normalized history $H$, $DH$ reduces to $I$, so $DH(w_r(y))$ is constant modulo $17^2$ as a series in $y$ (every positive coefficient has the extra factor 17 from the argument). Therefore for a primitive row $\lambda$, the constant of $\lambda J_{H\circ w_r}$ modulo 17 is $\lambda\operatorname{diag}(u_{r_i})B$. Its linear part divided by 17 modulo 17 is the row of linear forms
$$
 \lambda\operatorname{diag}\big(v_{r_i}(By)_i\big)B.
$$
Compare $a,b$ with possibly different primitive rows $\lambda,\mu$. If constants agree modulo 17, then $\lambda_i u_{a_i}=\mu_i u_{b_i}$ there. If linear parts also agree after division, $\lambda_i v_{a_i}=\mu_i v_{b_i}$. At each index exactly one of the two $v$'s is zero modulo 17 and both $u$'s are units. Thus both rows would vanish, a contradiction. This proves (B3) at every letter and hence the theorem. Only one of the three pairs is needed. The argument uses the whole primitive row even for a test initially supported on one coordinate.

**Why this is not coordinatewise.** The fixed point of $w_c$ exists by contraction. The normalized differential there reduces to $B/2$; the discriminant of $B$ is 5, nonsquare modulo 17. There is no left eigenline over $\mathbb Q_{17}$: scale a putative eigenrow to be primitive, so the eigenvalue is a unit and reduction would give an eigenline. A scalar analytic submersion $f$ intertwining the branch with a scalar analytic map would supply exactly such a row by differentiation at the fixed point. Even an identity of restricted intertwining functions only on the coded support must hold on the disk by (B1) applied to the difference after clearing denominators. In particular no analytic change into coordinate factors of this kind exists. Moreover, conditioning one current digit on the other leaves **no** choice. Neither marginal decay nor conditional application of a one-coordinate digit theorem proves the joint estimate. The proof replaces both by full-tree escape and row comparison. It does not exclude arbitrary nonanalytic symbolic recodings.

### C2. A curvature-free source of row dispersion

[PROVED — PAPER] For an affine word with letters $x\mapsto b_j+\pi A_j x$, $A_j\in\mathrm{GL}_d(\mathcal O)$, write $A_U$ for the ordered product. Here is another sufficient criterion, not a special case of (B3). Suppose for every two distinct length-$l$ strings
$$
 v(\det(A_U-A_{U'}))<w_l,\qquad 1\le w_l\le C_1 l+C_1. \tag{C1}
$$
With the full-span digit and positive Markov hypotheses there is power decay for every admissible analytic output. Take $l$ a small fixed proportion of $n$ (rounded down) with $l+3w_l\le n$ for large $n$. Pin a prefix of length $w_l$ and expose the last state of the following $l$ letters. Use (B6) with $a=w_l+l$, $w=w_l$. The output derivative is frozen modulo $\pi^w$ by the pinned prefix; it and the prefix matrix send the test to a common primitive row $h_0$. A collision would give $h_0(A_U-A_{U'})=0\bmod\pi^w$. The adjugate forces determinant valuation at least $w$ unless the strings coincide. The maximum conditional word probability is at most $\beta^{-1}(1-\beta)^l$, since the final state has probability at least $\beta$. This bounds the collision; choose $r$ in (B5) large enough compared with $C_1$. In contrast, constant derivative matrices always violate (B3) since one can adjust the second row. What matters here is exponential dispersion of long products acting on **one common incoming row**.

**Explicit realization.** Take $p=17$, digit vectors $(0,0),(1,1),(2,3)$, and the three Hamilton quaternions
$$
 1+2\mathbf i,\quad 1+2\mathbf j,\quad 1+2\mathbf k
$$
as matrices. Use $\mathbf i=\operatorname{diag}(s,-s)$ with $s^2=-1$, $s\equiv4\bmod17$ (simple-root lifting), $\mathbf j=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$, $\mathbf k=\mathbf i\mathbf j$. They satisfy the quaternion rules, and the determinant of a represented quaternion is its sum of four squared coefficients. Each generator has determinant 5. The digit determinant is 1.

To prove freeness at equal length, reduce the **integer quaternion coefficients** modulo 5 and use the same representation with $s=2$ there, not a reduction of 17-adic numbers modulo 5. The three rank-one image lines have slopes $\infty,3,4$; the kernels have slopes $0,2,1$. No image is a kernel. Every nonempty product remains rank one with image identifying its first letter. Equal integer products have the same first letter, which cancels over the rational quaternions by conjugation divided by 5. Induction proves the claim. Thus the determinant of a difference is a positive integer bounded by $4\cdot5^l$ by the Euclidean triangle inequality and multiplicativity of the norm. This is $<17^{l+1}$, proving (C1) with $w_l=l+1$. The matrices have no common eigenline even over an algebraic closure of characteristic zero: the first generator forces a coordinate axis and the second preserves neither. The example is an affine branch system, not asserted to have a single polynomial forward.

### C3. What fails in naive matrix tests

[PROVED — PAPER] **Even all one-step differences invertible, full span and irreducibility do not suffice.** At $p=19$ take the same three digit vectors as in C2 and matrices $I,R,-I$, with $R(x,y)=(-y,x)$. All pair differences have determinant 2 or 4, and $R$ has no eigenline over $\mathbb Q_{19}$ since $-1$ is nonsquare modulo 19. But products lie in a group of order four. Each coordinate of every length-$n$ center has an integer representative of magnitude $\le3(19^n-1)/18$, by expanding the word using signed permutations. At row $(1,0)$ the real part is at least $\cos(2\pi/6)=1/2$ for **every** law. Thus one-step pairwise invertibility cannot replace either (B3) or (C1).

[PROVED — PAPER] **Nonconstant full-rank Jacobians and good marginals do not suffice.** Take any scalar all-T example from B3 over $\mathbb Z_{17}$ with output $X$, e.g. $g(s)=s^3-s$ at $0,1$. Independently code $Y$ by digits $0,1$ via $y\mapsto b+17y$. The product branches have invertible scaled Jacobian with nonconstant determinant, the digit rectangle spans, and the output $(X,X+Y)$ has two power-decaying marginals by independence. Yet the primitive row $(-1,1)$ sees only $Y$, with projection at numerator one at least $\cos(2\pi/16)$. If instead $Y=0$ deterministically, the output is supported on the invariant diagonal and this modulus is exactly one. The latter variant deliberately drops span. Full span excludes exact polynomial support by B1, but the rectangle shows that even this exclusion alone is insufficient. One must test for an **arithmetic factor** in each direction, not merely for containment in a variety.

## Verification and scope

[EXACT COMPUTATION] From the project root, `python3 -B theory-exploration/round8/r8-F/verify_r8_f.py` exited **0** with assertions enabled. Only standard-library integer and rational arithmetic is used. The following are finite identities, not numerical estimates of asymptotic decay.

* **A.** 516 shell comparisons through depth four: an integer Walsh transform of the entire weighted output histogram versus binary elimination and the noise cost. These include all pairs of gate and read masks in (A2), a quadratic entry, and a cross-time term. The test also checks the zero primitive modes missing the last output bit.
* **B.** For $x^4-2x^3+x$ modulo 3 the two first odd inverse-derivative witnesses both occur at order 3 despite zero second derivative. For $x^3-x$ at precision six the cross-product comparison of reciprocal scaled derivatives at 0 and 1 after a common guard vanishes in equal characteristic, and has orders 2 and 3 for $\pi=3$ and $\pi^2=3$ respectively. The finite-ring test initially exited 1 with an index error writing a carry beyond a short input's scratch array; the array now includes the ramification offset. No precision was dropped.
* **B, probability.** The two-slot seed enumeration gives retained mass $15/256$ versus $1/16$ after erasing the later equality; the unrestricted first marginal is checked separately. Nine depth-four vector sum moments on a sheared ternary triangle obey (B5) with $\theta^2=1/3$. At $r=3$ the values in the same three ring regimes are $97945/59049,\ 872777/531441,\ 867347/531441$. The carry changes the value, not the proof.
* **C.** Of 82,944 pairs of primitive residue rows, 288 match at the cubic constant term and all 288 split at the linear jet. For 298,389 distinct unordered quaternion word pairs of equal length through six, the largest observed determinant order is 3. The finite rotation check verifies the coordinate bound on all 6,561 depth-eight centers.

[PROVED — PAPER] **Mechanism accounting.** Relative to the supplied inputs, the weighted binary rank problem and its two schedule reductions concern exact classification. The singular-tree escape lemma, independent reset seeds with removal of later equalities, and the lifted residue-factor transfer give a shared sufficient mechanism. The coupled cubic and the integral quaternion products realize different ways of dispersing a row. The moment split, normalized forgetting, residue simple-pole contradiction, star density test and additive W basis reuse or extend R7; none of the computations establishes a formal verification.

[OPEN] For a finite law alphabet on a single scalar restricted forward, the exact Rajchman complexity beyond the classes above is unresolved here. So are a practical compression of general residual matching, general deficient-span trees and a mixed-characteristic single-T rule for arbitrary intervening wild types. B3 proves the **adjacent-pair** theorem, not that last rule. In several variables neither the row condition nor determinant separation is claimed necessary; a classification when rotations have many exact relations but no bounded real representatives remains open here.

## Post-Audit Revision Log (R8-RT-F)

- **M1.** Initialized the row trackers and aligned one-based stages with zero-based all-W times.
- **M2.** Chose the witness from the guard’s cover ball and transferred both bounds by ultrametricity.
- **M3.** Separated $m=0$ and reserved buffer space for variable block lengths.
