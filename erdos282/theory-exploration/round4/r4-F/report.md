<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# R4-F | Fourier decay and sparse observations on nonstationary polynomial repellers

The labels apply through each displayed formula and its surrounding paragraph or table row. Paper proofs here are mathematical arguments, not machine certification. The core in Part I and the consequences in Part III can be read independently of the source crosswalk and historical example.

## I. Independent reconstruction: definitions and structural base

### 1. Coding and scale

[PROVED — PAPER] Fix a prime $p$, $|p|=p^{-1}$, $v=v_p$, $v(0)=+\infty$. In $\mathcal A=\mathbb Q_p\langle x\rangle$ use the supremum of coefficient norms, with coefficients tending to zero. “Integral” means norm at most one, not merely integer-valued. Write $[g]=g-g(0)$ and $\operatorname{ord}g$ for the minimum coefficient valuation of a centered series. An admissible isometry is integral with **formal polynomial** reduction affine of unit slope. Substitution of an integral series, differentiation, translation by an integral point and divided differences have operator norm at most one (substitution here acts on the outer series). Indeed expand monomials: the order-$d$ difference of $x^n$ is the sum of all monomials of total degree $n-d$ in the $d+1$ nodes for $n\ge d$, zero otherwise, by the difference recursion. This also proves continuity across coincidences. A series $a+ux+pR(x)$ with $u$ a unit and $R$ integral preserves distances by first differences and has an admissible inverse by iterating $x=u^{-1}(y-a-pR(x))$ in the complete integral algebra. Substitution by it preserves norm in both directions. A nonzero restricted series has isolated zeros: translate to a zero, use the first nonzero term on a sufficiently small ball; translation is invertible. Compactness then gives finitely many zeros on the disk. Rescaling proves the analogous identity principle on any closed disk of convergence.

[PROVED — PAPER] A finite alphabet $\mathcal F$ consists of types $(f,e,\mathcal B)$ with $f\in\mathbb Q_p[x]$, $1\le e\le E$, $2\le b=\#\mathcal B\le B$, and branches $w=c+p^e U$, $c\in\mathbb Z_p$, $U$ admissible, $f\circ w=x$. Their image balls are disjoint within type. Thus $\deg f\ge2$ by the distinct preimages of zero. An alphabet is fixed throughout each theorem. A deterministic sequence of types is indexed from 0; choices at level $i$ are independent with probabilities $1/b_i$. A word $W=w_a\circ\cdots\circ w_{b'-1}$ has precision $t=\sum_{a\le i<b'}e_i$, forward undoing polynomial $P_W=f_{b'-1}\circ\cdots\circ f_a$, and is a constant plus $p^t$ times an admissible isometry (expand about the inner center). In particular $\Lambda_W=W'/p^t$ has constant unit reduction, hence an integral reciprocal by geometric expansion. Distances scale **exactly** by $p^{-t}$.

[PROVED — PAPER] Assign each cylinder the product of letter probabilities. Consistency and finite additivity give a premeasure on finite unions of cylinders (a clopen disjoint cover of a clopen set reduces to finitely many by compactness); extend by the probability extension theorem. Nested image balls shrink to singletons. Coding is continuous and injective by disjointness, and the suffix points satisfy $X_{i+1}=f_i(X_i)$. Here $X_i$ is the singleton coded by letters from time $i$ onward. A depth-$a$ ball is a coset modulo $p^a$. At full boundaries $t$ the projection is uniform on $H_t=\prod b_i$ residues modulo $p^t$; at partial boundaries one must project, not assume uniformity. Any depth-$a$ ball has mass at most $2^{-\lfloor a/E\rfloor}$, also for a finite word evaluated at zero if its precision is at least $a$, since that many initial choices are forced. The Hausdorff dimension of the support is $\liminf_t\log H_t/(t\log p)$ along boundaries: cylinder covers give the upper bound; below the liminf use the preceding complete boundary within $E$ digits to bound ball masses by a constant times radius to that power, then sum over any cover.

[PROVED — PAPER] Simple-root entry. If $f=G/p^e$, $G\in\mathbb Z_p[x]$, each simple residue root lifts uniquely to $a$ by choosing successive digits using $G'(a)$ a unit. The map $G(a+p^e z)/p^e=G'(a)z+p^e R(z)$ is admissible. Within the root class $v(G(x))=v(x-a)$ by differencing. If these are all residue roots, the selected tree describes exactly the integral forward tests. Selecting fewer branches instead bounds only the selected paths, not every survivor. No information about roots over extension fields is required.

### 2. Compact geometry of the past

[PROVED — PAPER] Put $H_W=[W]/W'(0)$, including the identity. It reduces to $x$. Composition on bounded integral inputs is jointly continuous, since $\|F(U)-F(V)\|\le\|F\|\|U-V\|$ by monomial differencing. For every older outer word $A$, even with one arbitrary admissible output map attached,
$$
 \|H_{A\circ W}-H_W\|\le p^{-t}. \tag{1}
$$
Indeed expand the normalized outer isometry about $W(0)$ and divide by its unit derivative and $W'(0)$; each nonlinear term has at least one remaining $p^t$. The closure $\mathcal H$ of the unadorned histories is compact: bounded lengths are finite; otherwise extract successively fixed innermost suffixes and use (1) to get a Cauchy subsequence. In particular a bounded sequence of coefficients alone would not suffice for this compactness.

[PROVED — PAPER] Every $H\in\mathcal H$ has an entire inverse extension $L$ (a single Taylor series converging on every bounded disk). For finite words it is $P_W(W(0)+W'(0)z)$. For a limit along lengths tending to infinity, fix an extracted suffix $J$ of precision $t$ and a subsequential older limit $K$. Continuity of substitution and unit division gives
$$
 H(x)=\frac{K(J(x))-K(J(0))}{K'(J(0))J'(0)},\qquad
 L(z)=P_J\left(K^{-1}\left(K(J(0))+K'(J(0))J'(0)z\right)\right)
 \quad (|z|\le p^t).
$$
The second expression converges there by rescaling the argument, and equals the inverse on the unit disk. Thus the Taylor coefficients agree for every extracted suffix; no interchange of unbounded-domain limits is needed. The argument through $K^{-1}$ bijects this larger rational disk onto $\mathbb Z_p$. All alternate words of the same types give distinct zeros of $P_J$ there in the input coordinate, at least $2^{|J|}$ with $|J|$ the letter count. Hence the infinite-history $L$ has infinitely many zeros and $L'(0)=1$. In particular, for every infinite history $H$ and every nonconstant polynomial $V$, $V(H)$ cannot agree with a polynomial $D$ on even one ball in the unit disk: otherwise $V=D\circ L$ first locally by inversion and identity, then everywhere, so $V-D(0)$ has infinitely many roots.

[PROVED — PAPER] The affine symmetry group over $\mathbb Q_p$ of a nonconstant entire function has size at most $w_p=p-1$ for odd $p$, $w_2=2$. A nonzero period yields periods $p^j$ times itself tending to zero, forcing the derivative identically zero, impossible in characteristic zero. Thus the slope map is injective. Expanding at the fixed point of any symmetry of slope $u\ne1$ gives $u^n=1$ for some $n>0$. Torsion injects modulo $p$ (modulo 4 for 2): for $v(a)\ge1$ (at least 2 for 2), the first term of $(1+a)^m-1$ dominates for $p\nmid m$ and for $m=p$ by binomial expansion, so iteration gives valuation $v(a)+v(m)$.

### 3. Separation without a prescribed jet

[PROVED — PAPER] Choose $k$ with $2^k>w_p$. For any $H\in\mathcal H$ and next $k$ types, two words $W_1,W_2$ have nonconstant ratio $R=(H\circ W_1)'/(H\circ W_2)'$. Divide both derivatives by the common precision power first; they are units in the integral algebra. Otherwise integration makes all $H\circ W$ affine transforms of a reference one. These transforms are distinct by disjointness and are symmetries of $P_W\circ L$ (the forward polynomial is common): equality holds on the reference image ball, hence everywhere. This contradicts the preceding bound.

[PROVED — PAPER] For any continuation, its infinite attractor cannot be contained in the zeros of $R'$. At a point where $R'\ne0$ shrink to a cylinder $T$ on whose entire ball the first divided difference of $R$ has constant finite valuation $b_*$, including the diagonal. This persists under coefficient errors of norm $<p^{-b_*}$ and on schedules with the indicated finite prefix. More explicitly, for each fixed $k$-type string take the open cover of $\mathcal H$ times the one-sided **type** space furnished by these choices; dependence on $H$ is continuous after the fixed power division. A finite subcover and the finitely many strings bound $b_*\le b_0$ and $|T|\le a_0$ simultaneously; pad $T$ inward to $a_0$. This selection uses no sampled letters. Finite schedules may be extended arbitrarily.

[PROVED — PAPER] In a slot put a prescribed guard $D=b_0+1$ letters long, followed by one of the two $k$-words selected for the guard history, then the prescribed $T$. By (1), adding different older histories changes each normalized derivative after the $k$-word by norm $\le p^{-D}$ after scaling out its precision and the older constant unit. Taking the ratio preserves that error. Hence for two histories whose last differing slot has these alternatives and common suffix of precision $\ell$ after the choice (including $T$), their ratio $\mathcal R$ of normalized derivatives satisfies
$$
 v(\mathcal R(y)-\mathcal R(z))=b_*+\ell+v(y-z)\quad(y\ne z). \tag{2}
$$
Indeed the suffix derivative cancels; the suffix scales distances and the omitted unit is constant. Reciprocation preserves the result. An arbitrary admissible output is allowed in the older histories, **not** in the compact set used to select the slot.

[PROVED — PAPER] Stationary alternative (checks the original linearizer independently). For branches $g,h$ at width $e$, let $q=p^e$, $\xi=g(\xi)$ by contraction, $\lambda=g'(\xi)$. The series $\lambda^{-n}(g^n-\xi)$ converge in norm: $\|g^n-\xi\|\le q^{-n}$ and successive differences have norm $\le p^{-1}q^{-n}$ by affine reduction after scaling. The limit $H$ reduces to $x-\xi$, has derivative 1 at $\xi$, and $H\circ g=\lambda H$. Its inverse extends via $f^n(L(\lambda^n z))$ on $|z|\le q^n$, giving $f(L(z))=L(z/\lambda)$. Constant derivative ratio for $H\circ g,H\circ h$ would give $H\circ h=a+dH$ with $a\ne0$ by disjointness and $d\ne0$. Applying $f$ after inversion gives $L(A+Bz)=L(z)$ with $A=a/\lambda$, $B=d/\lambda$. Applying $f$ once more and rescaling yields the same identity with $A/\lambda$, a forbidden nonzero translation difference. Repeating $g$ as guard approximates this ratio in norm after the common derivative scaling (the older normalized derivatives evaluated there differ from their values at $\xi$ by $\le q^{-D}$). Thus even the two-branch stationary argument needs no specified low-order curvature.

## I continued. Main theorems

### 4. Uniform one-coordinate decay

[PROVED — PAPER] **Theorem A.** For any admissible output $U_0$, $p\nmid h$, $n\ge1$, and any schedule,
$$
 |\mathbb E e_{p^n}(hU_0(X_0))|\le C p^{-\delta_0 n},\qquad
 e_m(x)=\exp(2\pi i(x\bmod m)/m).
$$
Here and below the Fourier transform is the expectation of the displayed positive character, with $x\bmod m$ the least nonnegative representative; for a function on a cyclic group use normalized counting measure unless otherwise specified. Both constants depend only on $(p,\mathcal F)$. This includes every reduced conductor at finite complete depth.

[PROVED — PAPER] Truncate at first precision $n'\ge n$, $j=n'-n<E$. Take a maximal suffix $W$ of precision $w\le n'/3$, then the shortest adjacent middle $V$ of precision $v'\ge w$, leaving outer $U$ of precision $u$ (incorporate $U_0$ into $U$). These are $n'/3+O(E)$; enlarge constants at small depths. For fixed $V$ let $\nu_V$ be the law of $c=\Lambda_U(V(0))\Lambda_V(0)\bmod p^w$. Fit $N=\lfloor w/(2EL_0)\rfloor$ slots of length $L_0=D+k+a_0$ at the end of $U$ for sufficiently large $w$. A slot succeeds if it equals one of its two prescribed strings, guard and continuation included. Reveal the success indicators and every letter outside successful slots. Success probability is at least $2B^{-L_0}$ independently in each slot and the hidden bit is fair. For a law $\nu$ on residues the collision probability of two independent draws is $\sum_c\nu(c)^2$. By convexity the collision probability is at most the mean collision probability **within** a reveal. Two independent draws there coincide with mean probability at most $(1-B^{-L_0})^N$. Otherwise fix the draws before sampling $V$. By (2), collision forces $\mathcal R(V(0))\equiv1\bmod p^w$, so all eligible centers lie in a ball of depth at least $\lfloor w/2\rfloor-b_0$. The last different choice has at most $NEL_0\le w/2$ digits after it, so the bound uses only $V$ at available precision. The mass bound gives
$$
 \mathbb E_V\sum_c\nu_V(c)^2\ll\sigma^w,\qquad
 \sigma=\max\{(1-B^{-L_0})^{1/(2EL_0)},2^{-1/(2E)}\}<1. \tag{3}
$$

[PROVED — PAPER] Taylor expansion modulo $p^{n'}$ gives $U(V(W(0)))=U(V(0))+p^{u+v'}cY$, where $Y=(V(W(0))-V(0))/(p^{v'}\Lambda_V(0))$; the error has valuation at least $u+2v'$. At fixed $V$ the law $\eta$ of $Y$ is an isometric image of the suffix tree. For its levels set $d_i$ temporarily equal to the minimum valuation of two different branch-center differences, $0\le d_i<e_i$, with $d_{\rm next}=0$ after the last level. Skip the initial $d_1$ fixed digits and use widths $e_i-d_i+d_{i+1}$, between 1 and $2E$. Before each digit the entire preceding word is determined and the common initial part of the next choice is fixed. The digit ends after the whole current split and just the common part of the following split. Exact distance scaling proves these assertions even after isometry: two paths first differing at $i$ have difference valuation equal to preceding precision plus the center difference valuation. Thus each conditional digit law is uniform on distinct residues with at least one unit difference. No pairwise unit condition is needed.

[PROVED — PAPER] Let $\theta<1$ be the finite maximum of the absolute normalized character averages over such digit sets and nontrivial characters of the corresponding cyclic groups. Strictness follows from the unit difference: a nontrivial character cannot take equal values on both of those residues. Orthogonality expresses $\sum_{a\bmod p^w}|\widehat\eta(a)|^{2r}$ as $p^w$ times the probability of equality modulo $p^w$ of two sums of $r$ independent samples. Given all lower digits, the carry is fixed; inversion bounds the conditional probability of a digit match by $p^{-\mathrm{width}}D_r$, $D_r=1+(p^{2E}-1)\theta^{2r}$. Iterating gives $\le p^E D_r^w$ for the moment sum. In the original simple-root constant-width case there is no skip and the bound is $(1+(q-1)\theta_q^{2r})^{\#\text{levels}}$ using only width $e$. Here $\theta_q<1$ is the finite maximum of the absolute normalized character averages over the admissible digit sets modulo $q=p^e$ and nontrivial characters of $\mathbb Z/q\mathbb Z$.

[PROVED — PAPER] Average over $W$ first and discard the constant phase. Jensen and Cauchy–Schwarz bound the $2r$-th power by
$$
 \left(\mathbb E_V\sum_c\nu_V(c)|\widehat\eta(p^jhc)|^r\right)^2
 \le \left(\mathbb E_V\sum_c\nu_V(c)^2\right)p^{j+E}D_r^w .
$$
Here $c\mapsto p^jhc$ has multiplicity at most $p^j$. Choose $r$ with $\sigma D_r<1$; one may take $\delta_0=-\log_p(\sigma D_r)/(6r)$, absorbing rounding, small depths and finite-cover constants in $C$. The proof supplies existence, not efficient numerical bounds on the cover.

### 5. Derivative exceptions and analytic tests

[PROVED — PAPER] **Lemma B.** For a compact family $\mathcal C$ of integral restricted phases containing no constant function (in particular $0\notin\mathcal C$) and any continuation point $Y$,
$$
 \Pr(v(\Phi'(Y))\ge h)\le C_1p^{-\eta h},\qquad
 |\mathbb E e_{p^r}(\Phi(Y))|\le C_2p^{-\delta_1 r} . \tag{4}
$$
At each $(\Phi,x)$ some Taylor coefficient of $\Phi'$ of order $d\ge0$ is nonzero, by translation and characteristic zero. Its divided difference has fixed valuation $c$ on all nodes of a small ball and nearby phases. Use a finite rectangular cover of $\mathcal C\times\mathbb Z_p$. For $d=0$ the exception is empty there for $h>c$. Otherwise put $a=\lfloor(h-c-1)/d\rfloor$ for large $h$. More than $d$ occupied depth-$a$ balls give $d+1$ nodes distinct modulo $p^a$; in $\sum_i\Phi'(x_i)/\prod_{k\ne i}(x_i-x_k)$ each term has valuation at least $h-d(a-1)>c$, impossible. The prefix mass bound proves the first estimate, for instance with $\eta=\log_p2/(E\max(1,d_{\max}))$ and increased constant.

[PROVED — PAPER] Condition at first precision $u\ge r/2$, writing $Y=z+p^u U(Y')$ with $U$ admissible and $Y'$ independent. Modulo $p^r$ the phase is $\Phi(z)+p^u\Phi'(z)U(Y')$. Prefixes with $v(\Phi'(z))\ge\lfloor r/4\rfloor$ are exceptional for the entire cylinder by integrality. Otherwise use A at remaining exponent $\ge r/4-O(E+1)$. Thus $\delta_1=\min(\eta,\delta_0)/4$ works. Only $\mathcal C,p,\mathcal F$ enter. For fixed graph polynomials substitute forward maps first; if the resulting polynomial is nonconstant, remove the constant and divide by its nonconstant content $p^v$ (possibly fractional), using the additive character on $\mathbb Q_p$ trivial on $\mathbb Z_p$ for constants. The remaining exponent is $r-v$ if positive; bounded substituted degree gives compact normalized tests, not uniformity in unbounded composition degree.


### 6. Anchored linear chains

[PROVED — PAPER] **Theorem C.** At endpoint $m$ write $J_j$ for the inverse word undoing the last $j$ steps, of precision $t_j$, $J_0=x$. Use linear characters of $X_{m-j}$ with unit numerators $h_j$ and conductor exponents $n_j$, or both zero for a trivial factor. Set
$$
 R=\max_j(n_j-t_j)>0,\qquad a_j=h_jp^{R+t_j-n_j}.
$$
If some $j\le K$ has $v(a_j)\le K$, the absolute expectation of the product is $\ll_K p^{-\epsilon_K R}$ regardless of the number of observations. For two endpoints no anchor is needed. Dependence on $p,\mathcal F$ is implicit throughout. For $R\le0$ use 1.

[PROVED — PAPER] Conditional on the first $m$ letters the centered phase modulo $p^R$ is $\sum_j a_j [J_j]/p^{t_j}$; constants give only unit complex factors. Its closure is compact: each summand before weighting is a unit multiple of a history, so modulo each $p^l$ the generators have finitely many images, whose additive span over the finite ring is finite. Use completeness. To exclude zero in the anchored closure, suppose sums tend to zero. Pad with arbitrary older letters and zero coefficients, then pass diagonally to stabilized finite reverse words and convergent coefficients $a_j^*$, some finite one nonzero. With $f_i$ now undoing the $i$-th reverse letter and $q_i=p^{t_i-t_{i-1}}$, form
$$
 P_0=a_0^*z,\qquad P_i=q_i P_{i-1}(f_i(z))+a_i^*z.
$$
For fixed $i$, multiply by $p^{t_i}$ and use $z=J_i(y)$. The terms through $i$ tend, modulo constants, to $P_i(z)$; the remaining terms centered in $z$ are again sums of the compact kind. Extract a tail limit for this $i$ and subtract the value at $J_i(0)$ to dispose of constants. Thus $P_i$ plus an integral restricted series is constant on that ball, hence on the whole unit disk. Every nonconstant coefficient of every $P_i$ has norm at most one. No inequality on a small ball was analytically continued.

[PROVED — PAPER] For a type put $r_f=\|f\|\ge p^e$ by differentiation at a branch point. Dividing by a maximal coefficient gives reduction of degree at least two: a nonzero constant reduction has no integral zero, an affine unit is injective, and there are two distinct integral zeros. For $P=\sum c_l z^l$ nonconstant, the norm in degrees at least two of $P(f)$ equals $\max_{l>0}|c_l|r_f^l$: omit $c_0$, normalize by an element of this norm and reduce; the largest maximizing index has unique highest degree. Following the first nonzero limiting coefficient, one more recursion creates a nonzero high part, and every further one increases its norm by at least $r_f^2/p^e\ge p$. Linear additions cannot change this. Contradiction. Apply B. For pairs a unit terminal coefficient gives $K=0$; otherwise the older unit times its history plus the terminal term still reduces to a unit-linear polynomial. This also excludes zero uniformly.

### 7. Sparse polynomial observations: arbitrary gaps

[PROVED — PAPER] **Theorem D.** For fixed positive integers $s,M$, observe $i_1<\cdots<i_l=m$, $l\le s$. Let $G_\nu\in\mathbb Z_p[x]$ be centered, degree $\le M$, with a unit coefficient. At each nonfinal observation every supported exponent is positive and **not divisible by** $d_{i_\nu}=\deg f_{i_\nu}$; there is no final restriction. Write $t_\nu=\sum_{i=i_\nu}^{m-1}e_i$, $R=\max_\nu(n_\nu-t_\nu)>0$, $n_\nu\ge1$. Then
$$
 \left|\mathbb E\prod_\nu e_{p^{n_\nu}}(G_\nu(X_{i_\nu}))\right|
 \le C_{s,M}p^{-\epsilon_{s,M}R}. \tag{5}
$$
Only $(p,\mathcal F,s,M)$ enter. Trivial factors may be deleted; appending an unobserved later endpoint only weakens the resulting exponent. C allows unboundedly many linear observations with an anchor; D allows no anchor but a bounded count. Neither compactness argument by itself proves an unrestricted unanchored dense chain theorem.

[PROVED — PAPER] **Projective induction.** For nonzero centered $g$ put $N(g)=p^{-\operatorname{ord}g}g$. For a gap $W$ of precision $t$ use $\mathcal T_W\Phi=p^{-t}[\Phi\circ W]$, integral by expansion. Starting with one observation, allow integral scalar multiples, apply gap transforms, add new scaled observations, and normalize nonzero results; allow a zero summand. At any stage which will be extended impose the nonfinal rule also at that stage. We prove compactness after closure of the normalized phases and, for scaled transformed old term $A$ and new term $B'$ not both zero,
$$
 \operatorname{ord}(A+B')\le\min(\operatorname{ord}A,\operatorname{ord}B')+c_{s,M}. \tag{6}
$$
In particular exact cancellation is excluded. Normalization here records a direction; the actual accumulated scalar is tracked separately.

[PROVED — PAPER] The inductive description of a subsequential limit at coordinate $y$, pulled back to the start $z$ of its last cluster of bounded gaps, is, up to constants,
$$
 V(H(z))+\sum_j B_j(P_j(z)),\qquad y=P_{\rm end}(z). \tag{7}
$$
This holds on the chosen inverse ball, $P_j$ are forward compositions from cluster start ($P_{\rm start}=x$), $B_j$ are limiting polynomials over $\mathbb Q_p$ with the required supports or zero, and the first term is absent or $V$ is nonconstant and $H$ an infinite history. At least one term survives. For one observation this follows from compactness of the norm-one coefficient vectors. Extract endpoint types and bounded words on subsequences; the number of gaps is bounded.

[PROVED — PAPER] For a fixed nonempty next word the transform of an old limit is nonzero by the identity principle; its valuation stabilizes by norm convergence. Its normalization cannot be polynomial at the new endpoint. Indeed pulling such an identity back on the narrower ball makes $V(H)$ polynomial if present, impossible by §2. Otherwise the nonzero old terms and a proposed nonconstant new polynomial have distinct leading degrees: for an earlier term divide degrees by $\deg P_j$; its degree is not a multiple of the immediate outgoing $d_{i_j}$, whereas every later one is. This uses the first type of each gap, not a common degree. A highest degree survives even on a ball by polynomial identity. The cluster extends with constant scalings absorbed.

[PROVED — PAPER] For unbounded gaps pass to $\Phi_n\to\Phi$, $z_n=W_n(0)\to z_*$, $H_{W_n}\to H$ and $t_n\to\infty$. Then
$$
 [\Phi_n\circ W_n]=\sum_{k\ge1} c_{nk} W_n'(0)^k H_{W_n}^k,
 \qquad c_{nk}=[x^k]\Phi_n(z_n+x).
$$
The $c_{nk}$ are integral and converge for each fixed $k$ by continuity (approximate by polynomials in norm). Some $k_0>0$ has nonzero limiting coefficient by nonconstancy. The norm is the maximum of the scalar term norms by isometric substitution in both directions. After normalization the entire tail above $k_0$ has norm at most $p^{-t_n}/|c_{n k_0}|$, tending to zero. Extract finitely many normalized coefficients. The resulting norm-one $V(H)$ is nonpolynomial by §2 and starts a new cluster at the new coordinate. The intermediate division by $p^{t_n}$ cancels under normalization.

[PROVED — PAPER] Thus the individually normalized old transforms have only nonpolynomial subsequential limits, with a convergent subsequence from every sequence. Divide the two summands by the smaller valuation power. Their relative integral scalars have a convergent subsequence with at least one limiting unit. A normalized new polynomial has a norm-one polynomial limit, so the scaled sum has nonzero limit, including when one scalar vanishes. This proves (6) by contradiction, not just pointwise noncancellation. Its valuation stabilizes, so renormalizing gives compactness and (7), deleting any vanished term. The finite union up to $s$ stages gives one constant. This is why allowing forbidden lower terms merely on the grounds that the present leading degree is good would be unsafe under limits.

[PROVED — PAPER] **Content loss.** For normalized old phase $\Phi$ determined by the past, write $L_W=\operatorname{ord}(\mathcal T_W\Phi)$. If $L_W\ge h$, differentiation and $W'/p^t$ a unit imply $v(\Phi'(W(y)))\ge h$ for every $y$. Average over the independent random gap **and** a fresh continuation $Y$: $W(Y)$ has the old suffix law conditional on the past. By (4) for the compact family just proved,
$$
 \Pr(L_W\ge h\mid\text{past})\le C_1p^{-\eta h}. \tag{8}
$$
This is the content estimate (12) in the source numbering. It does not condition on the gap itself.

[PROVED — PAPER] Insert $p^{R+t_\nu-n_\nu}G_\nu$ at time $i_\nu$ and apply $\mathcal T_W$ across each gap. The divisions telescope, giving the correct centered endpoint phase at modulus $p^R$; a dropped constant affects only the conditional phase factor. A unit insertion exists. At that insertion the accumulated valuation is at most $c_{s,M}$ by (6), and thereafter it is bounded by $s c_{s,M}+\sum L_W$ over at most $s-1$ gaps. For $R>4s c_{s,M}$ a value exceeding $R/2$ requires some $L_W>R/(4s)$; average (8) and use the union bound, without asserting independent losses. Otherwise the terminal continuation is independent of the conditioning letters and B applies with residual exponent $\ge R/2$. One may use $\epsilon_{s,M}=\min(\eta/(4s),\delta_1/2)$ with constants increased at small $R$. All covers in B and (6) were over the indicated families, not a chosen schedule.

### 8. Counting and coprime dispersion

[PROVED — PAPER] **Theorem E.** Let $Q=p^k$, $k\ge1$, $S\subset\mathbb Z/Q$ nonempty of size $H$, with $|H^{-1}\sum_{x\in S}e_Q(hx)|\le A d^{-\delta}$ at every nontrivial conductor $d=Q/\gcd(h,Q)$, $A\ge1$, $0<\delta<1/2$. For $I$ at most $Q$ consecutive integers, $(Q,R')=1$, $R'\ge2$, and $T\bmod R'$ of size $J$,
$$
 \#\{x\in I:x\bmod Q\in S,\ x\bmod R'\in T\}
 =H\left(\frac{|I|J}{QR'}+O_{p,\delta}(A\log(2Q)Q^{-\delta}\sqrt J)\right). \tag{9}
$$

[PROVED — PAPER] Put $D(a)=H^{-1}\sum_{x\in I}1_S(x)e_{R'}(ax)$. Writing $\widehat\mu(h)=H^{-1}\sum_{x\in S}e_Q(hx)$, orthogonality gives $D(a)=\sum_{h\bmod Q}\widehat\mu(h)Q^{-1}\sum_{x\in I}e_{R'}(ax)e_Q(-hx)$. For reduced frequency $b/d$ the geometric kernel is bounded by $\min(1,1/(Q\|a/R'-b/d\|_{\mathbb R/\mathbb Z}))$. At zero isolate $|I|/Q$ and sum $O((d/Q)\log(2Q))$ on each remaining conductor grid. This gives error $O_{p,\delta}(A Q^{-\delta}\log(2Q))$. Off zero majorize by the full $d$-grid including $d=1$; all but the nearest point cost the same harmonic bound. The harmonic estimate follows by ordering the remaining distances: the $j$-th is at least $j/(2d)$. The nearest contributes at most $\min(1,d/(Q\|da/R'\|))$. Multiplication by $d$ permutes nonzero residues. With $u=R'd/Q$, the squared sum is $\le2\sum_{j\ge1}\min(1,u/j)^2\le6u$ (for $u<1$ sum squares directly; otherwise split at $\lfloor u\rfloor$ and integrate the tail). Minkowski gives
$$
 \|D\|_{\ell^2(a\ne0)}\ll A\sqrt{R'}\log(2Q)
 \sum_{d\mid Q} d^{-\delta}\sqrt{d/Q}
 \ll_{p,\delta} A\sqrt{R'}\log(2Q)Q^{-\delta}.
$$
Invert on $R'$ and use Cauchy–Schwarz with Parseval $R'J$ for the unnormalized transform of $1_T$; $J/R'\le\sqrt J$. This is an estimate on **the same integer**, not a probabilistic CRT assumption.

[PROVED — PAPER] **Corollaries.** With $H\ll Q^\alpha$, $0<\delta<\min(\alpha,1/2)$, $\alpha<1$, the zero-mode calculation at $Q\asymp X^{1/(1-\delta)}$ gives $O(A X^{(\alpha-\delta)/(1-\delta)}\log(2X))$ in intervals of length $X\ge2$ (allow $X+1$ integers and enlarge bounded cases). Bounded overshoot follows from the width cap $E$; the test must reach that boundary to obtain the count by Theorem E. With A and simple roots this proves T-B1 for $2\le b<p^e$, $\alpha=\log_{p^e}b$, depth $\ge c\log X$: truncate deeper tests and absorb the logarithm in any smaller saving. Escaping integral starts are a subset. For general schedules an envelope constant in $H\ll Q^\alpha$ enters the count, not Theorem A. A liminf dimension alone is not an all-scale envelope.

[PROVED — PAPER] At $Q\asymp X$ above the interval length and available $R'\asymp X^\rho$, $J\ll (R')^\beta$, $0\le\beta<1$, the two exponents in (9) are $\alpha-\rho(1-\beta)$ and $\alpha-\delta+\rho\beta/2$. Equality gives $\rho=\delta/(1-\beta/2)$ and mixed exponent $\alpha-\delta(1-\beta)/(1-\beta/2)$. For the same Fourier input this improves the solo exponent exactly for $\beta<2(\alpha-\delta)/(1+\alpha-2\delta)$. One may combine other coprime filters by CRT to form $T$; there is no extrapolation past available depths.

### 9. Product graph boxes

[PROVED — PAPER] **Corollary F.** Fix finitely many distinct primes with independent coded processes as above. At $\le s$ strictly increasing distinct simultaneous observations take local integral polynomial outputs with bounded degree, centered content valuation $\le c_0$, and after centering and normalization the support rule of D. Use moduli $M_j=\prod_p p^{l+t_{p,j}}$, $l\ge1$, with $t_{p,j}$ local precision to the last observation. Combine the local outputs by CRT. For any cyclic intervals $I_j$ the joint probability equals
$$
 \prod_j |I_j|/M_j+O(\exp(-c l)). \tag{10}
$$
Constants depend only on the finite data, $s,M,c_0$. A later common endpoint works with the power rule at nonfinal observed times, since it adds the same extra precision to all exponents at a given prime. One prime is allowed. For a pair of linear observations this implies in particular the weaker error $O((1+t_1+l)^2p^{-c' l})$.

[PROVED — PAPER] Put $K=\lfloor 2^{l/4}\rfloor$. In a nonzero vector with $|h_j|<K$, every nonzero index has $v_p(h_j)\le l/4$. CRT twists are units, so after content removal each nontrivial local factor has effective exponent at least $3l/4-c_0$ for large $l$. Omit zero indices, which can only shorten the remaining endpoint. D and independence **of the specified local processes** give exponentially small expectation. On each group of size $M_j$ use probability kernel $|\sum_{v=0}^{K-1}e_{M_j}(vz)|^2/(KM_j)$. Orthogonality gives mass one and Fourier support $|h|<K$; the geometric bound $O(M_j/(K|z|^2))$ in centered representatives gives tail $O(K^{-1/2})$ beyond $M_j/\sqrt K$. Dilate and erode intervals by $\lceil M_j/\sqrt K\rceil$, saturating at full or empty, convolve the boxes with the product kernel, and add/subtract the sum of tail bounds. This sandwiches the indicator by considering displacements on the good event. Volumes change by $O_s(K^{-1/2})$; nonzero Fourier coefficients have total absolute sum $O_s((1+\log K)^s)$ by the interval bound $O(1/|h|)$ on each axis. Absorb the polynomial factor, increasing constants for bounded $l$. No conclusion about relative error at smaller volumes follows.


### 10. Source-specific checks and boundaries of the reconstruction

[PROVED — PAPER] Crosswalk: T-B1 is §§1,3–4,8; R2-B Theorems 1,2,3 are E, A, C respectively; R3-P Theorem 3 is D and its Corollary 3.2 uses F. In the last specialization use cyclic $A=(8,11,16,13,16,11,8,13)$ and $T_i(x)=x(x+A_{i+1})/A_i$. At odd $p$ group through the next division by $p$. The last input must be $-A_{i+1}$ modulo $p$ for a unit path; earlier zero would persist. A simple root of $p$ times the block gives the full inverse by §1. At 2 use odd coordinates $x=1+2z$ after row 0.

[EXACT COMPUTATION] Substitution modulo $p$ for odd blocks gives the following regular starts, written phase:residues. At 11: initial 0:2,9; 2:4,5; 6:1,3,6,8. The extra candidate 10 at 6 maps to 7 at phase 2 on every lift modulo 121, excluded by the following block. At 13: 0:4,11; 4:6,9. At 2 the initial condition is $13\bmod16$; odd pairs starting at 1,3 allow $7,9\bmod16$, at 5,7 allow $1,7\bmod8$. The accompanying script recomputes these data.

[PROVED — PAPER] For an odd pair write $w=x(x+2^a)/A_i$, $c=A_{i+2}$. The test is $w+c\equiv2^a\bmod 2^{a+1}$, and the derivative of $w(w+c)$ has valuation 1. Substituting $x=x_*+2^a t$ and using odd output coordinate gives unit linear and even higher coefficients since $a\ge3$. Thus precision is $a-1$ in odd coordinates. Row 0 similarly gives an admissible map from $(x-13)/16$ to its odd output by expansion. For exactly $8N$ rows, at 2 there are $4N-1$ pairs and final automatic odd row, at 11 one initial plus $N$ phase-2 and $N-1$ phase-6 blocks, at 13 two blocks per turn. Hence the respective (precision, count) pairs are $(10N+2,16^N/2),(2N,8^N/2),(2N,4^N)$. The 11 exception always faces the next phase-2 test when its block is completed. Free final outputs extend via later regular choices at these precisions; this is projection, not validity of every lift.

[PROVED — PAPER] For returns $j\ge1$ use phase 0 at 13, preceding phase 6 at 11 with output $T_7\circ T_6$ of degree 4 and unit leading coefficient before a degree-16 block, and preceding phase 7 at 2 with output $(9+20z+4z^2)/13$ before a degree-4 pair. At 2 remove the constant and factor 4. The positive powers are allowed, the per-turn widths are $(10,2,2)$ in prime order $(2,11,13)$, and the requisite preceding blocks exist. F gives exactly (10) for $M_j=\prod p^{l+\tau_p(m-j)}$. The product realization is by independent local draws. Even uniform marginals need not give independent tests on a short integer interval: on $\{0,1\}$ the events of residue zero at 2 and 3 coincide, with probability $1/2$ rather than $1/4$ jointly. A full CRT period is a different experiment.

[PROVED — PAPER] For the specialized dispersion comparison, write $P=13$ times a 13-block. The two branches are reflections in the first quadratic, so their derivatives are negatives. With $\lambda_b=b'/13=1/P'(b)$, the first divided difference divided by $\lambda_b(z)$ equals $13\kappa\bmod13^2$, $\kappa=-P''/P'^2$ at the root, by differencing the reciprocal and using $(b(y)-b(z))/(y-z)\equiv13/P'(b(0))\bmod13^2$. For a word ending in $b$ the older normalized factor contributes zero modulo $13^2$ to this increment by constant reduction and contraction. Reveal the first outer letter. At a last differing reflected pair the last derivatives cancel up to sign; the two preceding normalized derivatives have the same $\kappa$ and their arguments have opposite increments. Subtracting the two relative increments thus gives valuation $2+v(y-z)$ before the common suffix, since $2\kappa$ is a unit and the reflected increment has valuation $1+v(y-z)$. With $m$ middle letters and $m+O(1)$ outer letters, suffix coincidence cost $O(2^{-\ell})$ and middle cost $O(2^{-\max(0,m-\ell-2)})$ sum to $O((m+1)2^{-m})$ including identical draws.

[EXACT COMPUTATION] At phases 0 and 4 respectively the first derivatives modulo 13 are $(12,1),(2,11)$, second derivatives $(6,6),(8,8)$ and $\kappa=7,11$. The aligned two-digit parameter is $7\cdot12/3=2\bmod13$.

[PROVED — PAPER] In a pair starting at phase 0 the conditional digit set is a translate of $\{0,13d,a,a+13d\}$: a fixed outer isometry gives slope $u\bmod13$, first difference $7u$, and next differences $\pm13u\cdot3/12\bmod169$ by reflection (reorder the second pair). Thus $a/d=\pm2\bmod13$. Unit scaling, sign and changing the lift of this ratio preserve the summed moment: after scaling $d$ out, multiply by a unit $1\bmod13$ to adjust the lift. By expanding the two binary factors and orthogonality the $66$-moment sum is
$$
 B_*=\frac{169}{16^{33}}\sum_{\substack{|i|,|j|\le33\\13i+2j\equiv0\bmod169}}
 {66\choose33+i}{66\choose33+j}.
$$
Hölder over the 169 characters for the 66 possibly different conditional digits gives match probability $\le B_*/169$ with any carry. Dropping at most two edge digits gives moment $O(B_*^{m/2})$. Thus with $k=3m+O(1)$, the transform to power 66 is $\ll(m+1)(B_*/4)^{m/2}$. Use $\alpha=\log_{13}2$, $\delta=\log_{13}(4/B_*)/396$, $A\ll(k+1)^{1/66}$ also for smaller conductors by truncation. For $X=\exp(\kappa N)$, $0<\kappa\le2\log13$, take $k=\lceil\log_{13}X\rceil\le2N$ for the positive initial window, and $2^{10j+2}\asymp X^\rho$ with $1\le j\le N$ for sufficiently large $N$ since $2\delta\log13/(1-1/5)<10\log2$. Dropping 11 and using $\beta=2/5$ gives $O(X^{\alpha-3\delta/4}\log^{1+1/66}(2X))$ by E.

[EXACT COMPUTATION] Rational logarithm enclosures in the script check $B_*<4$ and $\alpha-3\delta/4<269586/10^6<269602/10^6<(\alpha-\delta)/(1-\delta)$.

[PROVED — PAPER] Scope checks before comparison with prior audits: the guards need neither nonzero quadratic jets nor distinct first digits. For example $G=x^4-2x^3+x=x(x-1)(x(x-1)-1)$ at 7 has simple roots 0,1 only (5 is nonsquare), with $G''=0$ at both; $x(x-p)/p^3$ has branches at $0,p$ of width 2 since substitution gives $\mp t+pt^2$ in the respective balls. Arbitrarily high flatness can be arranged by matching linear Taylor polynomials at 0 and 1 to any finite order, as made explicit in Part III. The uniform statement is for each fixed finite alphabet. The earlier proofs do not require uniform bounds over a varying alphabet or a deterministic content bound.


[PROVED — PAPER] **Phase 1 disposition.** No fatal gap under the stated hypotheses. The explicit refinements above are the diagonal extraction before extending disks, the order of guard selection and random reveals, the scaled limit before renormalization, and the terminal deletion convention. After reconstruction I compared only the authorized prior audit §2.2, Section B and Section 4, respectively; their cautions about coefficient norms, common reveals, delayed digits and averaging over the random gap agree. Their verdicts are not proof inputs.


## II. Literature verification and reducibility

[PROVED — PAPER] The comparison asks whether a cited result supplies the **same law**, a bound on **every** primitive additive character at fixed prime and increasing exponent, and constants independent of the deterministic schedule and permitted gaps. An isometric conjugacy alone preserves balls, not additive characters. Even the map from base-$p$ digit strings to real fractions reading low digits first reverses their significance in $e_{p^n}$: the exponent is $\sum_{j<n}a_jp^{j-n}$, not $\sum_{j<n}a_jp^{-1-j}$. No formal change of field or transfer of Fourier estimates by symbolic conjugacy is used.

### Dynamics and coding

[PROVED — PAPER] [Fan–Liao–Wang–Zhou, Thm 1.1](https://numdam.org/articles/10.1016/j.crma.2006.12.007/) (2006 DOI, 2007 volume) identify transitive weak $p$-adic repellers isometrically with subshifts of finite type in a tailored metric. The stationary selected full-branch system on the union of its balls has constant expansion there on each piece and full transitions, so coding in that case is already covered. Varying the maps removes the single shift conjugacy; the nested-ball argument still gives the coding, not A. [Benedetto, §§3–4](https://swc-math.github.io/aws/2010/2010BenedettoNotes-09Mar.pdf) gives disk images and covering multiplicities for convergent series using the dominant degree. Our unit-linear case has multiplicity one; inverse existence is not the nonlinearity theorem. [Rivera-Letelier](https://smf.emath.fr/publications/dynamique-des-fonctions-rationnelles-sur-des-corps-locaux) describes, for a rational map over $\mathbb C_p$, the quasi-periodicity domain (interior of the recurrent set) and its open affinoid components. This studies return dynamics in a different regime, not character cancellation on selected expanding branches.

[PROVED — PAPER] [Hsia–Silverman](https://arxiv.org/abs/0910.4498) bound quasi-$S$-integral points along a number-field rational orbit in the affine integrality application when degree is at least two and the second iterate is not polynomial. Height and approximation bounds on one orbit do not count starting integers for polynomial maps; the displayed exclusion matters. [Baker–Rumely](https://arxiv.org/abs/math/0407426) treat distinct small-canonical-height points for a fixed rational map of degree at least two over a number field, with Galois orbit measures converging at each place to the canonical measure by potential theory. Neither small height nor that measure is assumed here, and weak convergence at fixed tests does not control growing conductors.

[PROVED — PAPER] [Rempe-Gillen–Urbański](https://arxiv.org/abs/1210.7469) already study time-dependent conformal systems, with Bowen dimension formulas under restrictions including subexponential alphabet growth in their finite-at-each-stage setting. Our exact equal-width mass argument is an elementary ultrametric specialization in spirit, not a new dimension method. [Hare–Vávra](https://arxiv.org/abs/2307.07375) encode their $p$-adic self-similar systems by path sets and study essential classes and decimation via finite-state digit descriptions. Their similarity model uses prescribed affine arithmetic maps; a distance-scaling analytic inverse need not be affine in the additive coordinate. Even full symbolic coding permits the nondecay example below.

### Fourier mechanisms

[PROVED — PAPER] [Bourgain–Dyatlov, Thm 2](https://arxiv.org/pdf/1704.02909) give power decay for the real limit-set Patterson–Sullivan measure of a convex co-compact hyperbolic surface against bounded $C^2$ phases with derivative bounded away from zero and $C^1$ amplitude. Their sum-product step uses real derivative products. [Li–Naud–Pan, Thm 1.1](https://www.its.caltech.edu/~matilde/SchottkyGroupsDenseFourier.pdf) obtain the complex-boundary analogue for Zariski-dense Schottky groups in $\mathrm{PSL}_2(\mathbb C)$, with nonvanishing phase gradient and projective non-concentration. These are important analogues of A/B, not statements for arbitrary polynomial inverse words or phases allowed to have critical points on a $p$-adic support.

[PROVED — PAPER] [Sahlsten–Stevens, Thm 1.1](https://arxiv.org/pdf/2009.01703) require a totally nonlinear uniformly expanding real Markov map with bounded distortion and a nonatomic equilibrium state for a potential of exponentially vanishing variations; the full-interval case uses $C^2$ branches, the disjoint case analytic ones. The conclusion is polynomial decay, via transfer operators and sum-product. Here the **absolute values** of derivatives are already constant on each type. Separation is in the unit parts, not variation of log absolute derivative.

[PROVED — PAPER] Algom–Rodriguez Hertz–Wang: [2109.13017, Thm 1.1](https://arxiv.org/pdf/2109.13017) treats orientation-preserving uniformly contracting real $C^r$ systems, $r\ge2$; failure of logarithmic decay forces conjugacy to a linear non-Diophantine system, via effective cocycle local limits. [2306.01275, Thm 1.1 and analytic consequence](https://arxiv.org/pdf/2306.01275) gives power decay for nonatomic self-conformal laws under nonconjugacy to linear for uniformly contracting $C^r$ systems, $r\ge2$, by cocycle Dolgopyat estimates; the real analytic non-affine conclusion is particularly close in spirit. [2407.11688, Thm 1.1](https://arxiv.org/pdf/2407.11688) requires a uniformly contracting analytic disk system not conjugate to similarities and attractor not contained in an analytic planar curve; the derivative cocycle spectral gap gives planar power decay. None quantifies over arbitrary deterministic changes of a $p$-adic alphabet. D even concerns coordinates constrained to an algebraic graph rather than avoiding analytic curves.

[PROVED — PAPER] [Algom–Ben Ovadia–Rodriguez Hertz–Shannon, 2607.22001, Thm 1.1](https://arxiv.org/pdf/2607.22001) construct a smooth real system not $C^1$ conjugate to self-similar with a nontrivial non-Rajchman law. Pseudo-affine behavior on the attractor and Pisot resonance make “non-affine somewhere” unsafe. This is not a counterexample to A: our separation uses analytic identity on a disk and entire inverse extension. [Baker–Banaji, Thm 1.2](https://arxiv.org/pdf/2401.01241) give power decay for real analytic interval IFSs with a non-affine member in their self-conformal setting, via nonlinear pushforward estimates. [Mosquera–Shmerkin, Thm 3.1](https://arxiv.org/pdf/1710.06812) treat a non-atomic homogeneous real self-similar law under a $C^2$ diffeomorphism with positive second derivative, quantifying the sparse-large-spectrum method. B instead starts with A on the untransformed tree and includes the identity and tests with high-order critical points.

[PROVED — PAPER] The closest architectural precedent is [Khalil's flattening theorem](https://arxiv.org/abs/2305.00527) for uniformly non-concentrated Euclidean measures near affine hyperplanes, yielding decay outside sparse frequencies, together with [the Patterson–Sullivan application](https://arxiv.org/abs/2404.09424) and [Baker–Khalil–Sahlsten](https://arxiv.org/abs/2407.16699). The latter combine flattening and derivative non-concentration, including for non-integrable conformal systems. Equations (2)–(3) and the conditional digit moment play these same two roles. The real theorem neither gives flattening on finite prime-power rings with carries nor supplies (2). No originality is assigned to the broad flattening-plus-derivatives strategy.

### Non-Archimedean estimates

[PROVED — PAPER] [Papadimitropoulos, thesis, ch. on ultrametric Salem sets](https://www.maths.ed.ac.uk/sites/default/files/atoms/files/papadimitropoulos.pdf#page=50) adapts randomized Cantor constructions to ultrametric local fields; see also the explicit attribution in [Fraser–Hambrook, §1.6 and Thm 1.4.3](https://arxiv.org/pdf/1708.05770). The latter construct measures on $p$-adic well-approximable sets $W(\tau)$, $\tau>2$, with Hausdorff and Fourier dimension $2/\tau$, using arithmetic approximants and Fourier estimates. Existence of some measure with near-optimal decay does not imply any decay for our prescribed Bernoulli pushforward; A makes no Salem assertion. [Liu–Liao, 2609.22881](https://arxiv.org/abs/2609.22881) express $p$-adic energy via Fourier coefficients and compute Fourier dimension for Riesz products. Averaged energy alone cannot eliminate a sparse exceptional frequency sequence.

[PROVED — PAPER] [Cluckers, 2011, Prop. 3.3](https://arxiv.org/pdf/1001.2013) bounds a one-variable analytic Haar integral with $|f^{(k)}|\ge1$ everywhere on the integers of the local field by $C|y|^{-1/k}$, with field, order and Gauss norm dependence. [Denef–Sperber, as formulated and extended by Cluckers, §§1,3](https://arxiv.org/pdf/0711.3365) treat Newton-nondegenerate local polynomial sums on the multiples-of-$p$ domain, normalized by $p^{mn}$ in $n$ variables; the original local bound for large $p$ under the additional no-vertex-in-$\{0,1\}^n$ condition has shape $C p^{-m\sigma}m^{\kappa-1}$ from Newton data. Neither Haar integration nor summing a full residue neighborhood implements the branching conditional law; replacing it by weighted cylinders would require estimates uniform in their complexity. B uses interpolation and A instead.

### Counting and arithmetic dynamics

[PROVED — PAPER] [Maynard](https://arxiv.org/abs/1604.01041) proves infinitude of primes missing a prescribed decimal digit by combining digital Fourier analysis with arithmetic sieve estimates. E needs no prime distribution and its auxiliary set can be arbitrary. [Bugeaud–Durand, Thm 1](https://arxiv.org/pdf/1305.6501) bound the Hausdorff dimension of exponent-$\mu$ approximation in almost every translate of the middle-third set by $2/\mu+\dim K-1$ in the stated range $2\le\mu\le2/(1-\dim K)$. Almost-every translation is not an all-interval count. [Han Yu, Thm 1.5](https://arxiv.org/pdf/2101.05910) uses real Fourier $\ell^1$ dimension above $1/2$ for a good counting property near rationals. [Chow–Varjú–Yu, Thm 1.2](https://arxiv.org/pdf/2402.18395) save a positive power over $T^{2\dim K}$ counting bounded-height rationals in real missing-digit sets with one omitted digit for bases at least 5 or the two specified three-digit base-4 sets. These ask about real rational height or neighborhoods, not representatives of a moving modular inverse tree. [Varjú–Yu](https://arxiv.org/abs/2004.09358) also use lattice random walks and algebraic Diophantine conditions for real self-similar Fourier estimates; this is not a $p$-adic graph theorem.

[PROVED — PAPER] [Ostafe–Shparlinski](https://arxiv.org/abs/0902.3884) exploit controlled degree growth in triangular multivariate polynomial systems for finite-field orbit exponential sums and discrepancy. [Chang–D'Andrea–Ostafe–Shparlinski–Sombra, Thms 2.1, 2.7](https://arxiv.org/pdf/1702.01976) obtain lower bounds for lengths of reduced orbits outside exceptional primes/parameters under a complex preperiodicity finiteness condition, using elimination and height bounds. C/D average over **starts**, with a fixed prime, growing prime-power conductors and potentially exponential degree growth, not over successive terms of one fixed finite-field cycle.

### Classification ledger

[PROVED — PAPER] **Internal antecedents (Rounds 1–3).** Track B §4.1 contains T-B1 and the stationary linearizer; R2-B Theorems 1–3 give E, identity-output A and C; R3-P Theorem 3 gives D, and (13) is a special case of F.

[PROVED — PAPER] **External literature comparison.** “Not deduced from the compared statements” records only the scope of this comparison, not a certification of priority. A theorem concerning a different field or measure is not ruled out as inspiration; the point is the missing implication. The secondary checks were not used as novelty evidence.

|Component|Classification and reason|
|---|---|
|[PROVED — PAPER] Stationary coding, simple lifting, inverse disks, basic Fourier identities|Direct corollary of known theorem: full transitions, Hensel/degree-one inversion, finite group orthogonality.|
|[PROVED — PAPER] Nonstationary coding, mass and dimension, stationary linearization, moment/collision architecture, shifted digits, B|Natural generalization of known method: cylinder covers, normalized contraction, flattening, interpolation and local linearization.|
|[PROVED — PAPER] Entire inverses for arbitrary normalized pasts, finite symmetry obstruction and guarded separation|New proof mechanism in the comparison: the alternate-word fibers and rational affine group replace a jet or log-derivative criterion.|
|[PROVED — PAPER] A including uniform isometric output, T-B1 in its automatic polynomial form|Not deduced from the compared statements: fixed-prime all-conductor decay for all deterministic schedules and its strict counting consequence.|
|[PROVED — PAPER] Anchored stripping and sparse cluster induction with random content loss|New proof mechanism in the comparison: reduction-degree growth for C; infinitely many inverse zeros plus projective Taylor limits and conditional loss tails for D.|
|[PROVED — PAPER] C and D (including pairs)|Not deduced from the compared statements: anchor/count alternatives and effective conductors uniform in the gaps.|
|[PROVED — PAPER] Solo completion, E's proof and optimization, F, factorial-moment transfer below|Natural generalization of known method: harmonic completion, grid dispersion, Parseval, smoothing and inclusion-exclusion.|
|[OPEN] Separate originality of E's precise arbitrary-filter estimate, reflected two-digit optimization and individual examples|Originality currently unconfirmed. Compare Maynard's digital large-sieve bounds, Chow–Varjú–Yu's counting lemmas and classical additive large-sieve variants before singling out E. The special reflected argument already has internal antecedents.|
|[PROVED — PAPER] Independent-prime implementation and regular-block recodings|Natural generalization of known method: CRT and direct local changes of variable; not a result on independence of diagonal integers.|
|[OPEN] Independent priority of the rare-event and integer specializations|Originality currently unconfirmed; compare the non-autonomous setting of Rempe-Gillen–Urbański and the real sparse-spectrum applications of Baker–Khalil–Sahlsten before promotional use.|

[OPEN] Scope limit: the primary theorem statements, abstracts and accessible text above are not a full bibliography or an audit of all proofs. In particular the Papadimitropoulos thesis was available in indexed excerpts, with the scope cross-checked in Fraser–Hambrook; the original Denef–Sperber result was checked through Cluckers' explicit restatement, not an independent full reading of the 2001 article. A specialist should check those originals, the current versions of 2607.22001 and 2609.22881, and any local-field extensions of 2407.16699 for overlapping lemmas. Neither of the two indirect comparisons is needed to validate a proof here. The differentiated mathematical content for the draft is A, C and D together, not priority for a sieve inequality.


## III. Standalone theory: sharp boundaries and applications

[PROVED — PAPER] Standalone reading order: §§1–3 (coding, compact geometry, separation), §§4–7 (A–D), §§8–9 (E–F and counting), then §§11–12 below. No historical example, literature claim or external dynamical conjecture is needed. All probability assertions refer to the coded law unless ordinary integers are explicitly counted.

### 11. Sharp failures and limits of the hypotheses

[PROVED — PAPER] **Branching and mass.** One branch repeated gives a point mass; duplicating the same branch under two labels does not help. Even positive independent weights can fail without quantitative control: choose the other branch with probabilities $2^{-i-4}$ at $i\ge0$. By the union bound the all-first path has mass at least $7/8$, so every transform has modulus at least $3/4$. Correlating uniform binary choices by a single fair bit gives two atoms; at high conductors one can choose unit frequencies making their phase difference tend to zero (invert the unit part of their difference). Thus the full randomness cannot be replaced by mere uniform marginals. A simple full tree at $p=2$, $x(x-1)/2$, keeps all integers; a multiple root for $x^2/2$ keeps the even ball. A fixed finite-depth nonempty residue test always has positive periodic density. These falsify the corresponding strict counting shortcuts, not A.

[PROVED — PAPER] **Locally analytic and infinite alphabets.** On $r+3\mathbb Z_3$, $r=0,1$, set $f(x)=(x-r)/3$ and define it constantly on the unused class. This locally analytic system gives independent ternary digits 0,1. The primitive transform at numerator 1 has modulus $\prod_{j=1}^n\cos(\pi/3^j)$, bounded below uniformly: the first factor is $1/2$, and the remaining product is at least $1-\sum_{j\ge2}\pi^2/(2\cdot 3^{2j})>0$. At $X=3^n$ there are exactly $2^n$ nonnegative integers below $X$ in the infinite code. Thus even the strict interval improvement fails.

[PROVED — PAPER] For $N\ge2$ let
$$
 S_N(x)=\sum_{j=N}^{2N-1}\binom{2N-1}{j}x^j(1-x)^{2N-1-j},
 \qquad f_N=(x-S_N(x))/3.
$$
The binomial theorem gives $x^N\mid S_N$, $(1-x)^N\mid1-S_N$ over the integers. On $x=r+3t$, $f_N=t+3^{N-1}R_r(t)$ with integral $R_r$, so the two selected inverse branches are admissible and congruent to $r+3y\bmod3^N$ in coefficient norm. All jets of orders 2 through $N-1$ vanish at both roots for the forward maps, and formal inversion gives the same vanishing for the branches. Choosing the constant type $N$ at depth $N$ reproduces the affine transform above exactly. Hence no single positive power and constant work across this infinite alphabet even with fixed width and branching. This does not assert failure for every infinite alphabet.

[PROVED — PAPER] **Unequal widths and delayed splits.** At odd $p$, $f=x(x-1)(x-1-p)/p^3$ has admissible inverse balls $0+p^3\mathbb Z_p$ and $1+p^2\mathbb Z_p$: substitute and the linear coefficients are $1+p,-1$ respectively with higher coefficients divisible by $p$. Equal choice gives masses $1/2,1/2$ on balls of different radii, not a common full boundary. For example, if the next type has first digits 0 and 1, the second ball yields two residues at depth 3 by isometry, and the first yields only one. Before adding any restrictions, that second ball spans $p$ classes at depth 3 whereas the first spans one; the two actual first-step precisions are not interchangeable. This invalidates the fixed-scale argument, not necessarily decay for a different stopping-time model. Conversely $x(x-p)/p^3$ gives $-t+pt^2,t+pt^2$ on $0,p\bmod p^2$. Both digits agree modulo $p$, so a width-two imprimitive character can be constant there. The shifted-digit proof, not the unshifted strict moment maximum, applies.

[PROVED — PAPER] **Mixed support and degree.** At $p=3$, $f=x(x-1)/3$, the two tests $G_1=x^2-x+3^n x^3$, $G_2=-x$ at consecutive times and exponents $n,n-1$ ($n\ge2$) have product identically 1 and $R=n-1$. Even a nondivisible leading degree does not suffice if a forbidden lower power can survive in the limit. Conversely a single final quadratic is allowed. More generally if $\deg G<d_i$ at an earlier time then every positive power is safe, and sums of allowed powers are safe without monomiality. With unbounded final degree, take $f=(x^2-1)/3$: the code is supported on units and $G=x^{2\cdot3^{n-1}}$ is 1 modulo $3^n$ by Euler's theorem, despite unit coefficient. Without normalization even $p^n x$ is invisible.

[PROVED — PAPER] **Worst-word loss.** At $p=3$ let $b$ be the inverse of $x(x-1)/3$ fixing zero. Then $b/3+y=b^2/3$. Insert two linear unit terms one step apart, then cross $g\ge1$ more zero branches and add $3^{g+2}y$. The centered result
$$
 3^{-g-1}(b^{\circ(g+1)}(y))^2+3^{g+2}y
$$
has valuation exactly $g+1$ because $b^{\circ(g+1)}/3^{g+1}$ reduces to a unit times $y$. The coefficients arise for $R=g+3$ and exponents $R+g+1,R+g,1$. This word has probability $2^{-g-1}$. Thus a deterministic replacement for (8) is false even for three linear terms. An arbitrarily small derivative on a tiny cylinder causes no contradiction to B.

[PROVED — PAPER] **Coprimality.** Dropping it from E fails already for the binary tree of $x(x-1)/3$: at $Q=3^k$ take all $Q$ representatives, $R'=3$ and $T=\{0,1\}$. The true count is $H$, the proposed main term $2H/3$ with $o(H)$ error by A. This is different from dependence in a short window even for coprime moduli.

### 12. External applications

[PROVED — PAPER] **Theorem G (rare leading-residue visits).** Take any one of the nonstationary coded systems. For each $N$ fix any $N$ distinct increasing times $i_{N,1},\ldots,i_{N,N}$, with no minimum spacing, and a common endpoint $m_N$ at or after them. Write $t_j$ for precision to that endpoint and choose integers $l_N$ with $l_N/\log N\to\infty$. Define the normalized least residues
$$
 Z_{N,j}=\frac{X_{i_{N,j}}\bmod p^{l_N+t_j}}{p^{l_N+t_j}}\in[0,1).
$$
For any fixed $\lambda>0$ and deterministic moving circular targets $a_{N,j}$, the number $V_N$ of $Z_{N,j}$ in $[a_{N,j},a_{N,j}+\lambda/N)$ modulo 1 converges in distribution to $\mathrm{Poisson}(\lambda)$, uniformly over deterministic schedules, times and centers for fixed $\lambda>0$, fixed finite data (primes, alphabets, degree and content bounds), and a fixed precision sequence $\{l_N\}$. In particular $N\min_j Z_{N,j}$ tends to the mean-one exponential law. The same statements hold for normalized CRT residues under F with the primes, alphabets, degree and content bounds fixed independently of $N$, and with the nonfinal rule wherever a later sampled observation is possible.

[PROVED — PAPER] The common endpoint is intrinsic: pulling a residue at time $i$ forward loses its accumulated precision, so these are the leading portions of the successive readable residues of **one** trajectory at a shared terminal resolution. They need not be independent even for consecutive times. Each interval cuts out a cyclic interval with discrete volume $\lambda/N+O(p^{-l_N})$ for large $N$. For any fixed $r$ distinct indices, F with $s=r$ gives joint probability $(\lambda/N)^r+O_r(e^{-c_r l_N})$, reducing $c_r$ for rounding. If the last selected time is earlier than the endpoint, the unused precision increases the effective exponent. In the CRT case use $2^{-l_N}$ in the rounding bound. Summing over ordered distinct indices gives
$$
 \mathbb E(V_N)_r=(N)_r(\lambda/N)^r+O_r(N^r e^{-c_r l_N})\longrightarrow\lambda^r ,
$$
where $(x)_r=x(x-1)\cdots(x-r+1)$. No rate uniform in $r$ is required.

[PROVED — PAPER] For completeness, for integer $k\ge0$ truncate $\sum_{j\ge0}(-1)^j\binom{k+j}{k}\mathbb E\binom{V_N}{k+j}$ after an even or odd index. These are upper and lower bounds for $\Pr(V_N=k)$: at a fixed count $v\ge k$ factor out $\binom vk$ and use the partial alternating sum of $\binom{v-k}j$, which before exhaustion is $(-1)^J\binom{v-k-1}J$ for $v>k$. For $v<k$ all terms vanish. First let $N$ grow at fixed truncation, then let the truncation grow; both limits give $e^{-\lambda}\lambda^k/k!$. This also gives uniform convergence in law by the first moment tail bound. At center zero the void event is $N\min_j Z_{N,j}\ge\lambda$, proving the assertion at all continuity points. This is a shrinking-target statistic, not an assumption of mixing or a claim of Poisson visits to a fixed low-digit cylinder.

[PROVED — PAPER] **Theorem H (integer points of varying bad-reduction systems).** At $p=5$ choose arbitrarily at each step between
$$
 f_0(x)=x(x-1)/5,\qquad f_1(x)=x(x-1)(1+5x)/5 .
$$
For every schedule the compact set $K$ of $5$-adic starts with all iterates integral has dimension $\alpha=\log_5 2$. Uniformly over intervals of length $X\ge2$,
$$
 \#(K\cap\mathbb Z\cap I)\ll X^{\alpha-\epsilon}
$$
for some constants $\epsilon,c>0$, already for the relaxed test through $\lceil c\log X\rceil$ steps. Both numerators reduce to $x(x-1)$ with exactly two simple roots, so §1 exhausts all integral branches and gives dimension and count $2^k$ at precision $k$. Apply A and §8 with $0<\delta<\min(\delta_0,\alpha,1/2)$ and any $0<\epsilon<\delta(1-\alpha)/(1-\delta)$. This is a genuine saving over the covering bound even for aperiodic switching between degrees two and three. For integer starts denominators involve only 5, so successive local integrality is ordinary integrality by induction. The transition $1\mapsto0\mapsto0$ shows that the set is not vacuous. No equality with a global Julia set is needed.

[OPEN] Further problems: replace common widths by random stopping scales with controlled overshoot; decide whether all unanchored dense chains admit a meaningful uniform bound after excluding approximate graph relations; quantify the compactness constants; and determine whether the superlogarithmic terminal precision in G can be lowered to a fixed multiple of $\log N$. These are not steps in the proofs. No xhigh follow-up is needed to establish the scoped theorems; an effective-exponent or unequal-width project would be a separate reason for one.


## IV. Verification record and manuscript decision

[EXACT COMPUTATION] Reproduction from the repository root: `python3 -B theory-exploration/round4/r4-F/verify_r4_f.py`. The verifier uses only standard-library integers, fractions and finite sets/counters. Assertions must be enabled. During development a zero initial polynomial represented as an untrimmed pair triggered an empty minimum in the stripping test (exit 1); canonical trimming fixed the test without dropping zero initial coefficients. The corrected run exited 0.

[EXACT COMPUTATION] The run checked the flat quartic, full and delayed trees, unequal widths, arbitrary-jet approximants for $2\le N\le9$, finite normalized histories and inverse identities, affine symmetries on a finite sample, guarded ratios, derivative interpolation, negative-valuation stripping, mixed-degree support, exact resonances, and the loss event against independently sampled suffixes. The 32 shifted-width schedules gave the asserted carry bounds; the separate four-letter slope experiment gave mean collision $17/256$. There were 242 nonzero stripping patterns and 420 grid/filter trials. For the six-letter alternating gap, the capped cubic loss histogram was $1:32,\ 5:16,\ 6:16$. Local lift, jet, content and rational log checks also passed.

[EXACT COMPUTATION] For H the script compared direct integer iteration with inverse coding in both signed windows of length $5^5$ on all 32 schedules. For G it checked joint indicators and exact truncated inclusion-exclusion on 1,024 paths, with factorial sums of orders 0 through 5 equal to $1024,1082,948,678,264,0$. The separate CRT test gave 256 linked pairs. These are finite checks, not numerical proofs of decay, Poisson convergence, compactness or novelty.

[PROVED — PAPER] **Gate: produce the mathematical draft.** The chain closes for the fixed finite alphabet and stated observation classes. The comparison distinguishes the normalized-past symmetry argument and the bounded-count, unbounded-gap theorem from the reviewed real, Haar and symbolic results. G and H are independent proved applications. The open questions above are extensions or questions of priority, not dependencies of the stated theorems. The manuscript contains the standalone theory, not the historical block calculation.

[OPEN] Typesetting status: source structure was checked, but no local LaTeX engine was available to verify compilation or page layout. A specialist bibliography review remains appropriate before circulation. No claim of priority, external validation or journal readiness is made.

