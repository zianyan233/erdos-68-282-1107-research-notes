<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# Task 038 · R7-A | Carry control and Fourier pressure at the Fan–Liao transition

## 1. Result and scope

Here “admissible” means Fan–Liao: $q=p^e$ with $p$ an odd prime and $e$ positive and even. The broader structural class (4) allows every odd prime power $q=p^e\ge9$ with $e\ge1$.

[PROVED — PAPER] **For every admissible $q\ge 2^{20000}$, uniformly in the parameter $a$, the four minima in the question are**
$$
 \boxed{ k_{\rm cov}=q-1,\qquad k_{\rm pos}=q,\qquad
 k_*=q,\qquad k_{\rm reg}=q. }
 \tag{1}
$$
Here $k_{\rm reg}$ follows R6-A §4: positive lower and finite upper bounds, uniform in $y$, on the **whole fiber's** $\mathcal H^{s_k}$, $s_k=k\log_q2-1$, in the max metric. There is a distinction in the question's parenthesis. If one requires Ahlfors estimates on **every ball** in every fiber, write $k_{\rm loc}$ instead. For the same range $q\ge 2^{20000}$,
$$
 k_{\rm loc}=q+1.
$$
In fact, for **each** admissible $q,a$ there is a target at arity $q$ where local Ahlfors regularity at $s_q$ fails. This does not refute the dimension identity.

[OPEN] The unrestricted universal identity, including $q=9$, is not decided here. No separation of $k_*$ or $k_{\rm reg}$ between two parameters at the same small $q$ is proved. The large-$q$ theorem excludes such dependence outside a finite range. Its explicit cutoff is intentionally coarse.

[PROVED — PAPER] **All sizes.** Put $B=\lceil\log_2 q\rceil$. Besides the R6-A bounds one has, for $q\ge25$,
$$
 \inf_y \dim_H F_q(y)\ \ge (q-2B)\log_q2.
 \tag{2}
$$
A weighted version in §3 gives $s_q-1/2-O(1/\log q)$ as a lower bound, and in particular $\inf_y\dim_H F_9(y)\ge\log_9 14$ at $q=9$ instead of the R6-A bound $1/2$. For all sizes there is a computable pressure test (§§5–7): if it returns an even zero-pressure index $l$, then with $M=l+1$,
$$
 \begin{split}
 q\le k_* \le k_{\rm reg}&\le \max(q,M+2B),\\
 q+1\le k_{\rm loc}&\le \max(q+1,M+2B) \qquad(q\ge25).
 \end{split}
 \tag{3}
$$
For $q=9$ the sufficient bound $M+q-1=M+2B$ works for both. The higher-jet test gives $M=O(q^{99/100})$; it is the number of **smoothing variables**, not a covering threshold. This gives (1). A separate explicit test in §7 gives $l\le 16q\,2^{\lceil\log_2\log_2 q\rceil}$ for $q\ge25$. Together they give $k_{\rm reg}, k_{\rm loc}\le(2^{19}+1)q$ over the entire family, with much smaller bounds from (19) at the tabulated sizes. All minima use nonnegative expected exponents where these are required; no monotonicity of the dimension-equality property is presumed.

[EXACT COMPUTATION] Using just the one-digit input to the pressure recursion, without the asymptotic higher-jet improvement:

| $q$ | certified $l$ | sufficient arity for both measure notions | R6-A sufficient arity |
|---:|---:|---:|---:|
|9|52|61|108|
|25|248|259|836|
|49|630|643|3204|
|81|1220|1235|8748|
|121|2032|2047|19524|
|169|3078|3095|38084|

These are sufficient indices, not estimates of the actual minima. The script gives integer enclosures for the first two numerical columns after $q$.

**Rigor convention.** Labels govern the ensuing claims until changed. [PROVED — PAPER] means a written proof, not independent certification; [EXACT COMPUTATION] is finite; [OPEN] is unresolved. The other tiers are [CONDITIONAL], [PROOF CANDIDATE], [CONJECTURE], [LEAN VERIFIED]. No formal verification or priority claim is made.

## 2. A class of repellers and the transfer

[PROVED — PAPER] **Structural theorem.** Statements (1)–(3), the pressure test and the local obstruction hold for the following stationary binary systems over odd $p$, $q=p^e\ge9$, $e\ge1$ (use $q\ge25$ where specified, or $4B+4\le q$ for the controller). Set $u=qd$, $d$ a unit, and take
$$
 b_s(x)=s+u x+\frac{s}{2}u^2x^2+
             \sum_{j\ge3} c_{s,j}u^jx^j,\qquad
 s=\pm1,\quad c_{s,j}\in\mathbb Z_p .
 \tag{4}
$$
For sizes between 9 and 25 without the controller, $M+q-1$ suffices. In the Fan–Liao case $A=qa$, $d=(2A)^{-1}$, $C^2=1-1/a$, $C\equiv1\bmod q$. With $c=1/\sqrt{1-a}$ first use $K=c^{-1}J$ as in R5-F §D, then conjugate by the **unit** $C$:
$$
 C^{-1} w_s(Cx)=u x+s\sqrt{1+u^2x^2}.
$$
This is (4), since the formal square root at one divides only by 2 in coefficient recursion. The new target is $y/C$; dimensions and measures do not change. We work in (4) until the computations, where the stated original $w_s$ are used. The hypotheses on $a$ force even $e$ since $v_p(1-a)=-e$. The two branches exhaust the bounded orbits: on units $f(z)=az+(1-a)/z$ stays integral just when $z^2=1\bmod q$; nonunits inside the unit disk escape through the exterior or the pole, and exterior norms grow. This is the scaled coding of R5-F §D and R6-A Part I, not a new identification of the rational invariant set.

Write $K'$ for the coded set of (4), $\nu$ for its fair law. Distances contract by exactly $q^{-1}$ at each step, by divided differences. Two codes first differing after $n$ common letters are at distance $q^{-n}$. For a length-$n$ word $W$, written outermost first, let
$$
 U_W=[W]/u^n,\qquad [W](x)=W(x)-W(0).
$$
It is an integral restricted series, reducing coefficientwise to $x\bmod q$. Put $h_W=\sum_{l<n}s_l s_{l+1}$ (indices start at 1), and $\sigma_W=s_n$ or 0 for the empty word. Then
$$
 U_W(x)\equiv(1+u h_W)x+\tfrac12 u\sigma_W x^2\pmod{q^2}.
 \tag{5}
$$
Indeed $U_{Wb_s}=[U_W\circ b_s]/u$; the old quadratic adds $u\sigma_W s$ to the slope, and integral differencing preserves the discarded precision. For a compatible tuple set $t=(y/C-\sum_i W_i(0))/u^n$ in the rational case, using the actual target instead of $y/C$ in general. Exactly the columns $s$ with number of pluses congruent to $j=(k+t)/2\bmod q$ lift. Update
$$
 t'=(t-\sum_i U_{W_i}(s_i))/u,\qquad
 U_i'=[U_i\circ b_{s_i}]/u.
 \tag{6}
$$
In particular, comparing columns with **equal actual plus counts**,
$$
 j'(s)-j'(\tilde s)=-\tfrac12\sum_i h_i(s_i-\tilde s_i)\pmod q.
 \tag{7}
$$
At $k=q$, E means $j=0$ (both pure choices), I means $j\ne0$ (a mixed column). The E difference $t'(+)-t'(-)$ is $-2(1+d\sum_i h_i)/d\bmod q$. Thus $H=1+d\sum h_i$ of R6-A (8) is relevant, but vanishing of $H$ does not make an absorbing state.

The first digit and lifting give $k_{\rm cov}=q-1$. At $q-1$ pure diagonals are forced forever at $(q-1)x$, $x\in K'$, whereas at $q$ there are at least two choices everywhere, giving $k_{\rm pos}=q$ by equal splitting. Empty fibers below coverage and $2^{q-1}>q$ give the lower obstruction for $k_*$ and $k_{\rm reg}$. These parts reproduce R6-A §§1–3, checked in R6-redteam §4.1. The stronger pruned bound there uses only (5)–(6).

## 3. Controlling the next carry without controlling the target

[PROVED — PAPER] **Escape from E.** From every compatible node at arity $q$ there is a finite continuation to I. At the root $\sum U_i$ is nonconstant in characteristic zero. Immediately after any mixed column this follows from the quadratic coefficient in (5): $\sum \sigma_i=2r-q$ is nonzero modulo $q$. A pure step preserves nonconstancy by composition with a common branch, subtraction and scaling. Here a restricted series vanishing on an infinite set in $\mathbb Z_p$ is zero: expand at an accumulation point and use dominance of the first nonzero term near it, then translate back. If all continuations were E, every common future code would solve the same equation $\sum U_i(x)=t$ on $K'$, a contradiction. This argument does not bound the waiting time. In particular one may prescribe a specific pure step at E and still return to I.

**Programming one pair.** Assume $4B+4\le q$. Reserve $B$ bank pairs and one extra pair. An already parked pair has equal previous signs, and is kept equal in each subsequent column until released. Its difference
$$
 z=(h_i-h_j)/2\pmod q
$$
is then unchanged. With opposite previous signs and opposite new signs it is likewise unchanged. We can use the other coordinates as fillers: after specifying one working pair, the remaining singletons and any number of equal pairs realize every count from 0 to their total size, since at least one singleton remains. A split of the working pair is possible at any I; an equal pair can always take the majority sign. At E equal pairs are automatic.

Start after at least one column. If necessary make the working pair equal, and return to I; the E waiting steps preserve equality. From previous equality one can move $z$ to $z+2\tau$, $\tau=\pm1$, with equality restored, **whenever the destination is nonzero modulo $q$**:

1. Split so the first sign is $\tau$ times its previous sign. Now $z_0=z+\tau$.
2. If the previous orientation is $(o,-o)$, closing with both signs $\tau o$ adds $\tau$. At E either closure is available. At I the desired closure can fail only for a single minority slot, $j=\tau o\bmod q$.
3. If it fails, split again, keeping the same fillers for both orientations. The difference remains $z_0$. By (7) the two following indices have form $b-o z_0$, for $o=\pm1$. If both closures were blocked, $-2z_0=2\tau$, contrary to the destination condition. Choose the successful orientation and close. Return to I if needed.

Since 2 generates the additive group, deleting vertex 0 from its cycle leaves a connected path. From 0 one can leave as well. Thus any specified nonzero parked difference can be reached. Previous parked pairs are unaffected. All choices here use the actual target and finite current histories; this is not a claim that the carry itself has finitely many states.

**Start the bank.** Plan that after the initial split of bank pair $i$, $0\le i<B$, it will have $2z_i=2^i\bmod q$. Park it at the desired $z_i$ minus one of $\pm1$, choosing a nonzero parking value. The corresponding first split is then prescribed relative to its previous common sign. Park the extra pair at $z=B+1$. Two distinct capacity checks are needed.

* At I split just the extra pair among the parked pairs, keeping fillers fixed when comparing orientations. The next indices differ by $2(B+1)$ up to sign. Their circular distance is $2(B+1)$, so some choice gives an index at distance at least $B+1$ from zero. The extra pair now has $z=B$ or $B+2$.
* There is room for all $B$ prescribed splits **and another split of the extra pair**. Again compare the extra orientations with the other signs fixed. The circular distance is at least $2B$, since $q\ge4B+4$. Choose the orientation giving distance at least $B$ from zero for the next index.

**What the bank buys.** At the node **after** these two columns the bank has opposite previous signs and the desired $2z_i$. Now every bank column of opposite signs preserves the differences and uses $B$ pluses. Swapping orientations changes the following index by the individual $2z_i$ up to sign. The subset sums of the powers $2^0,\ldots,2^{B-1}$ cover $\mathbb Z/q$. Thus the bank alone covers an **entire one-digit ball** in its normalized sum, namely the ball with bank index $B$: choose orientations setting the following bank index to $B$, and repeat. The second capacity check lets us fix one column of the complementary coordinates so the residual belongs to this ball, since $B\le j\le q-B$. Every further continuation of those complementary coordinates is allowed, with a suitable bank continuation. Projecting onto this free product of cylinders proves (2); no estimate of a hitting probability was needed. The same permanent-split construction, with arbitrary initial histories chosen freely rather than matched to $y$, gives nonempty interior of $2B K'$: prescribe equal signs and relative changes to produce the desired differences, then keep splitting. For that last assertion one can just keep the first member constant and make the second change sign a prescribed number of times modulo $2q$ to get each desired difference and final opposition.

**One more variable.** For arity $q+1$, every residue allows a split of a working pair, and also allows either prescribed equal sign: counts $1,\ldots,q$ suffice for splits, $0,\ldots,q-1$ for two minuses and $2,\ldots,q+1$ for two pluses. These ranges still apply with parked pairs by the filler argument. Thus steering needs no E lemma and works from arbitrary simultaneous normalized histories, even limits of them. The same two capacity checks suffice, using the representative $j$ once it is far from zero. Larger arities can freeze all excess coordinates first; after reaching the bank ball, only their finite prefixes through that ball's digit need stay fixed.

### A weighted lower bound, including $q=9$

[PROVED — PAPER] Use only $L$ permanently split pairs, where $4L+4\le q$, with any desired nonzero differences $2z_i=w_i^*\bmod q$, $1\le i\le L$. The programming and the two capacity checks just proved apply verbatim with $L$ in place of $B$ and the extra pair parked at $L+1$. In particular the start node has $L\le j\le q-L$. With representatives $0\le j<q$, define
$$
 W(j)=\binom{q-2L}{j-L},\qquad
 D_L=\min_{b\bmod q}\ \sum_{S\subseteq\{1,\ldots,L\}}
       W\left(b+\sum_{i\in S}w_i^*\bmod q\right),
$$
using zero for an out-of-range lower index. At a positive-weight node there are $W(j)$ assignments off the pairs. For each one, (7) gives a translate of the indicated subset sums for the child indices, **with multiplicity**. Hence the sum of child weights is at least $D_L W(j)$. If $D_L>1$, discard weight-zero children and split proportionally to the remaining weights. Telescoping bounds the mass at relative depth $n$ by $\max W\cdot D_L^{-n}$. The starting prefix can depend on the target and costs only a fixed factor for that fiber. Thus
$$
 \dim_H F_q(y)\ge\log_q D_L\quad\text{for every }y .
$$

[EXACT COMPUTATION] At $q=9$, take $L=1$, $w_1^*=4$. The nine sums $W(j)+W(j+4)$ are $35,36,28,28,36,35,22,14,22$. At $q=25,49$, using $L=2$ and weights $(6,12),(12,24)$ respectively gives $D_L=232602,1293253143930$.

[PROVED — PAPER] In general take $L=\lfloor\log_2\sqrt q\rfloor$, $h=\lfloor q/2^L\rfloor$, $w_i^*=2^{i-1}h$. For the admissible sizes $4L+4\le q$. Subset sums form a cyclic list of spacing $h$ except for the closing gap $h+(q\bmod 2^L)\le3\sqrt q$. Every translate therefore has an index within $O(\sqrt q)$ of $q/2$. With $m=q-2L$ this gives $D_L\gg 2^m/\sqrt m$: the central binomial coefficient has this lower bound since a fair binomial of variance $m/4$ puts at least $3/4$ of its mass within $\sqrt m$ of its mean, and moving $O(\sqrt m)$ positions costs at most a constant factor by the consecutive coefficient ratios $1-O(1/\sqrt m)$ in that range. Since $2^{2L}\le q$, this proves the quoted asymptotic lower bound without the pressure theorem. For larger arities one can add $(k-q)\log_q2$ to this lower bound. Indeed, for any smaller exponent on the $q$-fiber, its Hausdorff measure is infinite for every complementary choice. Slice a sequence of fine product-ball covers over the free fair coordinates and use Fatou; projection onto those coordinates costs at most a constant times radius to $(k-q)\log_q2$.

## 4. From smoothing to fibers, and the local obstruction

[PROVED — PAPER] Suppose every sum of $M$ independent outputs $U_i(X_i)$, $X_i\sim\nu$, has continuous density, uniformly bounded above with uniform convergence of the finite residue densities. Here the output class $\mathcal U$ consists of integral restricted series reducing coefficientwise to an affine unit map modulo $q$. It contains $U_W$, all unit multiples and translates, and is stable under $[U\circ W]/q^{|W|}$. Additional variables preserve these estimates by convolution. The pressure argument below supplies precisely this assumption.

At $k=q$ with $q-2B\ge M$, the complementary sum after the finite prescriptions in §3 has a continuous density of integral one, so is positive somewhere. In original coordinates its support lies in the complementary ball chosen there. Reflecting any point of positivity about the target (taking $y/C$ minus the point) gives a point of the bank support, by the entire-ball conclusion. The convolution at the target is strictly positive by continuity and the definition of support. The restricted product cylinders have positive probability, so the original continuous density is positive there too (domination of continuous densities holds everywhere). Compactness gives a positive minimum. At $k\ge q+1$, $k-2B\ge M$, the same proof works uniformly over all simultaneous histories. In detail, the closure of the tuples $(U_{W_i})$ for equal lengths in the uniform topology on functions is compact: the maps are 1-Lipschitz with compact range, or one can diagonalize on all residues. Induction on word length gives $U_W(x)=\sum_{k\ge1}a_{W,k}x^k$ with $a_{W,k}\in q^{k-1}\mathbb Z_p$, so coefficientwise compactness and uniform decay keep the compact uniform closure in $\mathcal U$ coordinatewise and preserve normalized tails modulo every $q^N$ in the limit. For a convergent sequence also pass to fixed last signs and $h_i\bmod q$; (5)–(7) and all future update rules persist by taking limits at each finite precision. Empty histories may simply take a first column. Finite residue densities are continuous in this topology and target, and convergence is uniform. Thus the minimum over this closure and targets is positive. For $M+q-1$ variables there is the simpler argument that $q-1$ coordinates already have full support by lifting, also for simultaneous histories. This gives the small-size fallback.

Here and below Haar probability on $\mathbb Z_p$ is the reference. At any covered arity let $g$ be the original sum density, $g_P$ that of the normalized tails for a compatible product $P$ of depth $n$, and $t$ as in (6). With $g$ bounded below and $g_P$ bounded above, the consistent probabilities
$$
 \pi_y(P)=2^{-kn}q^n g_P(t)/g(y)
 \tag{8}
$$
and zero on incompatible products give a law on the exact fiber. This follows by conditioning on target congruences at increasing depths, or the finite decomposition of continuous densities. A depth-$n$ ball meets at most one product, so $\pi_y(P)\ll q^{-ns_k}$. Conversely the depth-$n$ count is $(2^k/q)^n$ times the averaged density on the target ball, hence $\ll q^{ns_k}$. Covers and the probability bound give both whole-fiber measure estimates. If also all $g_P$ have a common positive lower bound, (8) gives local two-sided ball estimates, interpolating between block scales. This is the conditioning argument of R5-F §D and R6-A (13), with **different positivity requirements** at the root and below it.

**Why the stronger conclusion is false at $q$.** Fix any common depth prefix tuple of $q$ words $P_i$, and any $m\ge1$. We can extend it to common depth $N$ so that
$$
 \sum_{i=1}^q U_{W_i}(x)\equiv0\pmod{q^m}\quad\text{for all }x.
 \tag{9}
$$
Let $S=b_+$ and $T=b_+\circ b_-$, with fixed points $\xi,\zeta$, respectively. Put
$$
 L=S'(\xi)/u,\quad D=T'(\zeta)/u^2,\quad R=D/L^2.
$$
By (4), $L\equiv1+u$, $D\equiv1-2u$, $R\equiv1-4u\bmod q^2$. The powers of $R$ exhaust $1+q\mathbb Z_p$ modulo $q^m$: $v_p(R^{p^j}-1)=e+j$ by binomial expansion for odd $p$.

Append $T^{r_i} S^{n-2r_i}$ to $P_i$, with $r_i\ge m$ and $n-2r_i\ge m$; choose $n$ large enough in advance for a complete exponent period. Factor out the common innermost $S^m$. Modulo $q^m$ the normalized output equals $U_{S^m}$ times the normalized derivative of the remaining outer word evaluated at $\xi$. Indeed its centered input varies by $q^m$, and $S^m(0)\equiv\xi\bmod q^m$; normalized Taylor remainders have integral coefficients. This derivative is, modulo $q^m$,
$$
 L^{n-2r_i-m}
 \frac{P_i'(T^{r_i}\xi)}{u^{|P_i|}}
 \prod_{h=0}^{r_i-1}\frac{T'(T^h\xi)}{u^2}.
$$
Increasing $r_i$ by one multiplies it by $R$ modulo $q^m$, since $T^h\xi\equiv\zeta$ for $h\ge m$. Each multiplier of $U_{S^m}$ is $1\bmod q$. After fixing $q-1$ of them, their negative sum is also $1\bmod q$, so the last can cancel them. This proves (9).

Follow this extension by $m$ all-plus columns and iterate with unbounded $m$. Take the actual sum of the resulting tuple for the target. In each designated depth-$N$ ball, only the two pure choices occur at each of the next $m$ levels: every common continuation matches through those levels by (9), and once a pure choice matches, (6) allows only pure choices. Thus this part of the fiber is covered by $2^m$ depth-$(N+m)$ balls. Any local Ahlfors lower bound on the first ball and upper bounds on the last balls would give $1\ll(2q/2^q)^m$, impossible. This proves the obstruction even for one fixed fiber per parameter. It is **not** an upper cover of the entire fiber at these relative costs. In particular unbounded runs of flat jets along a single path coexist with (1).

## 5. A pressure inequality from independent derivative comparisons

[PROVED — PAPER] Use base-two logarithms in §§5–7. For $\mu=U_*\nu$, $U\in\mathcal U$, write $\widehat\mu_n(h)=\int e_{q^n}(hx)\,d\mu(x)$, with the positive exponential convention. Put
$$
 H_l(n)=\sup_U\sum_{h\bmod q^n}|\widehat\mu_n(h)|^l,\qquad
 P_l=\limsup_n n^{-1}\log H_l(n),\qquad
 C_b=q^{-1}\sum_{j\bmod q}|\cos(\pi j/q)|^b .
$$
$P_l$ is nonnegative, decreasing in the weak sense, and convex by Hölder. For even $l$, $H_l(n)$ is submultiplicative: orthogonality expresses the moment as $q^n$ times a match probability of two $l/2$-fold sums. After conditioning on all first-block words, the next match probability costs at most $q^{-m}H_l(m)$ by Fourier inversion and Hölder on the distinct normalized outputs. Consequently
$$
 P_l\le m^{-1}\log H_l(m),\qquad
 P_l\le\log(qC_l),\qquad
 qC_l=q\,2^{-l}\sum_{r\equiv l/2\ (q)}\binom lr .
 \tag{10}
$$
The second bound uses the uniform pair of digits with unit difference. More generally $b$ such independent pairs give any residue probability at most $C_b$, even with different steps, by Hölder. Also $C_b\le1/q+\sqrt{2/(\pi b)}$ by $\cos x\le e^{-x^2/2}$ on $[0,\pi/2]$ and comparison with the Gaussian integral.

**Pressure descent.** For every even $k\ge4$ with $P_k>0$,
$$
 \boxed{\quad
 \delta\ \le\ a_0(P_{k-2}-P_k)+2P_{k/2}-P_k,\quad
 (a_0,\delta)=(2,1)\ \text{or}\ (3b,-\log C_b),\quad b\ge2.
 \quad}
 \tag{11}
$$
The term $P_{k-2}$ pays for removing only two coordinates from a prefix constraint. The second option uses many independent slope tests in each of these two coordinates. Here $a_0$ is a length ratio, unrelated to the rational parameter.

**Derivative comparison.** Write $\Lambda_W=W'/q^{|W|}$, including an initial $U$ without counting it as a letter. For two length-$m$ words differing just before a common inner suffix of length $h<m$, the ratio of normalized derivatives, allowing arbitrary older normalized histories from $\mathcal U$, satisfies
$$
 v_p(\mathcal R(x)-\mathcal R(y))=e(h+1)+v_p(x-y)\qquad(x\ne y).
 \tag{12}
$$
Cancel the shared suffix derivative. At the unequal letters $b_s'/u=1+s u x\bmod q^2$, whereas the older normalized derivatives evaluated at $b_s(x)$ are constant modulo $q^2$, since their nonconstant terms are divisible by $q$ and the argument varies by $q$. Thus the quotient has linear coefficient of valuation $e$ and higher coefficients in $q^2\mathbb Z_p$, up to a unit factor. Reinsert the common suffix. This is the R6-A comparison, valid also for (4).

Split $n=N+m$, $N=a_0m+O(1)$ with the excess $0\le N-a_0m\le a_0$ fixed as extra outer letters. For $a_0=3b$ use the prefix
$$
 (\text{extra})\, G_1 L_1 V_1\cdots G_b L_b V_b,
$$
all displayed blocks of length $m$. Condition on the extra letters, guards $G_i$ and words $V_i$, leaving the $L_i$ independent fair. Write $c$ for the normalized derivative at 0 of the full prefix with its output, $V=V_b$. By Taylor expansion modulo $q^{N+m}$ the suffix contribution after subtracting the center and dividing by $q^N$ is
$$
 cY,\qquad Y=[V](X)/V'(0),\qquad X\sim\nu .
 \tag{13}
$$
Here the outer normalized expansion at $V(0)$ loses no precision since $[V]$ is divisible by $q^m$. $Y$ has an allowed output. For $a_0=2$ use just $LV$ after the extra letters.

Let $\rho_j$ be the conditional distribution of $c\bmod q^j$ for $1\le j\le m$. We claim
$$
 \mathbb E\sum_c\rho_j(c)^2\le {\rm poly}_b(j+1)\,2^{-\delta j}.
 \tag{14}
$$
Compare two independent draws of all hidden words with the conditioning shared. Modulo $q^j$, the derivative ratio factors into the product of the ratios for $G_i L_i$ versus $G_i\widetilde L_i$ evaluated at $V_i(0)$. Indeed the arguments after each $V_i$ can be discarded in evaluating those factors; the derivatives of $V_i$ themselves cancel because the next **guard** already makes their two input points equal modulo $q^m$ (the final input is fixed). The extra outer derivative cancels for the same reason. In the two-block case incorporate the extra letters into the older output.

For fixed compared hidden words let $h_i$ be the matching suffix length, $m$ for equality. By (12), ratio $i$ has an independent binary digit of unit difference at each block position $t=h_i+1,\ldots,j-1$ (positions start at zero), conditional on its earlier revealed input letters. This follows by revealing $V_i$ from the outside one letter per active position; the remaining letters cannot affect that position. Multiplication of unit factors only multiplies each current difference by a unit. Thus conditional on the hidden words the probability of product one is at most $\prod_{t<j} C_{b_t}$ with $b_t$ active factors and $C_0=1$. For $a_0=2$ the sharper single-pair cost $1/2$ gives $(j+1)2^{-j}$ by averaging the geometric suffix length.

For the guarded version put $r_i=\min(j,h_i+1)$. A vector of delays costs at most $2^{b-\sum r_i}$ by independence. Since $C_{v+1}/C_v\ge C_1\ge1/2$ by moment log-convexity and $C_1\ge C_2=1/2$, we have $C_{b_t}\le2^{b-b_t}C_b$ and $\sum_{t<j}(b-b_t)=\sum r_i$. Summing over at most $(j+1)^b$ vectors proves (14). All constants may depend on fixed $q,b$; $n$ tends to infinity first.

**Averaging a pair of suffixes.** On the frequency shell of exact block depth $j$ (characters modulo $q^j$ with $q\nmid h$), the unconditional function
$$
 f(h)=\mathbb E_{\rm prefix}|\widehat{\mathcal L(Y)}_j(hc)|^{k/2}
$$
has squared counting norm at most
$$
 q\,{\rm poly}_b(j+1)\,2^{-\delta j} H_{k/2}(m)^2 .
 \tag{15}
$$
To see this, first freeze the conditioning of (14). On each orbit under units, average the function $|\widehat{\mathcal L(Y)}_j|^{k/2}$ against $\rho_j$. For each point mass of that function the resulting squared norm is at most $q\sum\rho_j^2$ by grouping cosets of its stabilizer, whose size is $p^{v_p(h)}<q$. The triangle inequality bounds the norm by this square root times the function's sum. Sum squared estimates over orbits, use the embedding of frequencies into depth $m$, then Jensen and (14). This handles partial $p$-conductors.

**Putting the constraint back.** In the $k$-variable match for $H_k(n)$, condition on all prefixes. Invert the suffix constraint and take absolute values, retaining the prefix-match indicator multiplied by $q^N$. Frequencies of depth at most $j_0=\lfloor(1-\epsilon)m\rfloor$, $0<\epsilon<1$, cost at most $H_k(N) H_k(j_0)$ by Hölder. At a higher frequency let $a_i$ be the individual absolute suffix coefficients. By the geometric-arithmetic mean inequality $\prod a_i$ is at most the average of $(a_i a_l)^{k/2}$ over distinct unordered pairs. For each pair fix their prefixes; the remaining $k-2$ coordinates satisfy the prefix constraint at cost at most $q^{-N}H_{k-2}(N)$, by inversion and Hölder. The two selected prefixes now average **independently without matching**, so (15) and Cauchy–Schwarz apply. Uniformly,
$$
 H_k(n)\le H_k(N) H_k(j_0)+
 {\rm poly}_{q,b}(m+1)H_{k-2}(N)\,2^{-\delta j_0}H_{k/2}(m)^2 .
$$
On the exponential scale per $m$, the left limsup is $(a_0+1)P_k$ and the first term has strictly smaller exponent if $P_k>0$. The second must account for the limsup. Let $\epsilon\downarrow0$ to get (11). No conditional independence of slopes *given* a match was used.

## 6. Higher jets: a block moment saving

[PROVED — PAPER] The digit estimate alone is not used to reach sublinear smoothing. For every even $l\to\infty$ with $l\le q$,
$$
 P_l\le \log q-\left(\tfrac12+\tfrac1{90}\right)\log l
 \qquad\text{for all sufficiently large }l,
 \tag{16}
$$
uniformly in (4). There are two issues: finding many independent directions at the same precision, and avoiding a lattice loss from taking a Walsh transform of an entire cube of phases modulo one. We lift only near-maximal coefficients and use **raw differences on small faces**, not division by the size of the whole cube modulo one.

### 6.1. Matching faces

Fix block size $m$ and let $Z(s)=U(b_{s_1}\cdots b_{s_m}(0))$. For a set $T$ of sites denote by $\Delta_T$ the unnormalized alternating sum over the signs there, weighted by their product, with all other signs fixed. Take site $a$ and a matching of $r$ disjoint nearest-neighbor edges among $1,\ldots,a-1$. Let $T$ consist of their endpoints and $a$. For $j=a+r\le m$, $D=2r+1$, and $U(x)=a_0'+a_1x+uR_0(x)$ with unit $a_1$, one has
$$
 \Delta_T Z\equiv 2^D a_1 u^{j-1}\pmod{q^j},
 \tag{17}
$$
**independent of every complementary sign**. In particular an adjacent pair before site 3 gives a triple first detected modulo $q^4$, whereas singleton site 3 is detected modulo $q^3$.

Here is a coefficient proof. Use a formal variable in place of $u$ in (4) and in the displayed expression for $U$, retaining fixed integral coefficients. Work with sign polynomials reduced by $s_i^2=1$. Each inner value $X_i=b_{s_i}(X_{i+1})$, $X_{m+1}=0$, has coefficient at order $v$ of sign degree at most $v+1$: the linear term propagates, and a term $u^h c_{s_i,h}X_{i+1}^h$ costs $h$ and adds at most one sign to the degree of its product. Dependence of a coefficient on a sign is affine on the two-point set, since 2 is invertible.

Toggle site $a$ and divide that difference by $2u^{a-1}$. At the site itself the factor is 1 plus corrections of order $v\ge2$ of degree at most $v$. Each earlier site $i$ contributes the divided difference of $b_{s_i}$ divided by $u$. Its constant is 1. Its coefficient at order $v\ge1$ has degree at most $v+1$: the term of power $h$ uses $h-1$ inner factors and costs $h-1$ before further expansion. At $v=1$ the coefficient is $s_i s_{i+1}$ for $i<a-1$ and zero for $i=a-1$, by averaging the two inner arguments in the quadratic term. The outer divided difference of $U$ has constant $a_1$ and degree **strictly less** than $2v$ at every positive order $v$. Indeed the divided difference of $R_0$ has the extra $u$ in front; nonconstant inner coefficients of total order $v-1$ contribute degree at most $2(v-1)$, and the order-zero inner factors use at most the single sign $s_1$ (or constants when $a=1$). This also holds for a restricted series by coefficientwise convergence.

Consequently order $r$ has degree at most $2r$, attained only by selecting $r$ disjoint first-order edges. A given endpoint set on a path has at most one perfect matching by its leftmost endpoint and induction. All smaller orders vanish under the remaining differences, and the top monomial has coefficient $a_1$. Restoring the powers and factors of two proves (17). The argument uses coefficients and no division by factorials in the local field.

### 6.2. Turning faces into a real Gaussian bound

Take $m=\lfloor(3/4)\log l\rfloor$. For each $1\le j\le m$ set
$$
 r_j=\lfloor(j-1)/24\rfloor,\quad a_j=j-r_j,\quad
 D_j=2r_j+1,\quad R_j=\binom{j-2r_j-1}{r_j}.
$$
Here $R_j$ counts matchings of size $r_j$ on $a_j-1$ vertices (subtract successive gaps from the starting indices). The sets $T$ are distinct across the whole list: the maximum and size recover $j$. We have $R_j\ge c\,48^{r_j}$ with $c=1/32$. Indeed $j-2r_j-1\ge22r_j$, and for $r\ge1$ the bound $(21r)^r/(\prod_{i=1}^r i)$ for $\binom{22r}r$ from below suffices, since $\sum_{i\le r}\ln i\le \int_1^r\ln x\,dx+\ln r$ and $(21\exp(1)/48)^r\ge (1+1/8)^r\ge r/8$.

For each $h\bmod q^m$ write $A_h=\widehat\mu_m(h)$, the average of the phases of $Z$. Put $D_*=\max D_j$. First consider
$$
 1-|A_h|\le 2^{-m-2D_*-12}.
$$
Subtract the argument of the mean in turns and lift each phase to $x_h(s)\in[-1/2,1/2]$. Then $\|x_h\|_\infty\le 2^{-D_*-4}$, since $1-\cos(2\pi x)\ge8x^2$ on this interval and there are $2^m$ points. For each selected $T$ write $b_T(h)=2^{-m}\sum_s x_h(s)\prod_{i\in T}s_i$. Parseval on the real sign cube gives
$$
 |A_h|^l\le \exp\left(-8l\sum_{j,T\ {\rm at}\ j} b_T(h)^2\right).
 \tag{18}
$$
For two such frequencies with difference $q^{m-j}v$, (17) implies that every raw face difference $\Delta_T(x_h-x_{h'})$ at $j$ is congruent modulo 1 to
$$
 2^{D_j}a_1 d^{j-1}v/q
$$
using its residue interpretation. Each raw difference has absolute value $<1/4$, so this congruence gives **one and the same real number** at all complementary sign settings. Averaging them yields $2^{D_j}(b_T(h)-b_T(h'))$. In particular $b_T$ is identical for near frequencies equal modulo $q^{m-j+1}$, and at the $q$ possible extensions of a residue modulo $q^{m-j}$ its distinct values are separated by at least $1/(2^{D_j}q)$. Missing extensions can just be omitted.

Now sum (18) from the last frequency digit to the first, i.e. $j=1,2,\ldots,m$. At each step the later $j$ factors are constant over the digits being summed. Hölder over the $R_j$ faces and the separated real Gaussian sum (compare each side of zero with its integral) give a factor at most
$$
 2+C\,q\,2^{D_j}/\sqrt{lR_j}
 \ \le\ C'\frac q{\sqrt l}\,3^{-r_j/2}.
$$
The additive 2 is absorbed for large $l$ since $q\ge l$ and $r_j\le m/24$. Thus the near part costs at most the product of these bounds. The remaining part costs at most
$$
 q^m\exp(-l\,2^{-m-2D_*-12}),
$$
negligible even relative to $q^m l^{-m}$ since $m+2D_*\le(7/8)\log l+2$. Taking logarithms per block, $\sum r_j/m=m/48+O(1)$, so the saving beyond $\tfrac12\log l$ is at least
$$
 \frac{\log 3}{128}\log l-O(1).
$$
As $\log_2(3)/128>1/90$, (10) proves (16). No Gaussian approximation to an actual carry distribution is involved.

**Explicit slack.** One may take $\log_2 l=t\ge16384$ in (16). In the Gaussian bound $C=1$ works by the full integral of $\exp(-8x^2)$, and $C'=32$ works since $2^{D_j}/\sqrt{R_j}\le2\sqrt{32}\,3^{-r_j/2}$ and $(q/\sqrt l)3^{-r_j/2}\ge1$. The average of the $r_j$ is at least $(m-1)/48-1$. Thus the near part costs at most $2^{m(\log q-t/2-(\log_2 3)t/128+7)}$, using $m\ge3t/4-1$. The discarded exponent is at least $2^{t/8-14}\ge t^2$, so the far part costs at most $q^m l^{-m}$. Combining them increases the additive 7 to at most 8. Finally $(3/256-1/90)t\ge8$ and $\log_2 3>3/2$.

## 7. Reaching zero pressure and continuous densities

[PROVED — PAPER] Put $Q=\log_2 q$, $G_k=Q/2-P_k$. Fix $b\ge2$ through a sequence $k_i=2^i k_0$ with $k_0$ even. Choose $D$ with $-\log C_b\ge Q/2-D$. Convexity gives $P_{k-2}-P_k\le(4/k)(P_{k/2}-P_k)$ for each doubled $k$. If $P_k>0$, (11) thus gives
$$
 (1+12b/k)(G_k-G_{k/2})\ge G_{k/2}-D.
$$
The multiplier on $G_{k/2}-D$ after adding it to both sides in the solved inequality is $2(1+6b/k)/(1+12b/k)$. These multipliers telescope because $12b/k_i=6b/k_{i-1}$. If pressure stays positive through step $i$,
$$
 G_{k_i}-D \ \ge\
 2^i\,\frac{1+6b/k_i}{1+6b/k_0}\,(G_{k_0}-D).
$$
But always $G_k\le Q/2$.

* **All $q\ge25$.** Take $k_0=16q$, $b=q$. The Gaussian bound gives $C_b\le1/\sqrt q$ and $C_{k_0}\le2/\sqrt{k_0}$ since $\sqrt{2/\pi}<4/5$. Hence $D=0$ works and (10) gives $G_{k_0}\ge1$. At $i=\lceil\log_2 Q\rceil$ the lower bound would be at least $8Q/11>Q/2$. So $P_{k_i}=0$ by monotonicity.
* **Sublinear smoothing.** For $Q\ge20000$ take the least even $k_0\ge q^{99/100}$, so $16384\le\log_2 k_0$ and $k_0\le q$. By (16),
  $$
   G_{k_0}\ge (0.99/90-0.005)Q=0.006Q.
  $$
  Use $b=\lceil k_0/12\rceil$; it need not be even since (11) holds for every integer $b\ge2$. Since $b\le q^2$, we have $C_b\le 2/\sqrt b$ and $-\log C_b\ge \tfrac12\log k_0-3$. Take $D=0.005Q+3$. Then $G_{k_0}-D\ge0.0008Q$, $1+6b/k_0\le3$. At $i=11$ the lower bound would exceed $Q/2$ since $2048\cdot0.0008/3>1/2$. Thus $l=2^{11}k_0$ has zero pressure and $l+1+2B\le q$ (already $q^{1/100}\ge2^{200}$). This last inequality is why the covering and positivity issues, not the smoothing index, set the final arity.

For $Q<20000$ the first index is at most $16q\cdot2^{15}=2^{19}q$ when $q\ge25$, and $1+2B\le q$. The table handles 9. For the remaining non-Fan–Liao structural primes $q=11,13,17,19,23$, recursion (19) with the fallback certifies $(l,M+q-1)=(72,83),(94,107),(142,159),(166,185),(220,243)$ respectively, with all arities $\le243\ll(2^{19}+1)q$. This proves the stated absolute linear bound.

**Smoothing with one additional factor.** For fixed $q$ there is uniform power decay on shells for the whole output class. To see this without an additional input, take $n=3m+i$, $0\le i<3$, use the two-block prefix with $i$ extra letters in (13), and fix a frequency $q\nmid h$. Discard the prefix phase, apply Jensen with power $r$, then Cauchy–Schwarz over the conditioning and slope values. By (14) and fixed-frequency multiplicity at most $q$,
$$
 |\widehat\mu_n(h)|^{2r}
 \le q(m+1)2^{-m}H_{2r}(m)
 \le q(m+1)(q C_{2r}/2)^m .
$$
Choose $r$ large so $qC_{2r}<2$, possible since $qC_{2r}\to1$. This is the R6-A (12) argument. If $P_l=0$, $H_l(n)=2^{o(n)}$. Hölder on $l$ factors and this exponential decay on one more make the sum of absolute Fourier products over successive shells summable, uniformly in all outputs. Thus the finite Fourier inversions $q^n\Pr(\sum U_i(X_i)\equiv z\bmod q^n)$ converge uniformly to continuous densities for $M=l+1$ or more factors; integration on balls identifies the measures. This proves the input to §4 and completes the large-$q$ argument.

**Reproducible sufficient indices at finite $q$.** The script uses base-two logs multiplied by $2^{20}$, rounding up. In unscaled notation bound $P_k$ for consecutive even $k$ by the minimum of (10), the preceding bound and
$$
 \max\left(0,\ \min_{(a_0,\delta)}
 \frac{a_0\,U_{k-2}+2U_{k/2}-\delta}{a_0+1}\right),
 \tag{19}
$$
where $U$ denotes an upper bound here, not an output. For odd $k/2$ interpolate adjacent even indices by convexity. Use $(2,1)$ and even $2\le b\le q$ in (11). This is just (11) rearranged with a separate zero case. The one-digit numerator in (10) is an integer residue sum. To enclose logs of rational numbers, normalize to $[1,2)$, round upward on the grid $2^{-72}$, square 20 times with upward rounding and exact exponent bookkeeping, and bound the last mantissa by its next power of two. All other steps in (19) are integer upper bounds. Hitting zero certifies $P_k=0$, not the least such $k$.

## 8. What eliminates anomalies, and what does not

[PROVED — PAPER] The mechanism can also be stated without specifying a rational forward map.

* For equal-width binary trees with fair mass, unit-separated siblings and full lifting at arity $k$, let $N_m(P,y)$ count compatible descendants $m$ levels below a compatible product $P$. Uniform local $s_k$-regularity is equivalent to
  $$
    N_m(P,y)\asymp (2^k/q)^m
    \quad\text{simultaneously in }P,y,m .
  $$
  Necessity follows by disjoint ball partitions and two-sided estimates; sufficiency follows by taking uniform measures on extending depth-$n$ nodes and passing to a cylinder subsequence, using the count ratios. This is a geometric characterization, not a requirement for mere dimension equality. At the root alone, uniform two-sided counts plus uniform **upper** descendant counts suffice for whole-fiber measure bounds by the same construction.
* For any such family with compact normalized output closure, uniform absolute summability of products on frequency shells for $M$ factors gives the upper estimates at all arities $\ge M$. A block of $r$ coordinates having full support from every history gives strict positivity at $M+r$ by §4. A smaller substitute for those $r$ coordinates suffices: from each target reach a finite product where one group's support contains the reflection about the target of the remaining group's support, with at least $M$ variables in the latter group. Compactness of targets suffices at the root, while for the local conclusion the same reachability is needed on the history closure. In this criterion the remaining group is conditioned only on its individual prefixes; its density is continuous by the uniform shell condition. This proves the claimed implication even when the successful cylinders depend on the target. In (4) the two different tests are supplied by the derivative and higher-jet estimates (11), (16) and by the second-jet control (7). The distinction between actual histories and their closure accounts for (9).
* Conversely a persistent **conditional** block bias forces a deficit. At any liftable target prefix, sample compatible product prefixes uniformly, then append independent fair columns. If some nontrivial Fourier coefficient of the next $m$-block law has modulus $\ge\rho>0$, its minimum atom is at most $(1-\rho)/q^m$: subtract its minimum times counting measure and take that coefficient. If this happens at every prefix with fixed $m,\rho$, successively minimizing gives a target with dimension at most $s_k+\log_q(1-\rho)/m<s_k$, by level covers. A bias of just one history is insufficient.

For the affine $K_0$ the last condition holds at **every** finite $k\ge q-1$. In ordinary integer representatives, the carry from truncated signs to a chosen residue $0\le y_n<q^n$ has absolute size at most $1+k/(q-1)$. Choose $m$ so large that all these phases at frequency one modulo $q^m$ have real part at least $1/2$. The independent new signs give coefficient modulus at least
$$
 \tfrac12\prod_{j=1}^m|\cos(2\pi/q^j)|^k>0.
$$
No prefixes die by lifting. This is the R6-A §4 argument. It persists under affine unit changes and translations, by changing targets. More generally the same proof works for bounded integral digit expansions with stationary independent digits whose corresponding finite cosine products are replaced by nonzero digit Fourier products, under full lifting and the analogous fair, separated coding. In contrast, for (4) the order-one part of the **normalized derivative** records an adjacent sign product; its disjoint repeated occurrences give (17). Ordinary affine words have no such faces. Theorem (4) is a sufficient curvature class, not an assertion that arbitrary nonlinear presentations of a set imply smoothing.

## 9. Adversarial and finite verification

[PROVED — PAPER] The relevant Hausdorff diagnostic is a cut, not just the count at depth $n$. At slope $\beta>1$ label depth-$n$ leaves 1 and earlier nodes by $\min(1,\sum_{\rm children}T/\beta)$. This minimizes $\sum_P\beta^{-|P|}$ over finite cuts through level $n$. In the exact block metric every positive-diameter part of a cover fits inside the cylinder at its diameter, singletons cost arbitrarily little, and clopen cylinder covers have finite subcovers. Thus the limit vanishes exactly when $\mathcal H^{\log_q\beta}=0$: vanishing forces the minimum depth of a cheap cut to diverge. This is R6-A (5), with its unrestricted stopping convention. A positive finite-depth cost is not a lower bound on the limit. The obstruction (9) produces cheap *relative* cuts on arbitrarily long blocks, but cannot be multiplied down the whole tree as in the conditional bias test.

[EXACT COMPUTATION] The verifier uses $q=9$, $a=A/9$, in the original $w_s$ coordinate. All listed $9-A$ are units congruent to 1 modulo 3. It enumerates **every** target modulo $9^5$ by the ninth cyclic power of the 32-point word indicator. Coefficients are packed in a binary radix strictly larger than $2^{45}$; reduction wraps exponents, with no carries between coefficients. Lower levels are recovered by summing over extensions and dividing by $2^9$. The last three columns test $9x$ for the fixed plus code, alternating code starting plus, and $+---\cdots$, respectively.

| $A$ | minimum $N_5$ | smallest minimizing $y$ | min over $9K$ | fixed | alternating | eventually fixed |
|---:|---:|---:|---:|---:|---:|---:|
|2|14832|7065|443018|24143114|3349964|865370|
|5|9255|23481|18929|83927|32645|55964|
|8|29556|19685|1340750|20134838|3707534|12271970|
|14|17604|2648|379523|609977|2317367|3182393|
|23|8208|7346|1704413|2100503|5968379|4901987|

Each minimum occurs exactly twice, at opposite residues, and is strictly below the entire diagonal family at that precision. The lifts $5,14,23$ even agree modulo 9. At depth three the eventually fixed target gives 92 for $A=5$ and 1334 for $A=8$; the exact mean over Haar targets is $(512/9)^3$.

For the same minimizing representatives, an independent recursion retains multiplicities of equal prefix words, with transition weight the product of binomial coefficients for the chosen plus counts. It checks every resulting target congruence, the path of level counts and the cut at $\beta=512/9$. The E0 vector counts nodes with E and $H=0$ at depths 0 through 4, **not** necessarily consecutive on one path.

| $A$ | $N_1,\ldots,N_5$ | E0 | root cut $T_5$ |
|---:|:---|:---|:---|
|2|2,120,240,1320,14832|0,0,0,0,0|$74303325/4398046511104$|
|5|2,11,92,497,9255|0,0,0,0,0|$530489655/35184372088832$|
|8|9,18,342,3132,29556|0,0,9,270,0|$102686211/2199023255552$|
|14|9,18,99,2484,17604|0,0,0,0,504|$259874649/8796093022208$|
|23|9,18,99,873,8208|0,0,0,0,0|$117566559/8796093022208$|

The script checks the rational slack and telescoping multipliers in §§6–7. It also tests (5) in the original coordinate modulo $q^2$ after normalization, and (17) through $q^8$ with output $x+qx^5$, including all complementary signs on the tested faces. The unit scaling $C\equiv1\bmod q$ leaves the tested leading coefficients unchanged. It checks the two-orientation obstruction and capacity inequalities. For (12)–(14) it checks sample ratio valuations and the guarded factorization modulo $9^3$ for two fixed guards and every pair of length-three hidden words and every pair of length-three middle words at $A=2,5,8$. For (9) it constructs a length-77 example at $A=5$, $m=3$ with exponent difference 34, checking the multipliers, all reduced common inputs by the linearized formula, and four literal full word evaluations. These are checks, not the proof for arbitrary depth.

Reproduce from the project root with `python3 -B theory-exploration/round7/r7-A/verify_r7_a.py`. There is no randomness or dependency outside the standard library.

## `xhigh` / Next-Step Recommendation

[OPEN] Focus first on $q=9$. Neither the single-digit pressure certificate nor the many-pair initialization reaches that case at arity nine. A concrete target for a sharper method is uniform shell summability for fewer factors using cancellation in the matched-prefix average **before** the pair majorization in (15)–(11), together with a short-bank support test. For a negative result seek a recurrent bias for the full conditional prefix mixture, not longer flat examples: (9) already gives unbounded flat lengths at parameters where (1) holds. No external problem is needed for this next step.

## `Mechanism Classification`

[PROVED — PAPER] **Developed here:** the two-orientation steering rule and two capacity checks, persistent opposite pairs and their subset-sum weights, the flat-history construction separating the local threshold, the guarded multi-comparison pressure descent with two released coordinates, and the combination of matching faces, real lifts and pressure amplification. This describes the derivations in this report, not a claim about priority in the literature.

**Applications of existing methods:** finite-group inversion, Hölder, Gaussian sums, sign-cube orthogonality, compactness and mass distribution. The derivative ratio and two-block power bound specialize R6-A §§1–4 and the R5-F history method.

**Reorganizations:** exact transfer, the four threshold conventions, the cut diagnostic, the affine conditional bias argument and density disintegration. Internal inputs were R5-F §D (rational repeller), R6-A Part I §§1–5 and R6-redteam §4.1.

## `Handoff Candidates`

[PROVED — PAPER] For independent verification, in order:

1. (17)–(18), especially complementary-sign independence, real lifts and the order of frequency summation; then the gain $1/90$.
2. (11), especially the guards, partial conductors, the two released coordinates and use of a positive limsup; then the doubling calculation and the finite recursion (19).
3. (7) and the two capacity checks in §3, then the positivity passage in §4. Check root positivity separately from positivity on the history closure.
4. (9) and the construction of a single fiber witnessing failure of local regularity for each parameter.

[OPEN] The all-size claim $k_*=q$ and parameter independence at the remaining sizes are not handoff claims.

## Post-Audit Revision Log (R7-RT-A)

- **M1.** At `verify_r7_a.py:56`, `min(2*B, q-1)` understated sufficient arities for $q=11,13,17,19,23$ by $2,4,6,8,12$, respectively. The verifier now requires $4B+4\le q$ for the bank, uses $q-1$ otherwise and checks all five pairs.
- **M2.** Closed the five missing structural cases in the linear bound via (19).
- **M3.** Recorded uniform coefficient decay and closure of normalized histories.
- **M4.** Distinguished the two exponent ranges and explained why (11) permits odd $b$.
