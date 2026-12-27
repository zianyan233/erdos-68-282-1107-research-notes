<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# Task 033 · R6-A | Additive fibers and arithmetic decimation

[PROVED — PAPER] **Results.** For the scaled Fan–Liao set the covering threshold is $q-1$. At that arity the unique targets are precisely the scalar dilate $\{(q-1)x:x\in K\}$; the finite and dimension-zero loci have exact tests below, and both have dimension $\alpha$. At $q$ the all-target lower bound improves strictly on $\alpha$. For every
$$
 k\ge 4\lceil q^2/3\rceil
$$
all fibers have positive, finite, uniformly comparable Hausdorff measure at the expected exponent. This last statement gives an explicit uniform upper bound, not an identification of the minimum.

[PROVED — PAPER] **External questions.** Part II answers the maximal-dimension question in Hare–Vávra §8 by a phase formula, and gives a necessary and sufficient finite-quotient boundedness criterion for their self-similarity question, with a finite cycle test for an eventually homogeneous class. These are elementary. The Fourier applications are a different theorem on **all** sufficiently sparse arithmetic digit projections of nonlinear repellers, and an extension of the Ferrero–Washington equidistribution statement to singular laws and analytic observables.

[OPEN] The exact value at $qx$ between the bounds below, the optimal uniform thresholds and their possible parameter dependence are not settled. No claim of priority or machine verification. The seven available labels are [PROVED — PAPER] (written proof), [EXACT COMPUTATION] (finite test), [CONDITIONAL] (extra unresolved hypothesis), [PROOF CANDIDATE] (incomplete proof), [CONJECTURE] (proposal), [OPEN] (unresolved), [LEAN VERIFIED] (kernel check). A label governs the argument until the next label.

## I. The rational repeller

### 1. Coordinate, derivative and digit law

[PROVED — PAPER] Shilei Fan and Lingmin Liao, [*Rational map $ax+1/x$ on the projective line over $\mathbb Q_p$*, Theorem 3(2)](https://arxiv.org/pdf/1612.01881#page=2), for $p\ge3$, $a\in\mathbb Q_p^\times$, $|a|_p>1$ and $\sqrt{1-a}\in\mathbb Q_p$, give an invariant $J$ conjugate to the full two-shift, with every point of $\mathbb Q_p\setminus J$ escaping to infinity. There is no slicing assertion in that theorem. Write $v=v_p$, $e=-v(a)$, $q=p^e$, $A=qa$, $d=(2A)^{-1}$, $c=1/\sqrt{1-a}$. Then $e$ is even by $v(1-a)=-e$, so $q\ge9$. In $z=x/c$ the map is $f(z)=az+(1-a)/z$. Above unit norm the norm grows by $q$; below it a nonzero point jumps outside, and zero is a pole. On units, integrality is equivalent to $z^2=1\bmod q$, exactly $z=\pm1\bmod q$. On $s+qt$ for $s=\pm1$ the constant is $s$, slope $q(2a-1)=2A-q$ is a unit, and all higher coefficients belong to $q\mathbb Z_p$. In particular $2a-1$ itself has valuation $-e$.

Set $C^2=1-1/a$, $C\equiv1\bmod q$ (simple lifting). The two inverses on $\mathbb Z_p$ are
$$
 w_s(t)=qd\,t+sC\sqrt{1+(qd\,t/C)^2}.
 \tag{1}
$$
Use the root reducing to one: recursion for the formal square root divides only by 2. The series converge in coefficient norm; substitution proves the identity. Each branch scales distances exactly by $q^{-1}$ by differencing, and exhausts its ball by digit lifting. Coding from the outside inward by these maps gives exactly $K=c^{-1}J$, by the escape test and infinite iteration. The fixed points $\pm1$ are included. Distinct words first differing after $n$ shared letters are at distance $q^{-n}$. Thus a depth-$n$ word has one residue modulo $q^n$, mass $2^{-n}$ under fair coding $\nu$, and the cylinder cover and ball mass inequalities give $\dim_H K=\alpha=\log_q2$.

For any length-$n$ composition $W$, including the empty one,
$$
 W(t)=W(0)+q^n(d^nt+qR_W(t)),\qquad R_W\in\mathbb Z_p\langle t\rangle,\quad R_W(0)=0.
 \tag{2}
$$
Here angle brackets mean restricted series, with coefficients tending to zero. Indeed (1) gives the formula for one letter and substitution with centering preserves it by integral differencing. It also holds after switching $a$ at fixed $q$, replacing $d^n$ by the corresponding product. The **common** linear coefficient modulo the entire $q$, not just modulo $p$, is crucial. The second-order term is not being declared zero at greater depths.

### 2. Exact lifting transfer and critical classification

[PROVED — PAPER] Use $kK$ for the Minkowski sum, not the scalar dilate. Write $F_k(y)$ for the ordered fiber with max metric. A tuple $P=(W_1,\ldots,W_k)$ at depth $n$ is compatible if $\sum_i W_i(0)\equiv y\bmod q^n$. Its exact state consists of
$$
 t=(y-\sum_i W_i(0))/q^n,\qquad U_i=[W_i]/q^n,\quad [W]=W-W(0).
$$
For signs $s_i$ append $w_{s_i}$ on the **right**, keeping precisely those with
$$
 t\equiv d^n\sum_i s_i\pmod q,\qquad
 (t',U_i')=\left((t-\sum_i U_i(w_{s_i}(0)))/q,\ [U_i\circ w_{s_i}]/q\right).
 \tag{3}
$$
This transfer is exact, not asserted finite-state. The count is
$$
 B_k(j)=\sum_{0\le r\le k,\ r\equiv j\ (q)}\binom kr,\qquad
 j=(k+d^{-n}t)/2\bmod q .
$$
Only the count, not the new carry, forgets the individual positions. Modulo $q$, $-k+2r$, $0\le r\le k$, has $\min(k+1,q)$ residues since 2 is a unit. At $q-2$ it misses precisely zero. For $k\ge q-1$, (3) always continues; nested products converge to an exact representation. Thus $\min\{k\ge1:kK=\mathbb Z_p\}=q-1$, and every compatible prefix extends.

At $k=q-1$ exactly one column sum is prescribed. The column is forced precisely when all its signs agree (a **pure** column); otherwise there are at least $k$ lifts (a **mixed** column). For $y=kx$, starting at the empty word, the common prefix of the copies of $x$ and its next pure column solve (3), hence that column is forced. Induction gives only the diagonal. Conversely a unique representation must be diagonal by permutation. In particular $F_k(k)=\{(1,\dots,1)\}$. As a nonfixed example, $x=w_+(-1)$ has code $+---\cdots$, with $f(x)=-1$ and $x\equiv1\bmod q$; its first two columns are forced to be all plus, then all minus despite the change of center.

**Finite locus, by compact images.** Let $\mathcal P_n(y)$ be the list of compatible ordered products, computed using $y\bmod q^n$ only, and $N_n$ its size. For each product define
$$
 D_P=\{\textstyle\sum_i W_i(z):z\in K\}.
$$
Each $D_P$ is a copy of $K$ scaled metrically by $q^{-n}$ by (2) and $p\nmid k$. Then
$$
 \{y:\#F_k(y)<\infty\}
 =\bigcup_{n\ge0}\bigcap_{P\text{ at depth }n}
 \big((\mathbb Z_p\setminus(\sum_iW_i(0)+q^n\mathbb Z_p))\ \cup\ D_P\big).
 \tag{4}
$$
At a witnessing $n$ the cardinality is exactly $N_n$. Indeed membership in $D_P$ forces every subsequent column under $P$ to be pure by (3), even for different histories. Conversely finitely many infinite paths are separated at some common level, and every node extends, so there is no later branching. Equivalently $\sup_n N_n<\infty$, with $\#F_k=\sup_n N_n$ in the finite case. For example, any one mixed column with $r$ pluses among otherwise common letters gives exactly $\binom kr$ representations: at the split all assignments are permutations, then the common continuation is forced. For $y=0$, $K=-K$ gives at least $\dim_H F_k(0)\ge k\alpha/2$ by pairing arbitrary points with their negatives (use the fair product law).

**Dimension-zero locus, by a digit-only test.** Here is a countable residue classification, not a finite automaton claim. For rational $b>1$, compute a rational number $T_N(b,y)$ on the tree (3) to depth $N$ by labeling leaves 1 and labeling any earlier node
$$
 \min\{1,b^{-1}\textstyle\sum_{\rm children}\text{label}\}.
 \tag{5}
$$
Take the root label. Let $Z(b,N,h)$ be the finite list of classes $y\bmod q^N$ where this number is $<1/h$. Then the complete zero-dimensional locus is
$$
 Z=\bigcap_{m,h\ge1}\bigcup_{N\ge1}
 \{y:y\bmod q^N\in Z(1+1/m,N,h)\}.
 \tag{6}
$$
Thus subtract (4) for exactly the infinite zero-dimensional case, or subtract $\{kx:x\in K\}$ for the nonunique zero-dimensional cases. This tests only finite modular data under explicit quantifiers and does not replace Hausdorff by box dimension. Indeed (5) minimizes $\sum b^{-|P|}$ over cuts of depth at most $N$ by taking the node or covering its children. Cylinders are clopen and distances in the product take only the indicated powers, so any positive-diameter covering piece on the fiber lies in a cylinder of that diameter bound. Singletons can be covered at arbitrarily small total extra cost. Compactness gives finite subcovers. Arbitrarily small cut cost forces arbitrarily large minimum cut depth. Thus $\lim_N T_N=0$ iff $\mathcal H^{\log_q b}(F_k(y))=0$, proving (6). In fact for any $k\ge q-1$ the dimension is the supremum of $\log_q b$ over rational $b>1$ with $\inf_N T_N>0$, adjoining 0. For exact Hausdorff measure use $b=q^s$ in (5), disallow stopping above depth $L$, take $N\to\infty$ then $L\to\infty$.

**Size of exceptional targets.** For $0\le u\le1/2$ put $H(u)=-u\log u-(1-u)\log(1-u)$ with endpoint continuity. For $0\le v<\frac12\log_q k$, $u=v/\log_q k$,
$$
 \dim_H\{y:\dim_H F_k(y)\le v\}
 \le\frac{\log 2+H(u)+u\log((2^k-2)/2)}{\log q}.
 \tag{7}
$$
Give children equal probabilities at each node. If every path has lower mixed-column frequency above $w>u$, some positive-mass set of paths has at least $wn$ mixed columns for every $n\ge n_0$ with a common $n_0$, by countable union. Its normalized restriction has cylinder masses $\ll k^{-wn}$, contradicting the dimension bound $v$. Hence for each $u<w<w'<1/2$ there is a path with at most $w'n$ mixed columns infinitely often. Such arrays at length $n$ give at most $\sum_{j\le w'n}\binom nj2^{n-j}(2^k-2)^j$ target balls, by (2). Bound $\binom nj\le \exp(nH(j/n))$ by the binomial law, sum the Hausdorff costs over $n$ above any cutoff and send $w'\downarrow u$. This proves (7). The unique, finite, and dimension-zero loci each have dimension exactly $\alpha$ by the diagonal lower bound. Even the finite nonunique locus has that dimension by the one-mixed-column example and (2). The tests do not assert existence of an infinite zero-dimensional fiber.

### 3. Positive phase and the borderline $q$

[PROVED — PAPER] Freeze any $k-q+1$ next letters freely; the remaining $q-1$ letters can always correct the residue. Thus every compatible product has at least $2^{k-q+1}$ children. More exactly let $m_k=\min B_k$, $M_k=\max B_k$. Equal splitting and level covers give
$$
 (k-q+1)\alpha\le\log_q m_k\le\dim_H F_k(y)\le\log_q M_k .
$$
The lower bound $(k-q+1)\alpha$ admits a strict improvement for **all** $k\ge q$. At $k=q$ call a node E if $j=0$ and I otherwise. E has the two pure children, I has at least $q$ children.

**A second-jet pruning argument.** Let $s_{i,l}$ denote the $l$th sign in word $i$ (numbered from 1), and define
$$
 H=1+d\sum_{i=1}^{q}\sum_{l=1}^{n-1}s_{i,l}s_{i,l+1}\pmod q.
$$
The two child residuals at E differ up to sign by $2Cd^n H\bmod q$, not necessarily a unit. In fact put $h_i=\sum_{l<n}s_{i,l}s_{i,l+1}$ with $l\ge1$. For $n\ge1$,
$$
 U_i(z)\equiv d^n\left[(1+qd h_i)z+s_{i,n}\frac{qd}{2C}z^2\right]\pmod {q^2}.
 \tag{8}
$$
For one letter use (1). For the induction substitute $w_s(z)$, subtract the constant, divide by $q$: the previous quadratic term adds $qd\,s_{i,n}s$ to the relative slope, while the new quadratic comes from the last letter. The discarded $q^2$ error retains its precision by integral differencing. Evaluate at $\pm C$, sum and divide by $q$ to get the asserted difference; at the root this holds directly. Appending a pure column $s$ changes $H$ by $ds\sum_i s_{i,n}$, zero at the root by convention.

Retain three kinds of nodes, discarding only E nodes with previous column pure and $H=0$:

* G: E at the root or after a pure column, with $H\ne0$. Both children survive, at least one I, since their residuals differ and $H$ is unchanged.
* P: E after a mixed column. If $H=0$, both children survive, since $\sum_i s_{i,n}=2r-q\not\equiv0\bmod q$ with $0<r<q$. If $H\ne0$, at least one I child survives.
* I: all its $\ge q$ children survive and are I or P.

Let $\lambda\ge3$ be the unique root there of $\lambda^2(\lambda-1)=2q$. Give G, P, I weights $1,2/\lambda,\lambda-1$ respectively. Surviving child weights sum to at least $\lambda$ times the parent weight in each case. Choose probabilities proportional to those weights. Along any branch they telescope to a cylinder bound $\le(\lambda-1)\lambda^{-n}$. The root always survives. Therefore for **every** $x\in K$,
$$
 \alpha<\log_q\lambda\le\dim_H F_q(qx)
 \le \log_q\binom q{(q-1)/2}.
 \tag{9}
$$
The upper bound is the exact single-level maximum. These are also all-target bounds, with positive measure at the lower exponent. For $k>q$, add $(k-q)\alpha$ to both bounds: in the lower argument choose $k-q$ free fair points and then the pruned law at the remaining target. This kernel is measurable since each finite decision reads finitely many residues; the ball bounds multiply. For the upper bound, each free next column admits at most $M_q$ corrections. No argument here assumes that every path stays in the pruned tree.

In particular at $qx$ the **first** split is E. For first sign $s$ of $x$, taking $s$ throughout keeps E, whereas taking $-s$ throughout gives next index $s/d\bmod q$. Thus the first two levels have $2$ and $2+\binom q{(d^{-1}\bmod q)}$ products. At $q=9$, $a=8/9,5/9$ (both satisfy the square condition), the second counts are 38 and 11 respectively. This is parameter sensitivity of a finite statistic.

[OPEN] Formula (5) with (3) gives an exact infinite recursion; (9) excludes equality with $\alpha$, but straddles $q\alpha-1$. A single atypical branch does not upper-bound the fiber. Finite counts differing with $a$ do not prove a difference of limiting dimensions.

### 4. Effective uniform expected-dimension and measure bounds

[PROVED — PAPER] Define $s_k=k\alpha-1$. Let $k_*$ denote the first arity with all dimensions $s_k$, $k_+$ the first with $\inf_y\mathcal H^{s_k}(F_k(y))>0$, and $k_{\rm reg}$ the first with this lower bound and finite uniform upper bound. Only nonnegative exponents count. Then
$$
 q\le k_*\le k_{\rm reg}\le 4\lceil q^2/3\rceil,\qquad
 q\le k_+\le k_{\rm reg}.
 \tag{10}
$$
An empty fiber rules out smaller arity ($s_k$ cannot be zero by parity); at $q-1$, $2^{q-1}>q$ but some fibers are singletons. Uniform lower measure propagates upward by slicing over a free variable: for a cover by product balls integrate its slice costs over $\nu$, each projection costing at most a constant times radius to $\alpha$, first at cutoff radius then by Fatou (equivalently use the finite clopen covers in (5)). This does not assert equality of the minima. Haar measure of an individual fiber in the ambient product is always zero, as is its independent $\nu^k$ mass by conditioning on all but one variable.

[OPEN] If the measure in question is instead Haar measure of the **sumset**, $\lceil\log_2 q\rceil\le k_{\rm Haar}\le q-1$ by the cylinder count and covering. Missing a residue alone does not give Haar nullity.

[PROVED — PAPER] **Why fixing the target is an issue.** For every $k\ge q-1$, Haar integration of $N_n(y)$ gives $(2^k/q)^n$ exactly, since each product contributes one residue class. Fatou applied to $N_n q^{-ns_k}$ gives finite $\mathcal H^{s_k}$ for Haar-almost every target by the level covers, not a lower bound or an all-target upper bound. **Affine contrast.** For $K_0=\{\sum_{l\ge0}q^ls_l:s_l=\pm1\}$ no $k\ge q-1$ has all fibers of expected dimension. Fix such a $k$. At depth $n$ over an already selected target prefix $0\le y_n<q^n$, each compatible product of truncated words has ordinary carry $(\sum_i x_{i,n}-y_n)/q^n$ of absolute value at most $1+k/(q-1)$. Average uniformly over these products and append $m$ independent fair columns. The next target block is the carry plus the new digit sum modulo $q^m$. Choose $m$ so large that all carry phases at frequency one have real part at least $1/2$. The absolute coefficient there is at least
$$
 \rho=\tfrac12\prod_{l=1}^m|\cos(2\pi/q^l)|^k>0.
$$
If the minimum block probability is $a/q^m$, subtracting $a$ times the uniform law bounds this coefficient by $1-a$. Select a minimizing block, repeating indefinitely; no prefix dies by coverage. At depth $jm$ this target has at most $[(1-\rho)2^{km}/q^m]^j$ products. Its dimension is strictly below $s_k$. Thus an all-arity conclusion is impossible from the binary geometry alone.

**Proof of the upper bounds in (10).** We make the R4-F §§3–4 collision/moment method and R5-F §D conditioning effective here. All estimates include arbitrary initial histories $U=[W]/q^{|W|}$, or unit multiples thereof, separately for every factor. They even allow deterministic switching at fixed $q$ in a given process. More generally allow any integral restricted $U$ reducing to an affine unit map **modulo $q$**. Write $\mu=U_*\nu$; characters at level $n$ are $e_{q^n}(h z)=\exp(2\pi i(hz\bmod q^n)/q^n)$, primitive for this block if $q\nmid h$ (partial $p$-conductors included).

Put $r=\lceil q^2/3\rceil$, $D=13/12$. At each level, conditionally on individual pasts, one new digit of each output is uniform on a pair with unit difference. For any such pair the sum of $2r$th absolute moments over the $q$ characters is
$$
 1+2\sum_{j=1}^{(q-1)/2}\cos^{2r}(\pi j/q)
 \le 1+2\sum_{j\ge1}\exp(-\pi^2 j^2/3)<D.
$$
Use $\log\cos x\le-x^2/2$, $\pi>25/8$, $\exp(13/4)>25$ and $j^2\ge j$. Fourier inversion and Hölder therefore bound the probability of any prescribed sum digit for $k\ge2r$ between $(2-D)/q$ and $D/q$, including arbitrary carries and signs. Iterating for a match of two $r$-fold sums gives by orthogonality
$$
 \sum_{h\bmod q^n}|\widehat\mu(h)|^{2r}\le D^n .
 \tag{11}
$$

For $n=3w-j$, $0\le j\le2$, use $w$-letter outer and middle words $L,V$, and independent suffix $X$. Put $B=U\circ L$, $\Lambda_B=B'/q^w$, $\Lambda_V=V'/q^w$. The linearization modulo $q^{3w}$ is
$$
 B(V(X))\equiv B(V(0))+q^{2w}c_V Y,\qquad
 c_V=\Lambda_B(V(0))\Lambda_V(0),\qquad
 Y=[V](X)/V'(0).
$$
The quadratic remainder has the displayed precision because $[B]/q^w$ is integral. For fixed $V$ write $\rho_V$ for the law of $c_V\bmod q^w$ over $L$, and $\eta_V$ for the law of $Y$. The latter satisfies (11) at $w$.

For two distinct outer words sharing exactly $\ell$ innermost letters, the ratio of their normalized derivatives, as a function of the middle input, has differences of valuation exactly
$$
 e(\ell+1)+v(y-z),\qquad y\ne z.
$$
Indeed cancel the shared suffix derivative. Just before that suffix the two words end in opposite signs. After dividing by constant units, the older normalized derivatives evaluated on $w_s(t)$ are $1\bmod q^2$ in coefficient norm: their nonconstant coefficients were in $q\mathbb Z_p$, and the argument varies by $q$. Meanwhile $w_s'(t)/(qd)\equiv1+sqd\,t/C\bmod q^2$ by (1). The ratio therefore has linear coefficient of valuation exactly $e$ and higher coefficients divisible by $q^2$. Difference and restore the suffix, which multiplies distances by $q^{-\ell}$. This works for any older output in the stated class.

Consequently collision at $V(0)$ confines that center to one ball of depth $\max(0,w-\ell-1)$ in blocks, of probability at most $2^{-\max(0,w-\ell-1)}$. The words were drawn before the independent middle. Adding identical draws gives
$$
 \mathbb E_V\sum_c\rho_V(c)^2\le 2^{-w}
 +\sum_{\ell=0}^{w-1}2^{-\ell-1}2^{-(w-\ell-1)}
 =(w+1)2^{-w}.
$$
Average the suffix first, discard constant phases in modulus, raise to $r$ by Jensen, then square by Cauchy–Schwarz over $(V,c)$ with counting measure on $c$. Since $c\mapsto q^j hc\bmod q^w$ has multiplicity at most $q^3$ for $q\nmid h$, this gives
$$
 |\widehat\mu(h)|^{2r}\le q^3(w+1)(D/2)^w .
 \tag{12}
$$
Here the second squared norm is $\mathbb E_V\sum_c|\widehat\eta_V(q^jhc)|^{2r}\le q^3D^w$.

Use (11) on $2r$ factors by Hölder and (12) on another $2r$ factors. For $k\ge4r$ the sum of absolute products on shell $n$ is at most
$$
 q^3(w+1)(D^4/2)^w.
$$
Thus the density $g$ of the sum exists and is continuous: its finite Fourier sums $g_n(y)=q^n\Pr(\sum X_i'\equiv y\bmod q^n)$, for independent outputs $X_i'$, converge uniformly, and integration on each ball identifies the law. In fact $g_n\ge(2-D)^n$ from the digit bound. The uniform tail after $n=3m$ is $\ll_q(m+1)(D^4/2)^m$, strictly smaller than $\tfrac12(2-D)^{3m}$ for sufficiently large $m$ since $D^4/2<(2-D)^3$. **This comparison is needed for strict positivity.** We obtain $0<L_q\le g,g_n\le H_q<\infty$ by averaging, uniformly over allowed histories and all $k\ge4r$.

For each compatible depth-$n$ product $P$, let $g_P$ be the density with the normalized outputs from (3); denote the original density by $g$. Conditioning on a match at depth $l$ and taking $l\to\infty$ gives the exact conditional law at **every** target:
$$
 \pi_y(P)=2^{-kn}q^n g_P(t)/g(y)
 \tag{13}
$$
and zero for incompatible products. Consistency follows by finite summation, hence a probability on nested products supported on the fiber. These probabilities disintegrate the original law by integration against $g(y)\,dy$ and vary continuously on each residue class. Their two-sided bounds $\asymp_q q^{-ns_k}$ and $N_n=2^{kn}q^{-n}g_n(y)$ give Ahlfors regularity at block scales, then at all radii for fixed $k$ by interpolation. Summing over covers and using the level covers proves (10). On $J$ multiply targets by $c$, and Hausdorff measures at exponent $s$ by $|c|_p^s$.

### 5. General trees and unequal widths

[PROVED — PAPER] **Elementary tree version.** Suppose at each level $n$ the common modulus increment is $Q_n=p^{e_n}$, $1\le e_n\le E$, and every coordinate has disjoint children in distinct residues at that increment. Digits are measured after subtracting the chosen parent center and dividing by the cumulative modulus $P_n=\prod_{l<n}Q_l$. For each product of parents form the unnormalized convolution of the child indicators on $\mathbb Z/Q_n$. If every value is in $[m_n,M_n]$, $m_n\ge1$, every target lifts and dimensions lie between
$$
 \liminf_N \frac{\sum_{n<N}\log m_n}{\log P_N}
 \quad\text{and}\quad
 \liminf_N \frac{\sum_{n<N}\log M_n}{\log P_N}.
$$
Use uniform splitting for the lower bound, covers along the upper subsequence for the upper bound. Distinct depth-$N$ products are distinct modulo $P_N$; bounded gaps handle interpolation. This covers history-dependent nonlinear trees. For binary children with a unit difference in each coordinate, $Q_n-1$ summands suffice even with different slopes: adding a pair grows a nonfull set by at least one, since a nonempty set invariant under translation by a generator is full. Extra letters are free. At constant $Q$ for identical trees the first level forces the matching minimum $Q-1$; diagonal uniqueness follows by induction on equal prefixes since the common difference there is a unit. If $Q_n$ varies, $\max Q_n-1$ suffices and is sharp when the maximum is first.

For unequal child counts $b_{i,n}$ with each digit set an arithmetic progression of unit step (steps can differ), adding that set grows a nonempty residue set by at least $b_{i,n}-1$ until full: successively union more consecutive translates. Thus $\sum_i(b_{i,n}-1)\ge Q_n-1$ suffices. Reserve any subfamily meeting this budget; all other letters give a multiplicative lower bound on lifts. Identical progressions at the root force the corresponding first-level threshold by counting consecutive sums. When identical progressions have $k(b_n-1)=Q_n-1$ throughout, the unique targets for identical trees are $kx$ with the code of $x$ always using an endpoint (for $k\ge2$): an interior diagonal column can be varied by $+1,-1$ in two indices and extended; endpoints force equality. In general other alphabets can be confined to a proper coset. Neither a cardinality-only rule nor arbitrary unequal depths in this synchronous proof are implicit.

**Fourier version without synchronized widths.** Take the finite rational or polynomial alphabet of R5-F §§A–B: disjoint full branches $c_w+p^{e(w)}U_w$, $1\le e(w)\le E$, with $U_w$ integral restricted and formally affine of unit slope mod $p$, at least two branches per type, common rational forward map per type regular on those balls. Allow deterministic switching and time-dependent positive Markov probabilities bounded below by $\beta>0$. Use independent processes, possibly different, with initial support meeting two distinct mod-$p$ classes with probabilities uniformly bounded below. For sufficiently large fixed $k$ the sum has continuous density between $1/2$ and $3/2$, uniformly. With a uniform Ahlfors bound $\mu_i(B(x,p^{-n}))\asymp p^{-\alpha_i n}$ on each support, every fiber has uniformly positive finite measure at $s=\sum_i\alpha_i-1$ (take $s>0$). Stationary unequal-width examples use probabilities $p^{-\alpha_i e(w)}$ summing to one; the same works when every switched type for that coordinate satisfies this normalization. A ball then contains a crossing cylinder of comparable mass and meets only boundedly many by bounded overshoot.

Indeed R5-F (1) gives uniform power decay for admissible outputs and all starting states. Keep enough factors for a summable tail over conductors, making it small by a fixed cutoff. Each remaining bounded nontrivial character has modulus at most a uniform $\theta<1$, by separation of the two initial classes and the finite root-of-unity gap. Increase $k$ for these finitely many characters. For a product of first-crossing cylinders at depth $n$, the normalized outputs after subtracting centers and dividing by $p^n$ are $p^{j_i}U_i$ with $0\le j_i<E$. The same power estimate with bounded conductor loss gives a continuous density bounded **above** uniformly, not necessarily below. The analog of (13) uses product cylinder mass times $p^n$ times this density divided by $g(y)$. It yields a bound $\ll p^{-ns}$ per product, also per max ball since at most $p^{k(E-1)}$ crossing products can meet it. Compatible products together have probability $\ll p^{-n}$, and each costs $\gg p^{-n\sum\alpha_i}$ by the inner ball at its own precision. This proves both measure estimates. For general positive Markov weights the conditional formula still holds; there is no inference of Ahlfors regularity from positivity alone. The rational decay input and the distinction between support and all-target slicing are as in R5-F and R5-redteam §4.6.

## II. Published questions and external applications

### 6. Statement checks and search boundary

[PROVED — PAPER] Kevin George Hare and Tomáš Vávra, [*Self-similar sets and self-similar measures in the $p$-adics*, J. Fractal Geom. 11 (2024), 247–287](https://ems.press/content/serial-article-files/48830?nt=1#page=38), §8, pp. 284–285, pose two **unnumbered** questions: conditions for maximal decimation dimension of path set fractals, and “under what conditions the decimation of a $p$-adic self-similar set is a $p$-adic self-similar set.” These are requests for conditions, not assertions that every decimation works. Use the [published §7, Theorem 7.1](https://ems.press/content/serial-article-files/48830?nt=1#page=34), not the different preprint numbering. For a path set presented by an NDFA, if a loop class $L$ has a vertex with two coprime return lengths then for sufficiently large stride $k$ the Hausdorff dimension at offset $j$ is at least $\log_p|E(L)|$, where $E(L)$ consists of its internal labels; with the hypothesis for all maximal loop classes the conclusion is equality with the maximum over classes. We give all-offset conclusions with a single cutoff and no coprimality hypothesis. The [definition on p. 248](https://ems.press/content/serial-article-files/48830?nt=1#page=2) distinguishes arbitrary linear contractions from condition (C): slopes $\pm p^m$, $m\ge1$, translations in $\mathbb Q\cap\mathbb Z_p$, at least two maps and two distinct fixed points. We distinguish these meanings below.

William C. Abram, Jeffrey C. Lagarias and Daniel Slonim, [*Interleaving of path sets*, Theorems 1.6–1.7](https://arxiv.org/pdf/2101.02441#page=5), already prove finiteness of the full family of decimations of any path set and right-resolving presentability for every $k\ge1,j\ge0$. Neither closure nor finiteness is claimed here. For reference, in a finite graph start at any vertex attainable in $j$ edges, then repeatedly take $k$-edge paths retaining only the first label. This constructs the desired presentation, since witnesses concatenate. With an initial set of vertices one may use the subset construction. A (C) input has a finite graph: track cumulative sign and translation carry, adding the next signed translation, outputting its low $m$ digits, subtracting those digits and dividing by $p^m$. Denominators divide the common denominator, and ordinary absolute values remain bounded by the recursion $|c'|\le |c|/p+\max |d_i|+1$. Split finite output blocks into edges. This also explains why arbitrary unrestricted translations should not be silently treated as finite-state.

### 7. Answer to the maximal-dimension question

[PROVED — PAPER] In any finite digit graph with specified start discard unreachable vertices, and use all strongly connected components $L$ containing a cycle. Let $h_L$ be the gcd of cycle lengths and label the cyclic vertex classes $0,\ldots,h_L-1$ so edges in $L$ advance by one. Let $E_{L,i}$ be the set of digits on internal edges **leaving** phase $i$, $E(L)=\bigcup_i E_{L,i}$, $M=\max_L|E(L)|$. Define the finite set of admissible phase offsets
$$
 B_L=\{i-t\bmod h_L:\text{some path from the start of length }t
                         \text{ ends in phase }i\text{ of }L\}.
$$
Compute it by reachability with a clock modulo $h_L$. For every $j\ge0$ and all $k$ above one graph-dependent bound, with $g_L=\gcd(k,h_L)$,
$$
 \dim_H\psi_{j,k}(K)=
 \max_{L,\ b\in B_L}\frac{g_L}{h_L}
 \sum_{\substack{0\le i<h_L\\ i\equiv j+b\bmod g_L}}\log_p|E_{L,i}|,
 \qquad \psi_{j,k}(a)=(a_{j+nk})_{n\ge0}.
 \tag{14}
$$
In particular maximality is equivalent to some displayed orbit having **every** alphabet of size $M$. Eventual maximality for all $j,k$ is equivalent to some $L$ having size $M$ at **every** phase: for necessity take arbitrarily large $k$ coprime to all periods. The full eventual table is periodic in both arguments.

Proof. Within a component, assign phases by path length from a reference vertex modulo $h_L$; closing by a common return path makes this well-defined. Return lengths there have gcd $h_L$ since one can insert each cycle into a return walk and subtract lengths. A finite subset has the same gcd. After division by that gcd, nonnegative combinations contain all sufficiently large integers: residues modulo one generator form a subgroup, hence the entire cyclic group, then add that generator. Connecting through the reference vertex therefore realizes every sufficiently long path length in the proper phase between any specified pair of vertices. Thresholds can be computed by this argument and maximized over the graph.

Each infinite path eventually stays in one component, and from then on its sampled digits lie in the periodic alphabets in (14). Take the countable union over finite initial segments. Conversely fix a witnessing entry for $b$, continue to a sufficiently late sampling time, and prescribe arbitrary sampled digits thereafter in the indicated phases. Reach a tail vertex of the first desired edge at that time via the long-path property, and connect successive prescribed edges by $k-1$ internal steps. To avoid varying the decimated prefix with that first edge, one may fix an earlier sampled edge after entry and start prescribing at the next sample. All infinite concatenations exist. The periodic product has dimension the period mean of log cardinalities, by cylinder counts and the uniform product law. This proves (14).

There is also a finite maximality test **at every smaller stride**. Within each $L$ with $|E(L)|=M$, build the $k$-step graph staying in $L$ and allow starts reachable at some time $j+nk$ in the original graph. Test whether its finite word language contains every word over $E(L)$, by reachability of the empty subset under determinization. If so, compactness and a finite union over starts give dimension $\log_p M$ (prepend one witnessing prefix for each start). Otherwise a word of some length $l$ is missing at all these starts, thus at every later sampled position in that component. At most $(M^l-1)^n$ blocks of length $nl$ remain. Countable prefixes and the finitely many components give strict loss if every candidate fails. For $M=1$ a nonempty graph with an infinite path already has maximal dimension zero.

### 8. Answer to the self-similarity question

[PROVED — PAPER] **General boundedness criterion.** Let $Y=\psi_{j,k}(K)$ be nonempty compact in $\mathbb Z_p$, $Y_n=Y\bmod p^n$. For each $n$ compute the minimum $h_n$ of a finite set cover of $Y_n$. Allowed pieces are contained in $Y_n$ and are either singletons or
$$
 b+p^m uY_n\bmod p^n,\qquad 1\le m<n,\quad b\bmod p^n,\quad u\text{ a unit}.
 \tag{15}
$$
Use all units for general linear self-similarity, only $u=\pm1$ for the signed version. Then for a nonsingleton $Y$ the exact criterion is
$$
 Y\text{ has no isolated point}\quad\text{and}\quad \sup_n h_n<\infty .
 \tag{16}
$$
In the signed case for path sets this is equivalent to **(C)**, including rational translations. In either case the supremum when finite under (16) is the least number of maps. Singletons are unrestricted self-similar and excluded by (C). This criterion uses just residue sets, permits incompatibility between optimizers at different depths and requires no guessed contraction lengths.

Proof. A nontrivial attractor of finitely many injective contractions has no isolated point: arbitrarily small address images through a point contain another point. Projecting gives covers and $h_n$ is nondecreasing by reduction. Conversely pad covers to the common bound by repetition and lift the coefficients to $\mathbb Z_p$, using slope zero for a singleton. Extract a convergent subsequence of the finite tuples. At every fixed precision the limiting tuple still covers exactly $Y$ modulo that precision. Equality of compact sets follows. Limit slopes are allowed or zero; the finite union of nonconstant images is closed, so a nonempty remaining relatively open finite set would contain an isolated point. Delete the constants. Nonzero contractions preserve $\mathbb Z_p$, and iteration or the Hausdorff metric gives the unique attractor. Any affine contraction mapping $Y$ into itself had integral translation since $Y\subset\mathbb Z_p$.

For signed slopes fix the resulting finite list of exponents and signs. Use a deterministic prefix automaton for $Y$ with a dead state, pruned of nonextendible states. Reading the translation digits as a joint stream, verify equality of the output and target **prefix sets at every length** by a finite safety graph. For each possible output prefix track its target state, and for each copy the source state and carry. Before activation the output digit must equal the translation digit; at and after position $m$ the source digit is uniquely determined by the output minus translation and carry, multiplied by the sign modulo $p$. Update the carry by subtracting the output digit from the signed digit plus translation digit plus carry and dividing by $p$ (carry in $\{-1,0,1\}$). A failed copy stays dead. Store the set of tuples for all output prefixes, extending by all $p$ digits, rejecting if target survival differs from survival of at least one copy. The clock saturates at the largest delay. Thus an infinite safe path gives an eventually periodic safe path by repeating a cycle, hence rational translations by geometric summation. Distinct fixed points are automatic for a nonsingleton attractor. This argument even decides existence for a prescribed number of maps with **unknown** exponents: in place of clocks use one permanent activation switch per copy, initially off for digit zero and required eventually on for all. Look for a reachable safe cycle with all active. The search over numbers of maps need not have a known finite negative cutoff.

**Finite cycle criterion for a family of decimations.** Suppose
$$
 Y=A_0+p^L C_D,\qquad C_D=\{\sum_{j\ge0}a_jp^j:a_j\in D\},
$$
where $L\ge1$, $\varnothing\ne A_0\subset[0,p^L)\cap\mathbb Z$, and $2\le|D|<p$. Write $D^L$ also for its low-first block integers. Mark all length-$L$ words belonging to any translate
$$
 b+\epsilon A_0\subset D^L
 \quad\text{as ordinary integers},
$$
with $\epsilon=+1$ always allowed, and $\epsilon=-1$ allowed iff $\min D+\max D-D=D$. Then **even for arbitrary unit slopes**, self-similarity holds iff the directed graph of unmarked words (prefix to suffix of length $L-1$, one vertex for $L=1$) has no cycle. In the affirmative case (C) holds.

To prove it, a translate of $uC_D$ contained in $C_D$ equals $C_D$ by equality of finite projection sizes. Its translation for fixed $u$ is unique: a nonzero additive period would force a whole ball by closure of integer multiples, impossible since $D$ is proper. On the first digit the equality permutes $D$, say by $\rho$. Each induced tail translation $(t+ua-\rho(a))/p$ gives the same equality and so equals $t$. Thus $\rho(a)=ua+(1-p)t$; taking two distinct digits shows $u$ is rational and the ordinary range forces $u=\pm1$. Reflection works exactly for the stated symmetry, with translation $(\min D+\max D)/(1-p)$; identity requires zero.

Iterate any proposed IFS until every exponent $m\ge L$. Each image fixes its first $m$ digits and must embed $Y$ into $C_D$ thereafter. At the next $L$ digits each $a\in A_0$ must map to some $b_a\in D^L$, and the induced tail translation is identical for every $a$ by uniqueness. Hence $b_a=b+\epsilon a$ with **one** integer $b$ (no separate modular wraps). Every tail in $D^\infty$ must therefore hit a mark. A cycle of unmarked words contradicts this. Conversely acyclicity forces a hit within bounded time. For each possible hit position $m\ge L$ in that bounded range, each legal preceding prefix $z$ and each fitting marked translate, use
$$
 x\longmapsto z+p^m(b+p^L t+\epsilon x)
$$
with $t$ the tail translation above. These finitely many rational maps have images inside $Y$ and cover it, proving the test. The case $D$ full gives a clopen set, covered by finitely many images by using all high translates of one fixed scale (equivalently cover each target tail by translates of the open set $Y$ by compactness, choosing rational translations). One digit gives a finite set.

For example at $p=3$ take $D=\{0,1\}$ and $K=2+C_D$, a (C) attractor with maps $3x+d-4$ for $d\in D$. The carry into digit 1 can be either 0 or 1, and stops there. Thus $\psi_{1,2}(K)=\{0,1,2\}+3C_D$, not self-similar even with arbitrary unit slopes: no mark fits. In contrast $\psi_{0,2}(K)=\{0,2\}+3C_D$ is **also** obstructed since the ordinary spread is 2. Offsets $j\ge2$ give $C_D$ for every stride. These distinctions persist at maximal tail dimension and show why it is unsafe to infer self-similarity just from dimension.

[OPEN] (16) is a characterization, not a terminating general boundedness algorithm. No general decidability claim or claim of priority over all later work is made.


### 9. Arithmetic decimation from Fourier decay

[PROVED — PAPER] **Uniform all-offset theorem.** Let $\mu$ on $\mathbb Z_p$ have support $S$ and primitive coefficient bounds $|\widehat\mu(h/p^n)|\le C p^{-\delta n}$ for $p\nmid h$, $n\ge1$. Write $A_j$ for the set of possible $j$th digits in $S$, $\pi_j(a)$ for their probabilities. Then there is $k_0(\mu)$ such that for all $k\ge k_0$ and every $j\ge0$
$$
 \psi_{j,k}(S)= A_j+p\mathbb Z_p .
 \tag{17}
$$
In fact for all sufficiently large $j$ this is $\mathbb Z_p$. The projected measure has continuous Haar density on $\mathbb Z_p$ uniformly approximated by $p\pi_j(a_0)$ with error $O_{p,C,\delta}(p^{-\delta k/2})$. Thus the projection has both maximal possible dimension 1 and a (C) presentation, even for a non-path-set source. If only $C,\delta,p$ are fixed the error estimate is uniform; support equality needs a lower bound on positive first-digit probabilities for the finitely many small offsets.

Proof. With normalized finite-group transforms, let $F_t$ indicate a prescribed string of the first $t$ sampled digits, $t\ge1$, at resolution $n_t=j+(t-1)k+1$. A frequency of $F_t$ divisible by $p$ sees only $F_{t-1}/p$ at the smaller resolution, lifted (choose $F_0=1$). For primitive frequencies we use
$$
 \|\widehat F_t\|_1\le C_p(j+1)(C_p k)^{t-1}.
$$
Indeed under uniform digits the coefficient factors over consecutive free blocks and single fixed digits. Process the blocks from most significant down, extending the frequency by higher digits. For a block of length $l$ with $N=p^l$, given lower frequency digits its factor is a normalized sum over block values $x$ of $e^{2\pi i (a+\theta)x/N}$, with $0\le\theta<1$ fixed and $0\le a<N$ the new digits. For a fixed digit the absolute sum over $a$ is 1. For a free block it is $\ll1+\log N$ by the geometric bound $\min(1,1/(2\operatorname{dist}(a+\theta,N\mathbb Z)))$, summing in order of distance. Iterate the uniform bound for each extension. The free lengths are $j$ and $t-1$ copies of $k-1$. Treating all masks separately with their full conductors instead would not give this bound.

Put $D_t=p^t\int F_t\,d\mu$. Fourier inversion after subtracting the lifted $F_{t-1}/p$ gives
$$
 |D_t-D_{t-1}|\le C p^t C_p(j+1)(C_p k)^{t-1}p^{-\delta n_t}.
$$
Thus $D_1=p\pi_j(a_0)\to1$ uniformly in digits as $j\to\infty$. From $t=2$ onward the errors sum uniformly to the asserted bound, since $p C_p k p^{-\delta k}\le p^{-\delta k/2}$ for large $k$. The locally constant densities converge uniformly and integration on cylinders identifies the continuous limit. Positive first probabilities have a common positive lower bound for a fixed law by the $D_1$ estimate. Hence each allowed first digit gives a positive density on that entire cylinder for large $k$; unsupported digits have zero mass. Compactness and continuity of the digit projection give (17). To see (C) directly for $A_j+p\mathbb Z_p$, use $x\mapsto a+p(b+x)$ for $a\in A_j$, $0\le b<p$; their images fill it.

R4-F Theorem A and R5-F (1) give (17) for the switching polynomial and rational laws of §5, **without** the initial unit-separation or Ahlfors requirements. The cutoff is uniform for fixed alphabet and positive transition bound: each occupied digit at a bounded position contains an entire coding cylinder of bounded length. For the Fan–Liao set, $\psi_{0,k}(K)=\{1,p-1\}+p\mathbb Z_p$ for all large $k$, and (12) supplies the decay independently. This cannot be deduced from distance scaling alone: the affine code $C_{\{0,1\}}$ at $p=3$ projects to itself at every stride.

**All fibers of sparse digit projection.** For the R5-F systems with a uniform Ahlfors law of dimension $\alpha_0$, fix $k$ sufficiently large as above with $k>E$ and $1/k<\alpha_0$. For each offset $j$ and each $y\in A_j+p\mathbb Z_p$,
$$
 0<\mathcal H^{\alpha_0-1/k}\{x\in S:\psi_{j,k}(x)=y\}<\infty ,
$$
with bounds independent of $y$ at fixed $j,k$. In particular this holds with $\alpha_0=\alpha$ on the Fan–Liao set. This use of uniform output decay goes beyond the support statement (17).

Indeed let $t(n)$ count sampled positions strictly before $n$, so $t(n)=n/k+O_{j,k}(1)$. Matching $l$ target digits has probability comparable to $p^{-l}$ by (17) and its density proof. Cut at the first coding precision $m\ge n$ (so $m<n+E$). A compatible stopped word already fixes the first $t(m)$ sampled digits. After removing its low $m$ digits and dividing by $p^m$, its conditional law is an admissible isometric output of a fresh suffix, since the subtracted representative is congruent to the word center. Its next sample has a nonnegative offset with the same stride. The uniform **upper** density estimate above applies regardless of the new first-digit probabilities. Thus the mass of this word conditioned on $l\ge t(n+E)$ matches is $\ll p^{-\alpha_0 n+t(m)}$. Taking a subsequential limit on cylinders and using bounded crossing multiplicity gives the lower Hausdorff estimate on the exact fiber. Conversely the crossing words that meet the fiber all match $t(n)$ digits, hence together have mass $\ll p^{-t(n)}$, while each costs $\gg p^{-\alpha_0 n}$. These covers give the upper bound.

### 10. A singular-law Ferrero–Washington theorem

[PROVED — PAPER] Jungwon Lee and Bharathwaj Palvannan, [*An ergodic approach towards an equidistribution result of Ferrero–Washington*, arXiv:2207.09620v2, Proposition 2, p. 2](https://arxiv.org/pdf/2207.09620#page=2), state the Ferrero–Washington result for an odd prime $p$, every $r\ge1$ and every fixed $\mathbb Q$-linearly independent $\beta_1,\ldots,\beta_r\in\mathbb Z_p$: for Haar-almost every $\xi\in\mathbb Z_p$ the vectors $((\xi\beta_i\bmod p^{n+1})/p^{n+1})_{i=1}^r$, $n\ge0$, are equidistributed in the unit cube. This is a theorem, not a conjecture.

For the R5-F polynomial/rational laws in §9, replace Haar by the coded law, the consecutive exponents by **any fixed sequence of distinct positive integers** $n_l$, and $\beta_i x$ by integral restricted $G_i(x)$ for which no nonzero integer combination is constant. One may also add arbitrary fixed torus vectors $b_l$ after normalizing the residues. Then
$$
 \left(\frac{G_i(X)\bmod p^{n_l}}{p^{n_l}}\right)_{i=1}^r+b_l
 \quad(l\ge1)
$$
is almost surely equidistributed modulo one. The null set can depend on all the deterministic data. In particular $X$ from the thin rational repeller works for the original multipliers and for $(X,X^2,\dots,X^r)$.

Fix an integer frequency vector $h\ne0$. For $\Phi=\sum h_iG_i$, R4-F Lemma B or its R5-F extension gives $\ll_\Phi p^{-\eta n}$ for each primitive character of $\Phi(X)$ at exponent $n$, uniformly over unit numerators (unit multiples form a compact nonconstant family). For distinct exponents $u<v$ the cross term has conductor exponent $v$ before applying $\Phi$, since $1-p^{v-u}$ is a unit. Torus shifts contribute constants of modulus one. Thus the expectation of the squared unnormalized Weyl sum through $N$ is bounded by $N+O_\Phi(\sum_{v\ge1}v p^{-\eta v})$. Chebyshev and Borel–Cantelli give almost sure convergence to zero of the normalized sums along squares, and the intervening $O(\sqrt N)$ terms are harmless. Intersect over countably many $h$ and use the Weyl criterion. For linear tests only ordinary power decay was used; Haar itself has zero nontrivial coefficients. No Iwasawa-theoretic extension is inferred.

[OPEN] Search scope: primary statements above were checked against the linked versions, including the journal version for the two §8 questions. Searches also covered multiplicative Cantor intersections, local Fourier dimension, and digit-distribution questions. No asserted solution of a named conjecture in those other directions, and no inference from unverified search snippets. The elementary path-set answers and the nonlinear Fourier applications should not be conflated: (17) is not an invocation of positive Fourier decay for arbitrary affine path sets.


## Verification record

[EXACT COMPUTATION] From the workspace root:

```sh
python3 -B theory-exploration/round6/r6-A/verify_r6_a.py
```

Exit 0 with assertions enabled. The script uses integer arithmetic and exact fractions. It lifts the quadratic equation rather than implementing the Taylor formula being tested. At $q=9$ it checks both parameters, including all row-multiplicity patterns for the two-column pruning calculation, and all targets modulo $9^4$ by convolution. Selected counts of compatible products, starting at depth zero:

| $9a$ | $x$ | depths 0 through 3 for $9x$ | depth 4 range over all targets at arity 9 |
|---|---|---|---|
| 8 | $1$ | 1, 2, 38, 4574 | 1458 to 190561896 |
| 8 | $w_+(-1)$ | 1, 2, 38, 1334 | same |
| 5 | $1$ | 1, 2, 11, 335 | 495 to 190561896 |
| 5 | $w_+(-1)$ | 1, 2, 11, 92 | same |

[EXACT COMPUTATION] Depth-six slope collision was $33/2048$ for both $9a$ values. Also checked: exact cyclic moments for $q=9,25,49$, finite critical cuts including the 56-permutation case, affine adverse block choices, 96 phase-product cases, signed cover costs at precisions 1 to 4 (offsets 0, 1, 2 give respectively $(2,2,4,8)$, $(3,6,12,24)$, $(2,2,2,2)$), two length-two cycle tests, 140 sparse-prefix comparisons with the directly iterated rational test, digit-mask factorization and Weyl cross-term identities. During development two assertions exited 1: using only four blocks of a nonfixed point for a six-block test, and ignoring wrap in the last digit of a finite cover. The former now lifts to six blocks; the latter now checks the actual minimum allowing last-digit wrap. No finite test proves a limit, a universal decision procedure, or novelty.

## `xhigh` Recommendation

[OPEN] **Yes.** Target: decide whether for every admissible $p,e,a$ and every $y\in\mathbb Z_p$ one has $\dim_H F_q(y)=q\log_q2-1$, separately testing uniform two-sided Hausdorff bounds. A positive dimension answer would give $k_*=q$; a negative one needs a genuine infinite-scale obstruction. Start with the exact cut recursion (3), (5), retaining (8) rather than identifying all E states. Do not infer parameter dependence from the finite table.

## Handoff Candidates

1. [PROVED — PAPER] **Published open questions, first priority: Hare–Vávra §8, pp. 284–285.** Equation (14) and the forbidden-word test give the maximal-dimension classification, strengthening published Theorem 7.1. Equations (15)–(16) characterize self-similar decimations; the cycle test decides a subclass, with an explicit negative example even for unrestricted unit slopes. Elementary graph, compactness and carry arguments; not Fourier-dependent. The boundedness criterion is not a general terminating algorithm.
2. [PROVED — PAPER] **Nonlinear counterpart, Fourier-dependent.** Equation (17), continuous projected densities, and all-target sparse digit slices of dimension $\alpha_0-1/k$ for the Ahlfors systems. The projection argument uses power decay, and the slice argument its uniformity under normalized histories. §10 gives the singular-law extension of Ferrero–Washington, not a solution of a conjecture.
3. [PROVED — PAPER] **Fan–Liao, elementary.** Sharp coverage, diagonal rigidity, (4)–(7) for exceptional targets, and (8)–(9) for the strict second-jet improvement. Exact bounds rather than an expected-dimension identity at $q$.
4. [PROVED — PAPER] **Fan–Liao, Fourier-dependent.** Effective bound (10), all-target conditional measures (13), and the unequal-width extension of §5. The effective proof specializes and quantifies R4-F/R5-F rather than merely invoking unspecified decay constants.
5. [OPEN] Independent review should separate validity from priority. Remaining gaps are the optimal thresholds and arithmetic dependence, a structural simplification of (6) including existence of infinite zero-dimensional examples here, and the general decidability issue in §8.
