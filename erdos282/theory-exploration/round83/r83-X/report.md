SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R83-X | Bounded real crossings rule out nonperiodic algebraic shadows

**Paper argument, not a solution of Erdős #282.** An attempted construction was to make the roots Laurent polynomial outputs of a Fibonacci-growth integer trajectory, giving successive log ratio $(1+\sqrt5)/2$ inside the admissible greedy range. The construction fails in a substantially more flexible setting. The obstruction does **not** require a real zero in a root polynomial, nor the same polynomial or coefficients twice.

The proof uses the small-height auxiliary linear algebra of [R5-X §4](../../round5/r5-X/report.md) but replaces its marker and pole specialization by a real saddle crossing. We give all details needed here. In particular a *finite crossing* has two separately adjustable ends. It is not the forward orbit of one fixed point on a stable axis. The bounded-degree algebraic data need not have bounded coefficients until after a compactness and recurrence argument.

## 1. Statement

Fix constants $D,L\ge 2$, $C>0$, $s\in\mathbb N$, and $\gamma>1,\ \delta>0$. A block has positive integers $X_0,\ldots,X_{m+1}$ with
$$
 \gamma\le \log X_{i+1}/\log X_i\le D+1 .
$$
At row $0\le i<m$ take $(X_{i+1},X_{i+2})=T_i(X_i,X_{i+1})$. Use just one of the following three types throughout, allowing row-by-row choices within that type:

* **M**: $T_i(x,y)=(y,c_i x y^{d_i})$, $1\le d_i\le D,\ c_i>0$.
* **A**: $T_i(x,y)=(y,c_i x y^{d_i}+b_i)$, $1\le d_i\le D,\ c_i\ne0$.
* **E**: $T_i(x,y)=(y,P_i(y)/x)$, $3\le \deg P_i=d_i\le D$.

For A and E impose also the fixed closed real crossing condition in §2. For M no such assumption is needed. All maps are birational. Each row supplies between 1 and D roots
$$ n_{i,k}=Q_{i,k}(X_i,X_{i+1})\in\mathbb N,\qquad n_{i,k}\ge X_i^\delta .$$
The Q are Laurent polynomials in two variables with both exponents between $-D$ and D. Every nonzero coefficient in a map or output is rational, has absolute value in $[1/L,L]$, and has multiplicative height at most $X_i^\epsilon$ (maximum absolute part in lowest terms). Zero coefficients are allowed. In particular real coefficients range over a compact set but their heights are **not** bounded independently of the states.

**Theorem.** There exist $\epsilon>0$, $m_0$, $X_*$ depending only on the fixed data, including the fixed crossing data for A or E, such that for all such blocks with $m\ge m_0,\ X_0\ge X_*$,
$$
 \left|\alpha-\sum_{0\le i<m}\sum_k n_{i,k}^{-2}\right|>X_m^{-\delta}
 \tag{1}
$$
for every real algebraic $\alpha$ of degree at most s and naive height at most $X_0^C$ (maximum absolute coefficient of the primitive minimal polynomial).

**Use for the actual problem.** In a rational ordinary square-greedy trajectory, any block as above followed by a root at least $X_m^\delta$ has incoming remainder equal to the displayed sum up to $O(X_m^{-2\delta})$. A stop there gives error zero. The incoming denominator at sufficiently late first root n is at most $n^{5}$: it divides the seed denominator times the product of squares of all earlier roots, which is $n^{4+o(1)}$ by $n_{j+1}>n_j^{3/2}/2$ and backward summation. Indeed the number of ordinary predecessors is $O(\log\log n)$ and the constant factors in the growth law contribute only $O(\log\log n)$ to the log product. Any early distinct-root irregularity is a fixed prefix. The first output satisfies $n\le X_0^{B}$ for $B=D(D+2)+2$ at large $X_0$. Thus (1) with $s=1,C=5B$ rules out arbitrarily long such late blocks, dropping a final row if needed. The result also handles finite words directly whenever their actual incoming heights meet the hypothesis.

For an infinite trajectory satisfying these conditions, with coefficient heights $X_i^{o(1)}$ instead of the fixed-power bound, the reciprocal-square sum is transcendental. Indeed if algebraic of fixed degree, subtracting any initial segment yields an algebraic number of that degree with height at most a fixed power of its first remaining state: the product of the earlier root squares clears the prefix and its log is $O(\log X_i)$ by backward geometric summation. Translating the minimal polynomial and clearing this denominator to its degree proves the assertion about height. Apply (1) to a sufficiently late fixed-length block with this C, using the lower bound on every later root for the $O(X_m^{-2\delta})$ tail. The argument for the infinite sum does not require greediness. For example, $X_{i+2}=X_i X_{i+1}$, $X_0=2,X_1=3$ and the single outputs $X_i^2+1$ or $X_i^2+2$, chosen by **any** bit sequence, eventually give literal ordinary greedy words for their infinite sums: the log ratio tends to $(1+\sqrt5)/2>3/2$, so every late tail after n is $o(n^{-3})$. Neither output has a real zero.

## 2. Real crossing hypothesis and examples

For A or E fix a real affine invertible chart mapping a closed box $[-r,r]^2$ with coordinates $(a,b)$ into the nonzero-coordinate locus, $r>0$. Fix real $\lambda,\mu$ with $|\lambda|<1<|\mu|$. Require that each map in this chart, defined on a neighborhood of the box, be
$$
 (a,b)\mapsto(\lambda a,\mu b)+g_i(a,b)
$$
with sup norm and Lipschitz estimates
$$
 |\lambda|+\operatorname{Lip}(g_i)\le q<1,\quad
 |\mu|^{-1}(1+\operatorname{Lip}(g_i))\le q,\quad
 \max(1,|\mu|^{-1})|g_i(0)|\le(1-q)r.
 \tag{2}
$$
Here one common $q<1$ is fixed. Since the box avoids the axes and the maps have the displayed forms with bounded coefficients, these conditions persist under rowwise coefficient limits with fixed supports. It suffices that they hold on the box; an image of the whole box need not lie inside it.

Thus all sufficiently small rowwise $C^1$ perturbations of a fixed map of the indicated form with a nonzero real hyperbolic saddle work, using a small eigenbasis chart and making the bounds strict at the reference map. Two concrete examples:

* $T=(y,xy^d-1)$, $d\ge1$, has a fixed point $(t,t)$ with $t>1$ solving $t^{d+1}-t-1=0$. The derivative polynomial is $z^2-dt^d z-t^d$, negative at 1, positive at $-1$, negative at 0.
* $T=(y,(y^d-1)/x)$, $d\ge3$, has a fixed point $(t,t)$ with $t>1$ solving $t^d-t^2-1=0$. The derivative polynomial is $z^2-dt^{d-2}z+1$, with one root in $(0,1)$ and another above 1.

The existence of a local chart alone says nothing about integrality of a proposed orbit. The actual integer trajectory may be far from the chart; the chart is used only **after** extracting rational identities.


## 3. From a failed bound to algebraic tails

Suppose (1) false. Take witnesses with $m,X_0\to\infty,\ \epsilon\to0$, and center at $\lfloor m/2\rfloor$, now using signed offsets $i\in\mathbb Z$. Each fixed finite neighborhood exists eventually. Pass diagonally so discrete row data including supports stabilize, real coefficients converge, and
$$
 \rho_i=\lim \log X_{i+1}/\log X_i,\qquad
 \rho_{i+1}=d_i+\tau/\rho_i,\qquad
 \tau=1\ \text{in M,A},\quad \tau=-1\ \text{in E}. \tag{3}
$$
This follows from the leading terms and compact coefficient bounds. Each $\rho_i$ is irrational: a reduced $p/q>1$ at i would give a previous ratio with strictly smaller positive reduced numerator q by (3). Continuing backwards is impossible. The closure of the slopes avoids every rational for the same reason applied to a recentered two-sided limit. Thus any bounded list of nonzero integer linear forms in $1,\rho_i$ stays uniformly away from zero, also on the entire shift closure. Every Q has a unique highest-weight monomial, of weight at least $\delta$, since the corresponding term dominates at the actual points.

To preserve possible small differences in the **arithmetic** step, first use the coefficient field K of [R5-X §4.1](../../round5/r5-X/report.md). Explicitly, diagonally ensure each polynomial expression with rational coefficients in finitely many of the moving coefficient sequences is eventually zero or eventually nonzero. Quotient by eventual zero and take fractions. Every fixed nonzero element specializes to a nonzero rational of height $X_i^{o(1)}$ at any fixed reference offset i by the finite log ratios and subpower input heights. This also gives a subpower lower bound on its absolute value. We do not evaluate arbitrary K elements at their real limits.

At offset i start with independent variables $(x,y)$ and apply the successive maps formally, writing $(z_h,z_{h+1})$ for the state at distance h with $z_0=x,z_1=y$. In $U=1/x,V=1/y$ assign a Laurent monomial of exponent $(a,b)$ weight $a+\rho_i b$. Form
$$
 f_i=\sum_{h\ge0}\sum_k Q_{i+h,k}(z_h,z_{h+1})^{-2},\qquad
 S_i(x,y)=\sum_k Q_{i,k}(x,y)^{-2}.
$$
Here a series has only finitely many terms below each weight bound, and a nonzero series has a unique least monomial. These series form a field: factor the least monomial and use a geometric series for the remaining positive-weight part.

For later uniformity, the support of $f_i$ lies in
$$ |a|+|b|\le K_0(a+\rho_i b),\qquad a+\rho_i b>0, \tag{4}$$
for one fixed $K_0$ over the limiting array and its shift closure. To see this let
$$
 e_0=(1,0),\quad e_1=(0,1),\quad
 e_{h+2}=d_{i+h} e_{h+1}+\tau e_h,\qquad v_h=\operatorname{wt}(e_h).
$$
By (3), $v_{h+1}/v_h=\rho_{i+h}\ge\gamma$. In M,A all $e_h$ have nonnegative coordinates. In E, for $h\ge1$ the first is nonpositive and the second positive with magnitude at least that of the first, by the recurrence with $d\ge3$ (both the second and the sum of coordinates stay positive and nondecreasing from $h=1$). Thus $|e_h|_1\ll_\gamma v_h$ in all cases. Each $z_h$ has exponent $-e_h$ times a nonzero constant and a unit $1+$ higher terms. The new unit corrections in A use $e_{h+2}$ for the additive term. In E the lower P terms use positive multiples of $e_{h+1}$ and inversion of earlier units; in M no additional corrections occur. Products, powers, and unit inverses preserve the cone. For an output the top monomial has weight at least $\delta v_h$ in the growing variables; all differences to lower monomials have weight $\gg v_h$ by the uniform separation after (3), with exponent norms $O(v_h)$. Expanding the reciprocal square proves (4). These same arguments justify every expansion over real limiting coefficients. Each given finite-weight truncation depends on finitely many rows and finitely many field operations dividing only by nonzero leading coefficients. With a uniform upper weight cutoff one can use a uniform finite number of rows.

We recall the arithmetic dimension argument explicitly. Let $\alpha$ be the alleged approximation and $R_i$ the numerical difference after subtracting all rows before offset i. Write $B=D(D+2)+2$. At late blocks all roots are $\le X_j^B$, and
$$
 \log\prod_{j<i,k} n_{j,k}^2
 \le 2DB\,(\gamma-1)^{-1}\log X_i.
$$
The left endpoint to power C is $X_i^{o(1)}$ since the centered index recedes. A common integer clearing $1/X_i,1/X_{i+1},R_i$ into algebraic integers therefore has size at most $X_i^{A+o(1)}$, $A=D+2+2DB/(\gamma-1)$; include the leading coefficient of the primitive minimal polynomial of $\alpha$. Its conjugates are bounded by 1 plus its height by the polynomial root bound. It follows that the conjugates of $R_i$ are $X_i^{o(1)}$ in upper bound by geometric growth of the states and the root lower bound.

Fix $T>3sA+1$. By (4), killing all terms through weight $TE$ in $H(U,V,f_i)$ imposes $O((TE)^2)$ linear conditions on the $(E+1)^3$ coefficients of H in three variables of individual degrees at most E. Enlarge the cone to include $(1,0),(0,1)$ here. Take E sufficiently large, the same at every offset, to obtain a nonzero solution over K.

If $H(U,V,f_i)$ is nonzero, let its first weight be $b>TE$. Take fixed J with $2\delta\gamma^J>b$. Replacing $f_i$ by its first J rows leaves the leading monomial unchanged. This is now a rational expression. On specialization at $(1/X_i,1/X_{i+1})$ its absolute value is $X_i^{-b+o(1)}$: clear the fixed rational numerator and denominator, and in each use the unique leading monomial with the two-sided subpower coefficient bounds. The replacement differs from $R_i$ by at most
$$
 X_{\rm end}^{-\delta}+O(X_{i+J}^{-2\delta})
$$
using the alleged approximation and the lower root bound, where $X_{\rm end}$ denotes the original $X_m$. This is smaller by a fixed power than $X_i^{-b}$ since the right endpoint recedes. The derivative of H in its last argument is bounded by $X_i^{o(1)}$ on the bounded real arguments involved. Thus the specialized value at $R_i$ is nonzero of the same size. Clearing with the common integer above to power $3E$, and a subpower coefficient denominator, gives a nonzero algebraic integer with other unscaled conjugate values at most $X_i^{o(1)}$. Its norm gives $b\le3EsA$, impossible. Consequently $H(U,V,f_i)=0$ at every i over K.

## 4. Passing to real coefficients, and obtaining returning rational traces

The arithmetic field cannot simply be embedded into the real limit. Instead specialize the **finite coefficient vector** of each H and divide by its maximum absolute entry, then take a convergent subsequence, at all offsets diagonally. Its limit is nonzero. The equations for any one Laurent coefficient of $H(U,V,f_i)$ use finitely many rows and divide only by nonvanishing leading coefficients in the expansion of $f_i$. Each such equation holds eventually for the original coefficient sequences and remains true after scalar normalization. Hence the real limiting $f_i$ is algebraic with an annihilator of individual degrees at most E.

This last property persists in the compact two-sided shift closure of the limiting array of coefficients, supports, maps and slopes. Indeed, for any fixed exponent vector the coefficient equations are continuous along coordinatewise converging arrays: weights of that vector stay bounded, (4) bounds the finitely many relevant exponents, and every leading-monomial choice in the necessary rows is locally constant by slope separation. Normalized annihilators have convergent subsequences. Take a nonempty minimal compact invariant subset of this closure (nested compact intersections and the minimal-set principle suffice). Every point is recurrent in positive time: its positive limit set is a nonempty compact invariant subset, hence the whole set.

At each offset take the primitive irreducible equation $P_i(U,V,Z)$ of $f_i$ over the real rational function field, unique up to a nonzero scalar. Its three individual degrees are at most E by clearing denominators and Gauss's lemma. Choose a point in the minimal subset maximizing the sum of these degrees at offset zero. In a relative neighborhood each individual degree is then constant, and the projective coefficient vector varies continuously. In fact if points tend to the chosen one, pass to a subsequence with constant degree triple and convergent normalized polynomials. The nonzero limit annihilates the limiting branch by the same coefficientwise argument, so is a multiple of its primitive polynomial. The degree sum cannot increase; the three degree inequalities must therefore all be equalities and the limit a constant multiple. This also proves continuity at every point with maximal degree sum. In particular the chosen orbit returns infinitely often to points of maximal degree sum.

At every cut form $F_i(x,y)$ by taking minus the penultimate coefficient of $P_i$ in Z divided by the degree in Z times its leading coefficient, substituting $(U,V)=(1/x,1/y)$. These are rational functions with numerator and denominator of degrees bounded uniformly; the denominator is **not identically zero**. Their relation is
$$
 F_i=S_i+F_{i+1}\circ T_i. \tag{5}
$$
Indeed the weights for the next coordinates multiply by $\rho_i$ under substitution by $T_i$, so the identity $f_i=S_i+f_{i+1}\circ T_i$ follows first for finite sums and then by passage to the weighted limit. Substitution transports monic minimal equations, since the maps are birational and translating the last variable by a rational function preserves irreducibility. The normalized trace gives (5). At returns to a maximal-degree point, numerator and denominator can be taken with converging coefficients and nonzero limiting denominator polynomial by the preceding projective argument. One can clear the inverted variables by the same monomial throughout; no reduction of fractions is required.


## 5. Algebraic curves cannot bound both ends of a long orbit segment

We record one geometric fact for any of the three types, allowing varying maps. Fix a degree cap H. Suppose there are infinitely many distinct initial points, obeying the birational recurrence for J steps with all coordinates nonzero and the inverse formulas valid, and both initial and final points lie on zeros of respective nonzero polynomials of total degrees at most H. Then J is bounded in terms of H alone.

Here is a proof. Work over the complex numbers. Some irreducible component of the first curve contains infinitely many points. The pulled-back last equation vanishes identically on that component, since after clearing denominators two plane curves without a common component have only finitely many common points. The coordinate pairs along this curve are related birationally: none of the required denominators vanish identically since they are nonzero at the selected points. Thus the final image is also a curve of degree at most H, and both pairs generate the same function field. On the smooth complete model of this field each of the first two and last two coordinate functions has pole orders at most H. Indeed a nonconstant coordinate has degree at most H as a map to the projective line, by intersecting a generic coordinate line with its plane curve; no pole order exceeds that degree. A constant coordinate has no poles.

For clarity, only the following elementary curve facts are used: a nonconstant rational function on a complete curve has a pole, and the sum of its pole orders on the normalization equals its generic fiber degree. Equivalently in function-field terms this degree is the field extension degree over the coordinate, bounded here by the degree of the plane equation in the other coordinate. Neither the intermediate curve degrees nor the number of points at infinity are assumed bounded.

Choose a nonconstant coordinate near the middle (at least one of each pair is nonconstant) and a place at which it has a pole. Write $a_j$ for the **signed pole order** of coordinate j, so a zero gives a negative integer. At the chosen index $t=J/2+O(1)$ we have $a_t\ge1$.

* In E, at each positive $a_j$ we have $a_{j-1}+a_{j+1}=d_{j-1}a_j$. At least one neighbor has order at least $3a_j/2$. Continuing that way, every subsequent order at least doubles, since each $d\ge3$ and the preceding order is smaller. This violates the endpoint cap.
* In M or A, any two consecutive nonnegative orders, at least one positive, give forward growth at least as fast as Fibonacci addition: the product term has positive pole order and cannot cancel a constant. If such a pair begins at or before t, the last pair violates the cap for large J. Hence both neighbors of $a_t$ must be negative. To have $a_{t+1}<0$ requires $a_{t-1}+d_{t-1}a_t\le0$ (with equality in the presence of a nonzero constant). At the preceding update the output $a_t>0$ therefore requires
$$
 a_{t-2}=a_t-d_{t-2}a_{t-1}\ge2a_t .
$$
The same reasoning repeats backwards by twos: any nonnegative pair encountered has ample time for forward growth. The first pair would exceed the cap.

This proves the geometric fact. It applies to a merely infinite set of points; no algebraicity or even differentiability of the whole real arc is needed.

## 6. Real segments with bounded endpoints but a growing positive sum

For A,E use (2). In chart coordinates write $v_j=(a_j,b_j)$ locally (these letters are not the pole orders or map constants). For any interval of steps $[l,r')$, prescribe $a_l$ and $b_{r'}$ anywhere in the box. Solve at once on bounded sequences
$$
 a_{j+1}=\lambda a_j+g_{j,1}(v_j),\qquad
 b_j=\mu^{-1}(b_{j+1}-g_{j,2}(v_j)).
$$
As a simultaneous fixed-point operator, keeping the boundary coordinates prescribed, this maps the closed sequence box into itself and is a contraction of factor at most q by (2). The unique solution is an actual trajectory segment. Likewise on a forward half-line one only prescribes the first a, and on a backward half-line only the last b. At cut i let the two sets of possible half-line endpoints in physical coordinates be $D_i^+$ (bounded future) and $D_i^-$ (bounded past). Each contains infinitely many points varying the prescribed coordinate. Forward iteration maps $D_i^+$ into every later $D_j^+$; inverse iteration maps $D_j^-$ into $D_i^-$ for $i<j$. On these orbits the inverse formulas are valid because all coordinates stay away from zero: in A invert by dividing by $c_i y^{d_i}$ and in E the equation gives $P_i(y)=x z\ne0$ with consecutive coordinates x,y,z.

For M work in logarithms, where maps are $v_{j+1}=A_j v_j+h_j$ with
$$
 A_j=\begin{pmatrix}0&1\\1&d_j\end{pmatrix},\qquad h_j=(0,\log c_j).
$$
There are invariant directions $e_j^+=(1,p_j)$ and $e_j^-=(1,t_j)$ with $p_j=\rho_j$, $t_j=1/(t_{j+1}-d_j)<0$. The latter exists by solving backwards from 0 at a receding right end and taking a compact subsequential limit. In the limit $-1\le t_j\le-1/(D+1)$, hence $|t_j|\le(1+1/(D+1))^{-1}<1$. The two bases are uniformly invertible; $A_j e_j^+=p_j e_{j+1}^+$ and $A_j e_j^-=t_j e_{j+1}^-$. The inhomogeneous equation has a bounded two-sided particular solution: in the contracting component sum the forcings from the past with forward products, and in the expanding component sum from the future with minus the inverse products. Both series converge geometrically, uniquely among bounded solutions.

For M take $D_i^+$ in physical coordinates by exponentiating this bounded solution plus a multiple in $[-1,1]$ of the contracting direction at i, and $D_i^-$ similarly with the expanding direction. They have the same inclusions as above. A finite connecting path is obtained by adding both the forward contracting perturbation from its left and the backward contracting perturbation from its right to the bounded solution. All lie in one compact physical box away from the axes. The bounded two-sided solution and the directions are continuous under coefficient and slope convergence in the shift closure: for $t_j$ the backwards maps contract uniformly on the limiting negative interval by the derivative bound, and for the forced solution use the uniform geometric tails.

Return to the recurrent orbit of §4. Let $B_i$ denote the chosen nonzero denominator polynomial of $F_i$ there, of uniformly bounded total degree. Only finitely many indices have $D_i^+\subseteq\{B_i=0\}$: two such indices at unbounded distance would give infinitely many distinct paths between their two zero sets by forward iteration, contrary to §5. The identical conclusion holds for $D_i^-$ by backward iteration. Choose one of the infinitely many maximal-degree returns avoiding both finite lists and shift it to index zero. Select a point of $D_0^+$ and a point of $D_0^-$ where $B_0$ does not vanish.

Take positive return times $J\to\infty$ to this point of the shift space, meaning that the shifted coefficient and slope arrays converge to the unshifted array. For each J use the connecting segment with the selected left and right boundary parameters from cut zero. Its starting and ending points converge to the two selected physical points. For A,E this follows by a diagonal extraction of bounded trajectories from either end: every limit solves the respective half-line problem with its given boundary coordinate, and uniqueness identifies the limit. For M it follows from continuity and uniform geometric decay. Thus $F_0$ at the start and $F_J$ at the end are bounded by constants independent of J, using the returning numerator and denominator representations of §4.

Finally perturb the initial point by an arbitrarily small amount for each finite segment if necessary, so that all map, trace and root denominators are defined, and the evaluated Q do not vanish. There are only finitely many excluded algebraic zero sets at that J, all proper by birationality. By continuity keep the endpoint bounds up to an additive 1, and keep the full segment in a fixed slightly enlarged compact box away from the axes. The real Laurent polynomials Q are uniformly **bounded above in magnitude** on that box by some M, since supports and coefficients are bounded. Telescoping (5) now gives
$$
 O(1)= F_0(v_{\rm start})-F_J(v_{\rm end})
 =\sum_{j=0}^{J-1} S_j(v_j)\ \ge J/M^2 ,
$$
where the v in this display are physical trajectory points. This is impossible. We have proved (1).

**Boundary.** The result excludes moving, not merely periodic, recipes with the stated fixed degree and compactness restrictions. The argument gives no reason for arbitrary digits of a rational square-greedy input to follow such an integer recurrence, even on long finite blocks. It is not a universal termination theorem.

**Finite checks.** Run python3 -B audit.py in this directory. The checks below concern finite identities, not compactness, the asymptotic theorem or the conjecture.

