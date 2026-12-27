SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R90-X | A multivariate obstruction to positive-density termination

**Paper results, on the original rule.** This is a finite-length method for moving families of rational starts; it does not let the length be unbounded at a fixed input. Its new feature is that neither the exponent ratios of the box sides nor any coordinate's leading derivative type need to be specified. Rational resonances can be peeled until an *exact identity* or an oscillatory phase is forced. In particular it applies to arbitrarily many initial exact halvings in [R89-X](../../round89/r89-X/report.md), with no special exclusions among those branches.

## 1. Statements

Fix integers $k,d,D\ge1$ and constants $0<\alpha<C$. Denote by a box the product of d integer intervals $[T_i,2T_i)$ with $M^\alpha\le T_i\le M^C$. Then some $\epsilon,\eta>0$ have the following property for sufficiently large M. Let $S\in\mathbb Q(t_1,\ldots,t_d)$ be given by polynomials of degree at most D and coefficient heights $\le M^\epsilon$ (maximum of absolute numerator and positive denominator in lowest terms). Suppose there is **no identity**
$$
 S=\sum_{i=1}^{l} Q_i^{-2},\qquad 1\le l\le k,\qquad 0\ne Q_i\in\mathbb Q[t_1,\ldots,t_d]. \tag{1}
$$
Then the fraction of points in the box at which S is defined, positive, and terminates in at most k steps by the original ordinary square greedy rule is $O(M^{-\eta})$, where the denominator in this fraction is the **whole** box. No bound on any actual root is required. The same conclusion holds with the distinct-root opening on the original two windows: any forced nonordinary step in a word of length $\le k$ has root at most $4+k$, so it too can be peeled.

For example (1) cannot hold if S takes a negative value on a nonempty real open set; in particular, a simple pole at a real smooth point suffices. Even an identity in rational functions with rational-function outputs rather than polynomial outputs could not evade that sign test. We do **not** assert a converse from (1).

**First-root consequence.** For each fixed $k\ge2$ there are $\delta_k,\eta_k>0$ such that, except for $O_k(N^{1-\eta_k})$ integers $n\in[N,2N)$, the following holds simultaneously for **every** reduced
$$
 n^{-2}<A/B<(n-1)^{-2},\quad A\le n^{\delta_k},\quad
 \operatorname{num}(A/B-n^{-2})\le n^{\delta_k}.
$$
Its square greedy expansion does not terminate in the first k roots. In fact the same exception count holds for the **number of starting fractions** causing a failure. Both the initial and following reduced numerators may vary. Replacing the exponent condition at the second numerator by a small power of the **second root** is allowed after shrinking the exponent. In particular the result holds for all strict unit-to-unit transitions, including those with $n^2-B$ a square. This goes beyond a claim that such transitions must eventually encounter a large numerator: that alone does not imply survival through even the next root after the encounter.

Independent of the numerator conditions, the first theorem also gives power-saving frequency of termination within k steps on **every specified** bounded-degree integer-polynomial family of rational inputs with a real sign change as above, even allowing moving coefficients of sufficiently small power height. For example $1/(u^2-v)$ with $u,v$ varying on arbitrary power-length dyadic scales, or $1/(T(t)^2-b)$ with a moving nonconstant polynomial T and real positive b for which T takes a value of magnitude less than $\sqrt b$, are covered. Only points in the relevant positive domain count.

## 2. Dense sequences and ignoring algebraic exceptional sets

We prove the theorem by contradiction with all coefficient heights $M^{o(1)}$ and a set of terminating tuples of relative size $M^{-o(1)}$, calling such a set dense in this proof. This implies the fixed constants assertion: otherwise take both exponents tending to zero along arbitrarily large counterexamples. Fix the exact length along a dense subset and pass to a subsequence so
$$ T_i=M^{\rho_i+o(1)},\qquad \alpha\le\rho_i\le C . $$
Whenever a new finite list of rational coefficients of subpower height is introduced, we may stabilize signs of all rational polynomial expressions in them by diagonal subselection. The quotient by eventually zero sequences and passage to fractions give a characteristic-zero field K; each nonzero element is represented by rationals of height $M^{o(1)}$, in particular of absolute value $M^{o(1)}$ with both upper and lower bounds. This is only a convenience for exact algebraic cancellations. Finite lists of such identities and inequalities hold after specialization eventually. Finitely many further subselections, including choices of rational square roots when present, are harmless.

For a nonzero polynomial P over K put
$$ w(P)=\max_{P_\nu\ne0}\nu\cdot\rho,\qquad P_0=\sum_{\nu\cdot\rho=w(P)} P_\nu t^\nu .$$
Write weight differences for quotients of polynomials. For any fixed finite collection of nonzero polynomials, on a still dense subset we can require
$$ |P(\mathbf t)|=M^{w(P)+o(1)} \tag{2}$$
uniformly for all of them. For a direct proof normalize coordinates by $T_i$ and divide by $M^{w(P)}$. The coefficients are at most $M^{o(1)}$ and some have size at least $M^{-o(1)}$. In one variable of fixed degree b, if values of magnitude $\le\theta$ occur on a fraction u of a grid with $u\gg_b T^{-1}$, choose $b+1$ such points separated by $\gg_b u$ in the normalized variable. Lagrange interpolation bounds each coefficient by $O_b(\theta u^{-b})$. In several variables, if a dense set had values $<M^{-\xi}$ for some fixed $\xi>0$, a dense set of fibers would have such values on a dense fraction of each fiber (use half the overall fraction). Interpolation makes every coefficient in that variable $<M^{-\xi/2}$ on these fibers, contrary to induction applied to a coefficient with a large scalar component. Thus for each fixed $\xi>0$ the failing fraction is bounded by a fixed negative power along the sequence; otherwise a subsequence contradicts the argument. Let $\xi$ decrease to zero sufficiently slowly, losing at most half the dense subset. This proves (2).

When needed partition each side into cells of length $T_i M^{-o(1)}$, using a sufficiently small relative width, so (2) continues on the **real** cells containing the selected points, enlarging the error exponents by $o(1)$. This follows by the normalized first derivative bound $M^{o(1)}$ for each polynomial. The number of cells is $M^{o(1)}$, so a single real box with a dense set suffices. One may preserve (2) on a slightly enlarged box using the same argument. On it, any fixed derivatives of a rational homogeneous expression of weight b have size $\le M^{b+o(1)}$ in **scaled derivatives** $T_i\partial_{t_i}$, provided its denominator was protected in (2). A nonzero such expression has the corresponding lower bound when its numerator is protected too.

## 3. The principle for a highly curved real phase

Here and below the ceiling after a positive offset uses the exact map
$$
 {\cal T}(X)=\left(X^{-2}-\lceil X\rceil^{-2}\right)^{-1/2}.
$$
We need a finite-depth exclusion principle for real phases sampled on an integer interval. We give the details because large lower-degree polynomial parts are allowed, so an absolute bound on the phase in terms of its high derivatives would not suffice.

Take an interval of length $U=M^{\lambda+o(1)}$, $\lambda>0$, and a positive smooth X with
$$
 X=M^{p+o(1)},\qquad U^j |X^{(j)}|\le M^{p+o(1)}\quad(j\ge1),\qquad
 U^j |X^{(j)}|=M^{\beta+o(1)}\quad(j\ge j_0), \tag{3}
$$
for fixed $p\ge\beta>0$ and some fixed $j_0$. Bounds here and in applications need only hold for each fixed derivative order used. Then no dense subset of the integer arguments can terminate in a fixed bounded number of ordinary steps from the coordinate X.

We may assume the length (number of steps) of the proposed terminations is a fixed positive integer. Choose an integer $D\ge\max(1,j_0)$ with $r=\beta/(D+1/2)<\lambda$. Split into progressions with step $\lfloor U/M^r\rfloor$; a dense subset remains dense on some progression, of length $R=M^{r+o(1)}$. Use its integer index t; high derivatives of order $j\ge D+1$ now have magnitude $R^{D+1/2-j+o(1)}$, and low derivatives have the upper bounds with scale R and amplitude $M^{p+o(1)}$. Write $\alpha_j=X^{(j)}/j!$ in these coordinates.

As in [R89-X §2](../../round89/r89-X/report.md), for every nonzero integer frequency vector $(l_i)_{0\le i\le D}$ of size $\le R^{1/50}$ the mean exponential of $\sum l_i\alpha_i$ saves a fixed positive power of R. Indeed for the first nonzero index i take the derivative of order $D+1-i$ and then the next derivative; the i-term dominates, the first of these derivatives is monotone with magnitude between $R^{-1/2-o(1)}$ and $R^{-1/2+1/50+o(1)}$. Repeated short differences and the first derivative test give the saving, exactly as there. No low derivative of X enters that estimate. By the triangular Fourier majorant, the offsets $\theta=\lceil X\rceil-X$ of a dense subset can be taken between $\mu$ and $1-\mu$ with $\mu=M^{-o(1)}$ tending to zero sufficiently slowly. In particular termination right now is impossible on a dense subset.

### Marks and a new real phase

Use integer shifts $1\le h\le H=\lfloor R^\gamma\rfloor$ with $\gamma=1/(1000(D+1))$. For sufficiently small fixed $\tau>0$ let $L=\lfloor R^\tau\rfloor$. Mark h at t if the centered fractional parts $c_i$ of $h^i\alpha_i(t)$ satisfy
$$
 -2/L\le c_1\le-1/L,\qquad |c_i|\le L^{-2i}\quad(2\le i\le D). \tag{4}
$$
Let V denote the box volume. Up to a set of t of power-saving fraction the number of such h is $\gg HV$, and the **total** number of outer marks is $\ll RHV$, where the outer mark replaces the first range by $[-3/L,-1/(2L)]$ and doubles the other widths. Indeed for any nonzero frequency vector of size $\le R^\chi$ with sufficiently small fixed $\chi>0$, the mean square over t of the corresponding h-average is $O(H^{-1}+R^{-\nu})$ for a fixed $\nu>0$ by the previous oscillation bound applied to $l_i(h^i-\tilde h^i)$. As in R89-X §2, the minorant and majorant by product triangles cost in mean absolute discrepancy at most
$$ O_D\big((H^{-1}+R^{-\nu})^{1/2}+R^{-\chi}/V\big). $$
Choose $\chi<\min(\gamma,\nu)/20$, then $\tau<\chi/(1000(D+1)^3)$. The error is smaller than V by a fixed power. This proves the two claims by Markov and summation.

Discard t within $2HL$ of an endpoint. For each dense target t, each retained mark h and $1\le j\le L_*=\lfloor\mu L/20\rfloor$, set $w=t-hj$ and
$$
 P(z)=\lceil X(t)\rceil+\sum_{i=1}^D (h^i\alpha_i(t)-c_i)(z-j)^i,\qquad
 E(z)=P(z)-X(w+hz).
$$
In the scaled variable $v=z/L$, on $0\le z\le L_*$,
$$ E(z)=\theta+\xi(v-j/L)+O(M^{-b}),\qquad \xi=-L c_1\in[1,2], \tag{5}$$
with the same power error after any fixed number of derivatives in v, for some $b>0$. The higher marks give $O_D(L^{-2})$. For derivatives up to order D the Taylor remainder and its scaled derivatives cost $O_D(R^{-1/2+o(1)}(HL)^{D+1})$ by Taylor's theorem on derivatives, and for fixed $j'>D$ the direct scaled bound is $R^{D+1/2+o(1)}(HL/R)^{j'}$. Both save a power uniformly in the indicated sense.

Thus $0<E(z)<1$ throughout. The integer polynomial P is fixed by $(w,h)$ alone: its constant coefficient is the ceiling at w, and the positive coefficients are nearest integers to $h^i\alpha_i(w)$. For the latter assertion translating the i-th error uses $\sum_{l\ge i}\binom{l}{i}c_l(-j)^{l-i}$ plus a Taylor error $R^{-1/2+o(1)}(HL)^{D+1}L^{-i}$, which also shows that $(w,h)$ is outer-marked (shrink $\tau$ if necessary). Thus the identity of the new phase does not depend on the choice of target j.

For a fixed resulting pair consider the new **smooth** phase
$$ X_*(z)=X(w+hz)^{3/2} E(z)^{-1/2}
          \frac{1+E(z)/X(w+hz)}{\sqrt{2+E(z)/X(w+hz)}} . \tag{6}$$
At every designated target j this is precisely the next coordinate. In fact P is the ceiling throughout the integer segment. The function $X(w+hz)/X(t)$ equals 1 up to a power-saving error, also in each fixed scaled derivative, by the low derivative bounds and $HL\ll R^{1/2}$. Thus $X_*/X(t)^{3/2}$ is $2^{-1/2}(\theta+\xi(v-j/L))^{-1/2}$ up to a power-saving error in each fixed scaled derivative. In taking derivatives the factors $\mu^{-1}$ cost only $M^{o(1)}$. Every derivative of this model has magnitude between $M^{-o(1)}$ and $M^{o(1)}$, since the slope has size at least 1. Changing the scale L to $L_*$ costs another subpower. This gives (3) for $X_*$ with both exponents $3p/2$ and $j_0=1$ on the new interval, whose length is still a fixed positive power up to subpowers.

Each retained target has $\gg HV L_*$ triples. They inject into $(w,h,j)$. Since there are $O(RHV)$ possible pairs, a pair has a dense subset of j with the proposed termination length reduced by one. Iterating proves the principle, since a final dense set of immediate terminations has already been ruled out.


## 4. A quadratic irrational polynomial part in many variables

We also need the same conclusion for a box with side lengths $T_i M^{-o(1)}$ as in §2, and a positive phase
$$
 X=\sqrt c\,P(\mathbf t)+E(\mathbf t),\qquad
 X=M^{p+o(1)},\quad p>0 . \tag{7}
$$
Here $c>0$ is a nonsquare rational of height $M^{o(1)}$ at every specialization, P is a nonconstant rational polynomial of fixed degree and coefficient heights $M^{o(1)}$, and E and all its fixed scaled derivatives are $O(M^{o(1)})$. Assume also the scaled derivatives of X are $\le M^{p+o(1)}$, as will hold below. Nonsquareness need not occur in a common quadratic field.

### Elementary multidimensional differencing

For $p'\ne0$ rational of subpower height, the inequality
$$
 \|j p'\sqrt c\|\ge M^{-o(1)}/|j|,\qquad 0\ne j\in\mathbb Z,
$$
follows by rationalizing at the nearest integer and using the denominator of $p'^2 c$. More generally a rational combination of the fixed subpower coefficients with integer multipliers $\le M^\theta$ is a fraction with numerator $\le M^{\theta+o(1)}$ and subpower denominator, so if nonzero the corresponding bound is $M^{-\theta-o(1)}/|j|$.

Consider the normalized exponential sum of $\sqrt c$ times a nonconstant such polynomial on any rectangular integer box whose shortest side is at least $M^{a}$, $a>0$ fixed, and suppose $\theta<a/10$. It saves a fixed power of M depending on a and the degree cap. Indeed choose a nonzero monomial of **maximum total degree**, exponent vector $\nu$. Take $\nu_i$ forward differences in coordinate i for every i, omitting one difference in a coordinate r with $\nu_r>0$. The resulting polynomial is at most linear, and the coefficient of $t_r$ comes only from that monomial, multiplied by $\prod \nu_i!$ and the product of the positive shifts. All other monomials of that same degree either die or give a coefficient in another coordinate. Use shifts $\le M^{a/(10(1+|\nu|))}$, so the resulting geometric sum in coordinate r saves a fixed power even with the shift product. Repeated van der Corput inequalities along the chosen axes prove the assertion. The argument includes the case of no differences.

In particular the offsets for X stay in $[\mu,1-\mu]$ on a dense subset for a suitable $\mu=M^{-o(1)}$. To apply the exponential bound at small power frequencies despite E, subdivide into boxes each shorter by a factor $M^\sigma$ in every axis for a fixed sufficiently small $\sigma>0$. Replacing E by a constant there costs $O(M^{-\sigma+o(1)})$ before multiplying by frequency, by its scaled derivative bounds. The shortest side is still at least $M^{\alpha/2}$, and the discrepancy argument applies as before. This excludes immediate termination on a dense subset.

### Producing the next phase

Choose an axis i on which P depends, and let $D=\deg_{t_i}P\ge1$. Work in that direction only for the shifts and the Taylor lift, taking $H=\lfloor M^\gamma\rfloor$ with $\gamma<\alpha/(1000(D+1))$. In the marks (4) we can replace derivatives of X by those of $\sqrt c\,P$: the ignored scaled contributions after multiplying by $h^l$ are $O(M^{-\alpha+\gamma+o(1)})$ or smaller. Equivalently one may keep the derivatives of X and neglect this error in the Fourier estimates.

For a nonzero mark frequency vector of size $\le M^\chi$ with $\chi\ll\gamma$, expand the mean square of its h-average over the whole box. Off the diagonal the polynomial in $\mathbf t$ before multiplication by $\sqrt c$ is
$$
 \sum_{l=1}^D l_l (h^l-\tilde h^l)\,(\partial_{t_i}^l P)/l! .
$$
If the first active index is less than D it is nonconstant by its leading degree in $t_i$. If only D occurs and the leading coefficient of P in that variable is nonconstant in the other variables, it is again nonconstant. The multidimensional estimate applies with multipliers of size at most $M^{D\gamma+\chi+o(1)}$. If instead only D occurs and the leading coefficient is constant, do **not** use the mean square in $\mathbf t$: apply the same differencing estimate directly in h to the degree-D phase with irrational leading coefficient, now with shortest length at least $M^{\gamma/2}$ and multiplier size at most $M^\chi$. The distinction prevents any false equidistribution claim for a constant derivative.

These estimates give power savings independent of sufficiently small $\chi$. Choose $\chi$ small and $L=\lfloor M^\tau\rfloor$ with $\tau$ sufficiently small as in §3. The inner and total outer estimates hold over the whole box, with V given by (4). Translate back along axis i for $1\le j\le L_*$. The Taylor estimates (5) hold since the polynomial is exact to order D on this line and the remaining scaled derivatives of E are subpower. More explicitly the error in the Taylor remainder with up to D scaled derivatives is $\ll M^{o(1)}(HL/T_i)^{D+1}$, and higher derivatives are bounded with the corresponding higher powers. This also gives the smaller per-coefficient error needed for the translated marks by dividing by $L^l$. The proof of (6) uses just the scaled upper bounds for X, already assumed. The counting argument now keeps the other axes unchanged in the label w: the number of pairs is at most a constant times the box size times $HV$. Thus a single new interval has a dense subset with one fewer step, contrary to §3. This proves the exclusion under (7).

## 5. Weighted expansion of the actual coordinate

At any stage of peeling, assume the current remainder is a rational function over K specialized at the given integer tuples and has positive values there. Write $X^2=1/R=F/G$ with polynomials over K. At points satisfying (2), the positive square root has size $M^{p+o(1)}$ for $2p=w(F)-w(G)$. If $p\le0$ the root takes only $M^{o(1)}$ integer values, so some constant root can be peeled on a dense subset. For $p>0$ we prove the dichotomy:

* either dense termination in the remaining fixed number of steps is impossible;
* or on a dense subset the **actual next integer root** equals a polynomial with rational coefficients of subpower height and bounded degree (fixed along the subsequence).

Write $F_0,G_0$ for the top weighted parts. Restrict by (2) to protect them and clear all denominators used. The leading algebraic function is
$$ Z=(F_0/G_0)^{1/2}. $$
Its formal weight is p. For large M, on the selected real cells the quotient is positive: $F/F_0$ and $G/G_0$ equal 1 up to a fixed power error. These estimates also hold after any fixed scaled derivatives of the errors by (2) and the positive gaps to all lower weights.

If Z is not a polynomial over an algebraic closure of K, some coordinate has nonzero pure derivatives of **every** positive order. Indeed if each coordinate were killed by some pure derivative, the formal Taylor expansion at any ordinary point over that algebraic closure with $F_0G_0\ne0$ would be a polynomial: all coefficients above one of the bounds vanish because partial derivatives commute. Squaring gives a polynomial square root identically, a contradiction. Each such nonzero derivative is Z times a rational function, homogeneous of the required weight after differentiating. Protect its numerator and denominator by (2) to get the lower bound. The full X differs from the chosen branch Z by $O(M^{p-b})$ with each fixed scaled derivative for some $b>0$. This follows by differentiating
$$
 X=Z\,(F/F_0)^{1/2}(G/G_0)^{-1/2}.
$$
Thus the coordinate of nonvanishing derivatives gives (3) with $\beta=p$ after fixing the other integer coordinates on a dense fiber. This excludes the first possibility of a dense terminating set. For lower bounds of all fixed derivative orders, apply §2 to the first J orders then let J tend to infinity sufficiently slowly by diagonal selection; only finitely many are needed at each fixed use.

If Z is polynomial, write $F_0/G_0=cP_0^2$ with $P_0$ a polynomial over K and $c\in K$ nonzero. Indeed polynomiality of the quotient descends by division, and normalizing the square root by its leading coefficient makes its coefficients lie in K, either by successive leading-term comparison or uniqueness of the monic root under conjugation. The square root is weighted homogeneous: if it had two different weights, its largest and smallest weighted terms would both survive squaring. We have $c>0$ at the relevant specializations. Choose the sign of $P_0$ so $Z=\sqrt c\,P_0$ there on a dense subset.

Expand the last two factors in the display above by the binomial series in $(F-F_0)/F_0,(G-G_0)/G_0$, taking a fixed truncation deep enough that the omitted terms have negative weight after multiplication by Z. This is possible since each nonzero perturbation saves a fixed positive weight. Group together equal weights before deciding nonvanishing. We get
$$ X=\sqrt c\,\sum_{b>0} P_b(\mathbf t)+E,\qquad
        (T_1\partial_{t_1})^{j_1}\cdots(T_d\partial_{t_d})^{j_d} E
          =O(M^{o(1)}) . \tag{8}$$
The sum is finite, with rational homogeneous functions $P_b$ of weight b over K, including weight p with the original $P_0$. Terms of weight zero are absorbed into E. The differentiated remainder estimates follow by the usual Taylor formula for $(1+z)^{\pm1/2}$ on $|z|<1/2$: factor the first omitted power times an analytic function with bounded fixed derivatives there. All scaled derivatives of each perturbation enjoy the same weight saving. No independence of the $\rho_i$ over the rationals was used.

If the largest weight b with $P_b$ not polynomial exists, a coordinate again has nonzero pure derivatives of every order for this rational function. Above the maximum degree of all higher polynomial components, these derivatives dominate the corresponding scaled derivatives of X by a fixed weight gap, using (2). Consequently (3) holds on the selected axis with $\beta=b$ and original amplitude p. Again use a dense fiber to exclude termination.

It remains that every positive-weight component is polynomial. They are over K as before. Their sum is nonconstant. If c is nonsquare at infinitely many specializations, pass to that subsequence and use §4. Otherwise $\sqrt c$ itself is rational of subpower height. Now $P=\sqrt c\sum P_b$ has rational coefficients of subpower height and bounded degree, and the actual ceiling differs from P by a rational number of absolute value and denominator $M^{o(1)}$: use (8) and the common coefficient denominator at an integer tuple. There are only $M^{o(1)}$ possibilities for this correction. On a dense subset it is one fixed rational for each M. Adding it to P gives the promised polynomial root, with the same height control.

## 6. Closing the finite induction

Apply the dichotomy successively to the current exact rational remainder, subtracting the inverse squares of the actual peeled polynomial outputs on the dense subset. The number of stages is fixed, so the degrees stay bounded (not necessarily by the initial D), and all coefficients retain subpower height. An initial forced bounded choice in the distinct-root convention costs just constant pigeonholing. A forced step beyond root 4 must immediately follow the preceding root: a skipped intervening root would otherwise make the usual ceiling applicable. Thus the only nonordinary opening before an eventual ordinary step indeed stays below $4+k$ in these words.

At the final subtraction a rational function $S-\sum Q_i^{-2}$ vanishes on a dense set. After clearing denominators a nonzero polynomial of fixed degree could not vanish there, by §2 or the elementary grid zero count. Therefore (1) holds identically over K and after specialization for every sufficiently large M. Each of the finitely many $Q_i$ is a nonzero polynomial since it has positive values on a dense set. This contradicts the hypothesis and proves the first theorem.


## 7. Uniform first-root application

Suppose the claimed exceptional count for fractions fails. Along a sequence of dyadic scales there are at least $N^{1-o(1)}$ different terminating starts with $A,V$ of subpower height, where $V=\operatorname{num}(A/B-n^{-2})$. Here one may bound V instead by a subpower of the next root since $n_1\le\sqrt A\,n^2+1$. By [R89-X §1](../../round89/r89-X/report.md) each start supplies a tuple of positive integers with
$$
 G=a b^2 c^3 f^4,\quad n=a b c f e,\quad
 B=A n^2-VG,\qquad (V/A)b c^2 f^3<2e. \tag{9}
$$
The factorization can also be read directly from $G=(A n^2-B,n^4)\mid n^4$, using the prime orders of G modulo four. The tuple together with $A,V$ determines the input. Fix $A,V$ and dyadic side scales for the five variables retaining $N^{1-o(1)}$ tuples. This is possible since there are only subpower many choices. The product of side scales is comparable to N. Stabilize each log-scale ratio to $\log N$ along a subsequence. Freeze variables whose limit is zero at selected values retaining $N^{1-o(1)}$ tuples. The remaining box has sides between $N^\alpha$ and $N^2$ for some fixed $\alpha>0$, and the subset is dense in that box.

In its variables the input is the fixed-degree rational function
$$ S=\frac{A}{A a^2 b^2 c^2 f^2 e^2-V a b^2 c^3 f^4} .$$
Its coefficients have subpower height. If e is active, holding the other active variables at positive real values and taking e near zero makes S negative on a nonempty open set. If e is frozen then (9) makes $b,c,f$ subpower, so a is active, and a sufficiently small **positive** a likewise gives a negative open set. In either case (1) is impossible for every specialization. The first theorem now contradicts dense termination. This proves the fraction count and hence the uniform assertion on n.

**Boundary and checks.** The positive constants here depend on k and need not be useful numerically. The proof repeatedly extracts subsequences for a *fixed* number of square-root operations. It gives neither a uniform upper bound on lengths of eventual terminations nor a single counterexample to Erdős #282. Run python3 -B audit.py for exact tests of the parametrization, the multivariate differencing coefficient, weighted expansion examples and the transfer map on an integer progression. They do not verify the asymptotic argument by sampling.

