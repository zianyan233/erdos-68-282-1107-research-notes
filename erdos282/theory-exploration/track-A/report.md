SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude  
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Track T-A · Keeping the radial equation on a coupled cubic

## 1. Verdict and calibration

**[PROVED] Tier 1.** At the old F, after removing the free $L$ factor,
the new count exponent in base $V$ is at most
$$
 \frac{33144659}{33648600}=0.9850234185\ldots,\qquad
 \delta=\frac{503941}{33648600}.
$$
As in note 03, all count exponents allow an arbitrarily small loss.
The saving is uniform along the segment and persists, with a smaller
constant, in a relative neighborhood. The mechanism is **not** a new
single Gaussian width. Keep the exact nonzero radial value of the coupled
quartic after a cubic covering. On a smooth cubic this normally gives
an integral curve of degree **12**, not 3. Three-row minors on the same
arc give small integer coordinates on that curve. The split exception
is real; it is paid for separately.

**[EXACT COMPUTATION]** Phase 3 plus just the disjunction T-A1 below:

|section|old $\sigma_3$|new maximum $r/S$|new $\sigma_3$|nodes / leaves / ties|
|---|---:|---:|---:|---:|
|$j=0$|$4541408/4782587$|$381463/7793201$|$7411738/7793201=0.95105182\ldots$|518 / 457 / 4|
|full|$5020/5397$|$659/9521$|$8862/9521=0.93078458\ldots$|90 / 80 / 1|

These are optima of an upper-bound menu, not lower bounds on words.
**[OPEN]** Tier 2, Tier 3 and the above-one full-cone problem remain open.

**[EXACT COMPUTATION]** Coordinates throughout are
$(j,w,y,k,a,b,c,u,h,z,l,r)$, the base-two scale logs for
$(J,W,V,R,D,E,K,u,H,t,L)$ and the log excess over $2^B$. Set
$B=h+l+a+b+c+z+u$, $S=j+w+y+k$. On F,
$$
 B=584334+1978537+l=2562871+l,\quad r_{\rm old}=241179,\quad
 B+r_{\rm old}=2804050+l,\quad S=4782587.
$$
At $l=0$, $B/y=0.913989051550436\ldots$ and
$r_{\rm old}/y=0.086010948449564\ldots$. At $l=841157$ the two
absolute logs $B,B+r_{\rm old}$ are $3404028,3645207$; neither
$r$ nor $S$ changes. Here $3X_1-2X_2=l-841157$.
Thus the comparison is to $2^l V$ versus $2^l V^{2562871/2804050}$,
not to $V$ throughout. A positive uniform saving suffices for Tier 1
given the old equality set and control nearby; we also re-solve globally.
Tier 2 requires **strictly more** than $241179/2804050$, not equality
or a rounded decimal test. Tier 3 requires a strictly negative maximum
of $r/S$ on the whole slice. An idealized inverse-arc oracle is not
used anywhere here.

## 2. [PROVED] The two Gaussian lifts and the shared radial variable

Use the actual splice, unit conditions and size comparisons in note 03
§§4–5. In particular $J,W,V$ are pairwise coprime and the two bases
at each modulus are units there. Write $N_G$ for Gaussian norm. Choose
$$
 N_G\alpha=W,\quad N_G\beta=V,\qquad
 Z_W=\xi\alpha^2=EtV+iHuJ,\qquad Z_V=\eta\beta^2=DtW+iHKJ.
$$
For a prime power $p^e\Vert W$, $p$ is odd (reduce modulo four);
it splits, since an inert prime dividing the norm would divide both
coordinates. Exactly one of the two primes over $p$ divides $Z_W$:
both would force rational divisibility by $p$. Its valuation is at
least $2e$. Use exponent $e$ of this oriented prime in $\alpha$.
Likewise for $\beta$. Thus $(\alpha,\bar\alpha)=(\beta,\bar\beta)=1$
up to units; the two norms are coprime. The choices are unique up to
independent units $\epsilon$, with the cofactor multiplied by
$\epsilon^{-2}$. Conjugation is not a free extra choice with fixed
imaginary signs. This argument is local at the modulus, not an
assumption that both pairs have content one. Modulus one uses a unit.
The cofactor norms are $q_W,q_V$ of (9).

Eliminating $t$ gives
$$
 D W\Re Z_W=E V\Re Z_V,\quad
 \Im Z_W=HuJ,\quad\Im Z_V=HKJ.                         \tag{A}
$$
For the unit slice $D=E=H=u=1$ these are exactly the proposed equations,
including $J$ (then set $J=1$). With positive real parts and
$(EV,DW)=1$ the cross equation recovers an integral $t$ by division;
this gcd follows from the splice and step two. Absent that hypothesis
one must impose integrality separately. Retain also
$J^2\mid(EKV)^2+(DuW)^2$, (8), minimality and greediness for words.
(A) alone does not encode them.

**Geometry.** Fix $D,E,H,u,J,K$ nonzero. On $WV\ne0$, in eight scalar
coordinates for the four Gaussian integers, (A) is a smooth rational
fivefold: choose the four coordinates of $\alpha,\beta$ and one scalar
$t$, then divide the two displayed complex numerators by the squares.
This and the inverse are regular there (complexify the two-coordinate
algebra using the norm, not complex conjugation of variables). The two
imaginary equations and one real relation are independent linear
conditions on the four cofactor coordinates. Free $K$ adds one dimension.
For fixed norms the two norm conics and the free $t$ give dimension three;
rotations and the $t$-lines explain many continuous solutions but are
not free integer parameters. Over the reals an excluded zero norm forces
a zero vector and contradicts the imaginary part. Over the complexified
algebra one isotropic factor forces $W=0$ or $V=0$: for example $W=0$,
$V\ne0$ forces $\Re Z_V=0$ and leaves a one-dimensional kernel for
multiplication by $\alpha^2$; the nonzero isotropic $\alpha$ has one
parameter. This stratum has dimension four, and the double isotropic
stratum also has dimension four (one kernel for each). Zero vectors
remain impossible. These are not additional five-dimensional components.

**[EXACT COMPUTATION]** Logs of Euclidean lengths, up to $O(1)$:

|quantity|general|F, all $l$|C|
|---|---:|---:|---:|
|$\alpha$|$w/2$|$1978537/2$|$12173/2$|
|$\beta$|$y/2$|$1402025$|$7530$|
|$\xi$|$b+z+y-w$|$2804050$|$18959$|
|$\eta$|$a+z+w-y$|$1153024$|$13185$|
|$\Im Z_W,\Im Z_V$|$h+u+j,\ h+c+j$|$0,584334$|$5149,10923$|

The real parts dominate up to constants by the root ordering. On F
$w/y=z/y=0.70559975749\ldots$, $c/y=0.20838929406\ldots$.
On C the nonzero $j$ cannot be suppressed.

**[PROVED] A polynomial warning.** For $n=54s$, $s\ge1$, take
$W=n^2+1,\ V=4n^2+1,\ K=J=1$, other coefficients one, and
$$
 t=\frac n{54}\{V^2(2+9W)-128W^2(2-V)\}.
$$
Both moduli vary, are odd and coprime ($V=4W-3$, $3\nmid W$).
Modulo $W^2$, $V^3(2+9W)\equiv-54-27W$; modulo $V^2$,
$-128W^3(2-V)\equiv-108-54V$ using $4W=3+V$.
Consequently $tV,tW$ are congruent to $-n(1+W/2),-2n(1+V/2)$
respectively, roots of $-1$ at the required squares. Here the halves
are integral after multiplication, and $54$ is invertible at both moduli.
This disproves blanket scarcity by algebraic incompatibility.
It has $W\asymp V,\ t\asymp V^{7/2}$ and is not an F obstruction
or a claimed greedy family.

## 3. [PROVED] T-A1: a cubic covering with an affine fourth-root lift

Use $X_1=h+l+a+u+j+k+w$, $X_2=k+l+b+j+h+c+y$,
$n=k+l+b+a+w+z+y$, $a_1=2(b+c+z-j-k-w)$. Put
$$
 \gamma=2(X_2-X_1),\quad \mu=2(n-X_2),\quad
 \mathcal E=w+z+y-\gamma-2j,\qquad b_*=a_1+j+k-z .
$$
In note 03's slack convention the new **single OR menu** is
$$
 \boxed{\quad 43\mu\le70\mathcal E\quad\text{or}\quad
 r\le b_*+\max\{0,\ \mathcal E/4,\ (14\mathcal E-\mu)/48,\
                         \mathcal E/3-a_1/2\}.\quad}             \tag{T-A1}
$$
The first branch is a structural guard, **not** a count. Work outside
$43\mu\le70\mathcal E+C$ for an adequate fixed constant. All estimates
below are for actual refined boxes; $\preceq$ absorbs $N^\epsilon$ for
each $\epsilon>0$. We use the proved binary-form, line, conic and singular
cubic arguments of notes 03 §2, §8 and 04 §3, not the open smooth case.

### 3.1. Push down the lifts, without freezing either modulus

Fix $A_1,R,J,D,E,K,u,H,L$ at cost $\ll 2^{B+b_*}$. Set
$C'=A_1R^2J^2,\ m=EK,\ p=Du,\ q=HuKJ$ (here $p$ is a coefficient).
The remaining variables lie on
$$
 \Phi(W,V,t)=C'W^2V^2-m^2t^2V^2-p^2t^2W^2=q^2.                \tag{B}
$$
Indeed multiplication by $K^2$ of the first norm equation and addition
of $(DutW)^2$ gives (8) with the $A_1$ constraint. Equivalently the
second norm gives $A_1(JRW)^2=(EKt)^2+u^2q_V$. In the unit case the
two coprime square divisibilities already make the numerator in (8)
divisible by $W^2V^2$; in general keep the splice. The related identity
$q_Wq_V=A_1R^2H^2J^4+(EDt^2)^2$ is note 03 (R), not a new independence
principle. On the Gaussian open set (B) cuts the dimension to four:
the positive radial value fixes the scale on each projective direction
and each nonzero norm fiber has dimension one. On the three-variable
surface the radial derivative is $4q^2\ne0$.

Split by a root at $J^2$ as in note 05 §1, cost $\preceq1$:
$W\equiv c_J V\bmod J^2$. This is the only common modulus used across
different rows. On any three rows the determinant of $(t,V,W)$ is
divisible by $J^2$. On the ten homogeneous cubic columns it is divisible
by $J^{20}$: shear $W\mapsto W-c_JV$, determinant one, and sum the ten
exponents of $W$ to get 10.

### 3.2. The two sizes of determinant on one arc

Write $T_0=2^z,V_0=2^y,W_0=2^w$, $\theta=m/\sqrt{C'}$ and
$$
 \rho=(V/t)T_0/V_0,\qquad
 v=(W/t-\theta)(T_0/W_0)2^\gamma .
$$
On the occupied span in $[1/2,2]$, $v=f(\rho)+O(2^{-\mu})$ with
uniformly bounded derivatives of $f$ through order nine. Indeed (B)
gives
$$
 W/t=\theta(1-\beta_0/\rho^2)^{-1/2}
             (1+q^2/(m^2t^2V^2))^{1/2},\qquad
 \beta_0=p^2T_0^2/(C'V_0^2).
$$
As in note 03 §8, $\theta\asymp W_0/T_0$,
$\beta_0/\rho^2\le(x_1/x_2)^2\ll2^{-\gamma}$ at points and is separated
from one throughout by monotonicity and the greedy gap. The last
perturbation inside the square root is $(x_1/N)^2\ll2^{-\gamma-\mu}$.
Each positive derivative of the first factor after removing $\theta$
contains $\beta_0$.

If $\mathcal E\le0$, use sufficiently short constant arcs: the three-row
determinant divided by $J^2$ is
$\ll 2^{\mathcal E}(\delta^3+\delta 2^{-\mu})$ on length $\delta$
by tangent subtraction. It vanishes, so the line bound suffices.
For $\mathcal E>0$, if $A_1$ is square, save $a_1/2$ in the fixed cost
and use the same three-row bound on $\delta=c_0 2^{-\mathcal E/3}$.
The guard gives $\mu>2\mathcal E/3$; all points on each arc lie in a
plane through zero. Note 03 §8 counts $\preceq1$ there: the binary
quartic with fixed nonzero value is not a pure fourth power on a plane
containing a positive point. This proves the last term of T-A1.

Otherwise take
$$
 \lambda=\max\{2\mathcal E/9,(10\mathcal E-\mu)/36\},\qquad
 \delta=c_0 2^{-\lambda},\qquad D_0=\mathcal E-3\lambda .
$$
Here $2/9\le\lambda/\mathcal E\le10/43$, $D_0>0$, and $\mu>2\lambda$.
After row division by $t^3$ and passage to $1,\rho,v$, restoring
the cubic determinant costs $\ll 2^{10\mathcal E}$ **after** the
$J^{20}$ division. Each original variable has total exponent 10.
Center $\rho$ and subtract the tangent from $v$, leaving $F(x)+e$
with $F=O(\delta^2)$ and $e\ll 2^{-\mu}$. Translation and shear have
determinant one. The six noisy monomials of total degree at most three
have errors bounded by $O(2^{-\mu}\delta^a)$ with sorted $a=0,1,1,2,2,2$:
expand powers, using $2^{-\mu}\ll\delta$ (increase the guard constant
if necessary). A smooth minor of size $b'$ is $O(\delta^{\binom{b'}2})$
by Taylor expansion and alternation, including coincidences. Thus for
$i=0,\ldots,6$ noisy columns the bounds after division are
$$
 \ll 2^{10\mathcal E-i\mu}\delta^{s_i},\qquad
 (s_i)=(45,36,29,23,19,16,14).
$$
Each $s_i\lambda+i\mu\ge10\mathcal E$: check the two endpoints
$\mu/\mathcal E=70/43,2$ of the linear piece and monotonicity thereafter.
Taking $c_0$ small makes the integer quotient zero. Maximal minors
therefore give a nonzero rational ternary cubic $G$ of polynomial height
on the arc, including in lower rank. **Using just the smooth width
$2\mathcal E/9$ would fail the one-error test at F.**

Rational factors of degree one or two are covered by notes 03–04;
if a rationally irreducible cubic splits geometrically, rational directions
lie at intersections of conjugate components and are bounded in number.
One positive scale per direction follows from (B). For an absolutely
irreducible singular cubic use note 04 §3: projection from its rational
double point gives binary cubic coordinates of content dividing a fixed
nonzero integer on primitive inputs. The degree-12 restriction cannot
be pure (the single-image contact test there gives only smooth exceptional
cubics). The binary-form lemma then applies. These steps need no uniform
elliptic-curve estimate. It remains to handle smooth $G$.

### 3.3. Why degree twelve survives; a falsified shortcut

Let $C:G=0$ be smooth and occupied. The homogeneous zero quartic
$\Phi=0$ is irreducible: on the torus invert the three coordinates,
getting a nonsingular diagonal conic, and there is no coordinate factor.
Thus $\Phi$ is nonzero as a section on $C$.

**Claim.** For nonsquare $A_1$, $\Phi/t^4$ is not a square in
$\overline{\mathbb Q}(C)$. Otherwise its square root times $t^2$ is a
rational section of $\mathcal O_C(2)$ with regular square. It has no
pole at any point by orders in the smooth local rings. Hence it is the
restriction of a quadratic form $Q$: use
$0\to\mathcal O_{\mathbb P^2}(-1)\xrightarrow{G}\mathcal O_{\mathbb P^2}(2)
\to\mathcal O_C(2)\to0$ and $H^1(\mathcal O_{\mathbb P^2}(-1))=0$.
The lift is unique since no quadratic vanishes identically on $C$.
There are only two choices, $Q,-Q$. At a rational occupied vector
$Q=\pm q\ne0$, so fixing the value $+q$ makes the lift Galois invariant.
Thus $Q$ is rational and
$$
                    \Phi-Q^2=G M
$$
for a nonzero rational linear form $M$. On the real plane $M=0$,
$\Phi$ must be nonnegative. If the plane contains the $t$-axis,
fix a nonzero $(W,V)$ on it and take $|t|$ large, impossible.
Otherwise write $t=a'W+b'V$ on the plane. Taking $W=0$ and $V=0$
in turn forces $b'=a'=0$. But on $t=0$, $Q(W,V,0)^2=C'W^2V^2$,
forcing $C'=A_1(RJ)^2$ square. This proves the claim.

**[EXACT COMPUTATION] Countertest.** The point $(t,W,V,K)=(14,5,13,1)$
has $A_1=9$, $q_V=29$. With $L'=13W-5V-t$, $Q=3WV+tL'$,
$$
 \Phi-Q^2=tG,\qquad G=-6WV L'-t(W^2+V^2+L'^2).
$$
At the point $G=0,Q=-1$. The verifier computes rank 15 for the degree-four
monomial multiples (quadratic multipliers) of the three partials, spanning
all quartics. Hence no projective common zero exists even over the
algebraic closure. This is a **smooth** split example: it falsifies an
unconditional irreducibility claim even with a genuine word. It need not
be the cubic selected by any particular covering.

**[PROVED]** Introduce a homogenizing coordinate $s$ and take
$$
                 G=0,\qquad \Phi=q^2s^4\quad\text{in }\mathbb P^3.       \tag{C}
$$
This is geometrically integral: over the fraction field of the graded
cone ring $\overline{\mathbb Q}[W,V,t]/(G)$, a pure transcendental
extension of $\overline{\mathbb Q}(C)$ by the scale $t$, $\Phi/q^2$
is still nonsquare. In a field containing $i$, $X^4-a$ for nonsquare
$a$ is irreducible: adjoining a root gives a splitting field whose
Galois group embeds in the fourth roots of unity; degree at most two
would fix the square of the root. The equation is monic in $s$, so the
ring embeds in this field extension. Its Hilbert series is
$(1-x^3)(1-x^4)/(1-x)^4$ by the two successive nonzero divisors.
In particular the dimension of polynomials of degree at most $d$ on
the affine chart $s=1$ is $H_d=12d-18$ for $d\ge4$ (homogenize,
using density of the chart). The degree is 12. This is where keeping
the nonzero right side is essential.

### 3.4. Small integer coordinates and a uniform curve bound

Every three occupied row vectors $P=(t,V,W)$ on this arc satisfy
$$
 |\det(P_1,P_2,P_3)|/J^2\ll
 2^{\mathcal E}(\delta^3+\delta 2^{-\mu})\ll 2^{D_0}.
$$
If they do not span, use the line argument. Otherwise choose three
independent occupied vectors once and replace $P$ by the three determinants
obtained by substituting it successively in these rows, **each divided
by $J^2$**. These are integers at all occupied points; the linear map
is invertible over $\mathbb Q$ and polynomial in height. No count of
possible bases is charged: one fixed map works for the entire set.
Thus the affine curve is now in a box of height $\ll 2^{D_0}$ as far
as the points being counted are concerned.

Here are details giving a bound $\preceq 2^{D_0/12}$ without a uniform
genus-one hypothesis or a generic-projection assumption. In the new
coordinates choose a monomial basis through degree $d$, extending a basis
at each degree. Its size is $b'=H_d$, and the sum of degrees is
$T_d=\sum_{i=1}^d i(H_i-H_{i-1})=6d^2+O(d)$. Integral evaluation
determinants are $\ll_d 2^{D_0 T_d}$. Group points in **original**
coordinates by the small-prime procedure of note 05 §3:

* At each point choose a prime $\ell\ll(\log(2N))^2$ avoiding $2qtJ$,
  the map denominators and a nonzero partial of $G(1,V/t,W/t)$
  in the two slope variables (here $G$ is written in row order).
  Such a partial exists by smoothness and Euler's identity. All avoided
  nonzero numerators are polynomial in height, so the prime-product
  argument of that section applies. Use both choices of partial and
  sum over primes.
* For a fixed free slope modulo $\ell^h$, the other slope has at most
  three simple lifts. The radial equation
  $t^4\Phi(1,V/t,W/t)=q^2$ in the same row order gives at most four
  simple lifts, since $2qt$ is a unit. Thus $O(\ell^h)$ classes suffice,
  not $O(\ell^{2h})$. Within one class the two dependent coordinates
  have formal power series in the change of free slope with
  $\ell$-integral coefficients: solve the cubic then the radial equation,
  dividing successively by the two unit derivatives. Truncation through
  degree $k-1$ is valid modulo $\ell^{hk}$ by uniqueness of simple
  lifting. Composing the linear map and monomials preserves integrality
  at $\ell$.
* Alternation now gives divisibility by $\ell^{h\binom{b'}2}$:
  expand to order $\binom{b'}2$, discarding repeated powers. Choose the
  least positive $h$ with $\ell^h\ge C_d2^{D_0 T_d/\binom{b'}2}$.
  All such determinants vanish for large enough $C_d$. If the class
  has fewer than $b'$ points it is already bounded; otherwise there is
  a relation not identically zero on (C), by the basis choice. It meets
  (C) in at most $12d$ geometric points by Bézout (also from the
  difference $H_m-H_{m-d}=12d$ for large $m$, since multiplication
  by a nonzero section is injective).

The ratio $T_d/\binom{b'}2$ tends to $1/12$. Take a sufficiently large
**fixed** $d$ for each desired loss, since $D_0=O(\log(2N))$.
The primes, rounding and constants cost only the allowed loss. This
proves the curve bound. No p-adic congruence at a varying $W$ or $V$
has been applied to other rows.

There are $O(2^\lambda)$ arcs, so the nonsquare cost beyond $b_*$ is
$$
 \lambda+D_0/12=\mathcal E/12+3\lambda/4
   =\max\{\mathcal E/4,(14\mathcal E-\mu)/48\}.
$$
Together with the plane and square cases this proves T-A1.

### 3.5. [EXACT COMPUTATION] Evaluation and the remaining cost

|log quantity|F|C|
|---|---:|---:|
|$\gamma,\mu$|$2819694,6745480$|$17322,34644$|
|$\mathcal E,b_*$|$3941430,-809869$|$15685,-1875$|
|$\lambda,D_0$|$8167205/9,3657085/3$|$31370/9,15685/3$|
|$\lambda+D_0/12$|$12108635/12$|$15685/4$|
|new upper $r$|$2390207/12$|$8185/4$|
|old $r$ minus this|$503941/12$|$863/4$|

Both guards are strictly inactive, and the square case is cheaper.
The entries are independent of $l$ on F. Strict slack and continuity
of the finitely many forms after normalizing by $S$ give a neighborhood
of the entire compact segment. At F even **one point per cubic arc**
would leave $b_*+\lambda=878384/9>0$; Tier 2 cannot follow just by
improving the second determinant to constant cost.

## 4. [PROVED] Harmonic audit: completing the joint CRT residue

Take $D=E=H=u=1$, keep $J$ variable at C. For this audit only,
relax the $J^2$ equation and any conditions involving the unknown $t$
other than the two square congruences. Sum over coprime $W,V$, units
$J,K$ at $WV$, and roots $r_W,s_V$ of $-1$ at their respective
squares. With $Q_0=W^2V^2$, let $\vartheta$ be the reduced fraction
$a/Q_0\bmod1$ given by
$$
 a\equiv r_W J V^{-1}\pmod{W^2},\qquad
 a\equiv s_V KJ W^{-1}\pmod{V^2}.
$$
This enforces the **same** $t$, not two short representatives. The
restriction on $K$ holds for words by the splice. $W,V$ with roots
are products of primes $1\bmod4$ (or one), not arbitrary sums of two
squares: primitive coprime opposite-parity Gaussian coordinates give
the orientations and conversely. The root multiplicities cost
$2^{o(y)}$ here. Let $d=j+w+y+c$ and $f=2(w+y)-z$.
The relaxed list size $M$ has log $d+o(y)$ at F and C: the upper bound
is the divisor estimate, the lower bound already follows by restricting
$W,V$ to primes $1\bmod4$ by the classical prime number theorem in fixed
progressions ($J,K$ are smaller than both at these scales).
This is **not** a size assertion for the $J^2$-filtered list.

For $H_0\asymp 2^f$ with a small constant, use
$$
 F_H(x)=H^{-2}\left|\sum_{n=0}^{H-1}e(nx)\right|^2
   =\sum_{|h|<H} b_h e(hx),\qquad b_h=(H-|h|)/H^2,\quad H=H_0 .
$$
Here $e(x)=\exp(2\pi i x)$. We have $\sum b_h=1$, $F_H(0)=1$,
$F_H(x)\ll\min(1,(H\|x\|)^{-2})$, and $F_H\gg1$ for
$\|x\|\le1/(4H)$. Each input admits at most one $t$ since $z<2(w+y)$
strictly, and a hit lies in that central arc. The zero-frequency term
costs $M/H$. With $S_h=\sum_i e(h\vartheta_i)$, frequency Cauchy gives
$$
 \#\ll\sum_i F_H(\vartheta_i)
 \le\left(\sum_h b_h |S_h|^2\right)^{1/2}
 =\left(M+\sum_{i\ne j'}F_H(\vartheta_i-\vartheta_{j'})\right)^{1/2}.
                                                               \tag{D}
$$
Identical fractions have only divisor multiplicity: the reduced
denominator fixes $WV$, then each split and root pair fixes $J$ mod
$W^2$ and $K$ mod $V^2$, with both intervals shorter. This alone says
nothing adequate about near collisions.

For fixed $W,V,J,r_W,s_V$, varying $K$ moves $\vartheta$ by a unit
multiple of $1/V^2$ per step (subtract the CRT systems).
The points are distinct on that grid since $c<2y$. For one center
in the block the other points cost $O((V^2/H)^2)$ in total by summing
inverse squares; $f>2y$ at both rays. For an arbitrary outside center
the block costs $O(1+(V^2/H)^2)$ by removing the closest grid point.
There are at most $2^{d-c+o(y)}$ blocks. Thus the unconditional global
off-diagonal upper exponent **before** the square root is $2d-c$.
Applying (D) separately and summing block estimates already pays
$d-c/2$ from their diagonals alone. The within-block off-diagonal
part of that triangle bound costs at most $d-c/2+2y-f$.

**[EXACT COMPUTATION]** All entries below are raw log costs on the
same rays; divide by $y=2804050,15060$ respectively for powers of $V$.

|term|formula|F|C|
|---|---|---:|---:|
|list / bandwidth|$d,f$|$5366921,7586637$|$38156,38394$|
|zero mode|$d-f$|$-2219716$|$-238$|
|global diagonal after root|$d/2$|$5366921/2$|$19078$|
|uniform-pair benchmark **only**|$d-f/2$|$3147205/2$|$18959$|
|block diagonal or global elementary bound|$d-c/2$|$5074754$|$35269$|
|within-block off-diagonal triangle bound|$d-c/2+2y-f$|$3096217$|$26995$|
|old count for comparison, $l=0$|$B+r_{\rm old}$|$2804050$|$24108$|

**[PROVED] [OBSTRUCTION]** The block-diagonal cost alone loses even
to the old envelope. For global (D) a uniform-pair estimate would put
the off-diagonal at $M^2/H$ before the root, but is not proved.
The nonnegative diagonal at F already costs $5366921/2>2562871$:
this uncentered second-moment certificate on the relaxed list cannot
prove Tier 2 even with zero off-diagonal. Removing just $h=0$ subtracts
$M^2/H=o(M)$ here. This is not a lower bound on the actual count or a
no-go theorem for other weights. The crude rational spacing
$\gg 2^{-4(w+y)}$ gives at most $O(1+2^{4(w+y)-f})$ neighbors at
resolution $1/H$ per point, worse than the list bound on both rays.
A completion that discards the two separate square conditions loses
this way. Prime-modulus equidistribution does not supply a short-scale
correlation estimate with the CRT inverses and shared $J,K$.

**[CANDIDATE]** For an independent Tier 1 test one could seek
$\sum_{i\ne j'} F_H(\vartheta_i-\vartheta_{j'})\preceq
2^{(2-\epsilon_0)y}$ with fixed $\epsilon_0>0$ near F.
The diagonal fits. A cluster of $\gg 2^y$ distinct entries inside an
interval of length $1/(4H)$ would falsify it. This concerns **all**
centers, not only successful hits near zero. No such estimate is used
in T-A1. At C the analogous target to beat Phase 3 is strictly below
$2(24108)$ in raw energy log; the elementary bound is $70538$.

## 5. [EXACT COMPUTATION] Finite tests and reproducibility

From the repository root run:

~~~sh
python3 -B theory-exploration/track-A/verify_track_a.py
~~~

The verifier uses the standard library and the three authorized project
LP modules only, suppresses bytecode writes, and uses assertions and
rational arithmetic. It needs neither a solver installation nor network
access. These are integral hits, not counts of real points (the latter
form a continuum). For $X=2^i$, $X\le V<2X$ define
$e_W=\lfloor1978537i/2804050\rfloor$ and
$e_K=\lfloor584334i/2804050\rfloor$. For padding $a'$ use
$[2^{e-a'},2^{e+1+a'})$ independently for $W,t$ with $e=e_W$
and $K$ with $e=e_K$, cutting off $W,t<2$ and $K<1$. Require
odd coprime $W,V$, the two congruences and $(K,tWV)=1$.
The scanner enumerates the oriented primitive first-quadrant pairs
$A,B'$ for each modulus $m$. For $F'=A^2-B'^2,G'=2AB'$ the root
is $F'/G'\bmod m^2$, since $\Im((x+i)\overline{(A+iB')^2})=F'-xG'$.
Here $G'$ is a unit. Every root occurs once by the orientation proof.
Enumerate the whole progression $x=tW\equiv s_V K\bmod V^2$ in
the product range, with $(x,K)=1$, then odd divisor splits satisfying
the box and $(t,W)=1$. Test $W^2$ last. Each hit is lifted back in
both Gaussian rings, and (B) and $q_Wq_V=t^4+A_1$ are checked.
A separate brute loop checks equality of the hit sets through $i=6$;
root tables are checked by enumeration through modulus 85.

|padding|inclusive $i$|products|splits|coupled|greedy words|
|---:|---|---:|---:|---:|---:|
|0|3–16|280|26|0|0|
|1|3–12|932|215|1|1|
|2|3–8|1140|357|3|2|

Rows overlap; do not add them. At padding two the complete list is:

|$i$|$(t,W,V,K)$|$(A_1,q_V)$|word?|$X^{2562871/2804050}$ (rounded) / $X$|
|---:|---|---|---|---|
|3|$(14,5,13,1)$|$(9,29)$|yes|6.69 / 8|
|4|$(24,13,17,7)$|$(169,337)$|yes|12.61 / 16|
|5|$(12,5,61,11)$|$(697,1)$|no|23.75 / 32|

The first is also the sole padding-one hit. Every other tested bin
has count zero, including the narrow $X=65536$ bin against reference
sizes about $25247$ and $65536$. Comparisons are to the **single-scale**
powers, not predictions with fitted constants for padded boxes.
For words the verifier checks $W<KV<tWV$, both strict greedy tests
and minimality at $(M_1,M_2)=(Kt,tWK)$ via note 03 §1. In particular
the third hit fails the second greedy test. The polynomial family is
checked for $s=1,\ldots,32$. These tests falsify both a universal
zero-hit assertion and the converse from local congruences to words;
they do not estimate an asymptotic exponent.

## 6. [PROVED] Scope of the comparison

* The local arguments from notes 03–05 are used with their stated
  hypotheses. In particular note 04 §3 supplies the singular cubic
  analysis but leaves the smooth case open; here the radial equation
  and small minors, not an integral-point theorem uniform in elliptic
  coefficients, deal with that case.
* D. R. Heath-Brown, [Square-free values of $n^2+1$](https://arxiv.org/abs/1010.6217),
  is a methodological comparison for the one-square Gaussian determinant.
  The general affine dimension/degree idea is in the spirit of the
  [Bombieri–Pila bound discussed by Pila](https://people.maths.ox.ac.uk/pila/alcurves.pdf).
  We prove the special space-curve bound above rather than assuming
  a plane projection preserves degree or citing a surface estimate.
* The elementary geometric inputs for the quadratic lift are the
  [smooth local ring/DVR criterion](https://stacks.math.columbia.edu/tag/00PD)
  and [projective-space cohomology, Lemma 30.8.1](https://stacks.math.columbia.edu/tag/01XS).
* Duke, Friedlander and Iwaniec,
  [Equidistribution of roots of a quadratic congruence to prime moduli](https://annals.math.princeton.edu/1995/141-2/p08),
  treat prime moduli, not the varying square-product family in (D).
  No spectral, Kloosterman or independent-root cancellation is assumed.

## 7. [EXACT COMPUTATION] Global checks and stop-loss

The verifier appends the four count alternatives and the guard to the
unchanged final Phase 3 menu. It checks these feasible witnesses in the
coordinate order of §1:

* $j=0$: $(0,3208251,4584950,0,0,0,995236,0,0,3208251,1535619,381463)$.
* Full: $(22610,53740,66465,0,0,0,25450,0,0,71533,0,9885)$.
* A separate $j=0,\ k>0$ survivor:
  $(0,13,19,1,0,0,4,0,0,14,0,1)$, giving $r/S=1/33$.

For the upper certificates, normalize by $S$ using the shifted simplex
of note 05 §6. At each node the exact dual satisfies
$\sum d_i L_i+vS-r=\text{nonnegative coordinate surplus}$,
$d_i\ge0$, with zero surplus on the free $r$. If $v$ exceeds the
witness value split a violated menu over **all** alternatives.
Otherwise the node is certified. No axis apart from $j$ on the slice
is set to zero. In particular the $R$ fibers and the guard are retained.
This proves the table in §1, not uniqueness of the new equality sets.
As in note 05 §8, finite dual multipliers absorb fixed errors and
arbitrarily small count losses, including at $S=0$. Summing polynomially
many log boxes gives the full count
$\#\mathcal T_3\ll_\epsilon N^{1+\epsilon}U_1U_2/(V_1V_2)^{8862/9521}$
in the conventions of note 03, and the stated stronger exponent on
the $j=0$ slice.

**[OPEN]** To cross Tier 2 with the same paid parameters at F requires
a total residual cost **below 809869**, versus $12108635/12$ now.
Even the first arc cost alone exceeds the budget. A next test must save
in the number of occupied arcs or the fixed-parameter sum, not just
the degree-12 point count. Tier 3 additionally needs bounds excluding
the shifted and positive-$k$ witnesses and a fresh negative global
certificate. At C the new excess is still $8185/4$; the new full
witness is different again. None of these surviving LP points proves
an integer obstruction, and no above-one or long-orbit conclusion follows.

