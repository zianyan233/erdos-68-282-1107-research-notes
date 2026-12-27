# 05 · Two determinants on the same arc

SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude  
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

**[PROVED]** In the conventions of [03](03-double-transfer-bound.md),
\[
 \boxed{\#\mathcal T_3\ll_\epsilon
 N^{1+\epsilon} U_1 U_2/(V_1V_2)^{5020/5397}}.
\]
For $M_1\asymp M$, $M_1\le N^\theta$, the count is also
$\ll_{\theta,\epsilon} M N^{-\eta+\epsilon}$ for every fixed
$\theta<1245913/3641466$. One can take $\eta=2/353$ at $1/3$ and
$\eta=7/14120$ at $41/120$. For a cumulative cutoff replace $M$ by
$N^\theta$, not by an unspecified individual denominator.

**[EXACT COMPUTATION]** The exponents and threshold are sharp for the
**finite menu in the accompanying script**. The lattice rows alone give
$148/161$. A projective rectangular determinant and a second, linear
determinant in small residue classes give $5020/5397$. The same second
step improves the Gaussian estimate without a uniform genus-one theorem.

**[OPEN]** There is no matching count, no claim of optimality among all
possible choices of auxiliary degrees or slopes, and no disproof. The gate
is closed. No error in the Phase 1 or 2 bounds used here was found. The
ambient primitivity assertion in the Phase 3 proposal is false (§2).

## 1. [PROVED] Setup and the conic refinement

Section labels apply throughout unless overridden. We incorporate the
proofs of [03](03-double-transfer-bound.md) and [04](04-phase2-breakthrough.md),
including 03 §2 (unit roots, primitive spacing, divisors, binary forms),
03 §§4–5 (splice, logarithmic convention), 04 §§3–4 (conic intersections,
Gaussian charts and pure cubes). No external counting result is used.

The coordinates $(j,w,y,k,a,b,c,u,h,z,l,r)$ are lower-endpoint binary
logs of $(J,W,V,R,D,E,K,u,H,t,L)$ followed by the free log count relative
to $2^B$, with
\[
 B=h+l+a+b+c+z+u,\quad S=j+w+y+k,\quad
 X_1=h+l+a+u+j+k+w,\quad X_2=k+l+b+j+h+c+y,\quad
 n=k+l+b+a+w+z+y.
\]
Thus $2^n\asymp N$, $2^B\asymp M_1$, $a_1=2(b+c+z-j-k-w)$.
The integer $u$ is distinguished from its log by context. We count
increasing terminal triples, not prefixes. All factors, including ones
with log zero, are retained. As in 03, $\preceq$ admits $C_\epsilon
N^\epsilon$ for every positive $\epsilon$. Log-count rows have this slack;
structural rows have $O(1)$ slack. A maximum is an OR, not an AND.

We use the three divisibilities (9):
\[
 J^2\mid(EKV)^2+(DuW)^2,\qquad
 W^2\mid(EtV)^2+(HuJ)^2,\qquad V^2\mid(DtW)^2+(HKJ)^2 .
\]
Each pair of bases consists of units at its own modulus; $J,W,V$ are
pairwise coprime; $(K,W)=(t,J)=1$ by the splice and $(e_1,v_1)=1$.
After all other factors are chosen, (8) recovers $R$ at divisor cost
and then $A_1$. The original conditions on words are never replaced by
a claimed converse to (9).

**`conic_wtv_modJ`.** Fix $A_1,R,J,K,D,E,u,H,L$ as in 04 §3. Split by
a root of $-1\bmod J^2$, at cost $\preceq1$, so $W\equiv c_J V\bmod J^2$
with $c_J$ fixed. In $[t^2,tW,W^2,tV,WV,V^2]$ first replace column 3
by $C_3-2c_J C_5+c_J^2 C_6$, then 2 by $C_2-c_J C_4$ and 5 by
$C_5-c_J C_6$. Each operation has determinant one. The factors are
$J^4,J^2,J^2$ respectively. Thus $J^8\mid D_6$ before estimation.
For $\gamma=2(X_2-X_1)$, $\mu=2(n-X_2)$, put
\[
 \lambda=4(w+z+y-\gamma-2j)/15,\qquad b_*=a_1+j+k-z .
\]
When $2^{-\mu}\le\delta$, the absolute determinant bound of 04 §3 divided by $J^8$ is
\[
 \ll 2^{15\lambda}(\delta^{15}+\delta^{10}2^{-\mu}
                 +\delta^7 2^{-2\mu}+\delta^5 2^{-3\mu}).
\]
Take $\delta=c_0 2^{-\max(0,\lambda)}$. For $\lambda>0$ work outside
$\mu\le5\lambda+C$, with $C\ge\log_2(1/c_0)$, so $2^{-\mu}\le\delta$.
All four terms are small with fixed sufficiently small $c_0$.
For $\lambda\le0$ there is no need to assume $\mu$ is large: on the
fixed-size arcs use the same expansion, with the squared-noise term
bounded directly. Indeed after the tangent shear the three noisy
columns have errors $O(1),O(\delta),O(1)$ since $\mu\ge-O(1)$.
Even using just bounded errors leaves at least three smooth columns,
hence a factor $\delta^3$ by Taylor expansion. This makes the normalized
determinant strictly less than one also at $\lambda=0$. The rank is
at most five. The polynomial-height quadratic relation and the count
$\preceq1$ per arc are exactly those proved in 04 §3, including lines,
nodes and the exclusion of a pure octic. The cost of fixed factors is
$2^{B+b_*}$. The valid disjunction is
\[
 \boxed{r\le b_*+\lambda\quad\text{or}\quad r\le b_*
                         \quad\text{or}\quad\mu\le5\lambda.}       \tag{22}
\]
Only the last branch is structural. It carries the fixed boundary guard.

## 2. [PROVED] The two lattice rows; why large gcds cost nothing here

Use the following local notation **only for a fiber**. Pay
$M,V,D,E,u,H,L$ and write $P,Q,T$ for the three remaining variables
other than $R,A_1$. Here $P,Q$ are integers, not old log forms.
The table gives the two bases of the first sum and of the last sum;
the middle sum is always the $V$ sum from (9).

|tag|$M$|$(P,Q,T)$|first, modulo $M^2$|last, modulo $Q^2$|$(m,X,Y,Z)$ logs of $(M,P,Q,T)$|
|---|---|---|---|---|---|
|JV|$J$|$K,W,t$|$EPV,DuQ$|$EVT,HuM$|$j,c,w,z$|
|WV|$W$|$t,J,K$|$EPV,HuQ$|$EVT,DuM$|$w,z,j,c$|

Splitting by roots at $M,V$ yields
\[
 Q\equiv c_1P\bmod M^2,\qquad QT\equiv c_2P\bmod V^2,\qquad
 Q^2\mid (EVT)^2+F^2,                                             \tag{23}
\]
where $F=HuJ,DuW$ respectively. For example $c_2=i_V HJ/D$ or
$i_V DW/H$ in the two rows. Each coefficient is a unit at the indicated
modulus; $Q$ is a unit at $V$. We used neither $(E,V)=1$ nor $(u,V)=1$.
The primitive pair $(P,Q)$ has at most $O(1+2^{Z-2y})$ possible $T$'s.
Put
\[
 D_*=X+Y-2m,\quad o=m+y-X-Z,\quad f=\max(0,Z-2y),\qquad
 \alpha_d=\frac{2dy-(d+1)Z}{d(d+1)} .
\]
The external cost is $2^{B+o}$. The rows `L_JVd`, `L_WVd` are
\[
 \boxed{r\le o+f+\max(0,D_*/2,D_*-\alpha_d,D_*-Y).}              \tag{24}
\]
We include $1\le d\le6$. In particular the last entry does not presume
that a horizontal direction is absent.

### Reduction and the false primitivity shortcut

The lattice has basis $(1,c_1),(0,M^2)$ and index $M^2$. Divide the
coordinates by $2^X,2^Y$ and use Euclidean length, equivalent up to an
absolute constant to box length. Swap the shorter vector first and
subtract a nearest-integer multiple from the second until
$|\langle v_1,v_2\rangle|\le |v_1|^2/2$, $|v_1|\le|v_2|$.
A nontrivial strict reduction decreases squared length in a discrete
set (do not reduce ties). The angle has sine at least $\sqrt3/2$.
For $b v_1+a v_2$, $|a|\ge2$ already gives length at least
$\sqrt3|v_2|$ by projection; for $|a|=1$ the nearest multiple condition
gives at least $|v_2|$. This proves the successive minima assertion.
Write $\lambda_i=|v_i|$; $\lambda_1\lambda_2\asymp 2^{-D_*}$. All
unscaled basis entries are polynomially bounded: the initial basis is,
and the reductions do not increase the maximum scaled length.

In unscaled coordinates put $v_i=(P_i,Q_i)$, $\Delta=P_1Q_2-P_2Q_1
=\pm M^2$. A basis vector satisfies
$\gcd(P_1,(Q_1-c_1P_1)/M^2)=1$, **not** necessarily
$\gcd(P_1,Q_1)=1$. For $M=25,c_1=126$ a shortest vector in the
equal-scale metric is $(5,5)$: $Q-P$ is a multiple of 125, and on the
diagonal $5\mid P$. Together with $(1,126)$ it has determinant 625.
Dividing the first vector by 5 loses the congruence. This slope is of
the required local form: take $V=13,Du=1$ and $E\equiv126/(13i_M)$
at $625$, where $i_M^2=-1$. This is a lattice counterexample, not a
claim of realization by a word. Ambient content always divides $M^2$
by the determinant. Only actual points need ambient primitivity.

If $a=0$, primitivity of the point forces $b=\pm1$ (possibly neither).
Otherwise the projections give $1\le |a|\le A\ll1/\lambda_2$,
$|b|\le B'\ll1/\lambda_1$ with bounds chosen $1\le A\le B'$ and
$AB'\ll 2^{D_*}$. In particular $A\ll2^{D_*/2}$ and the case is empty
for $D_*<-O(1)$.

### Determinant along the short vector

Fix $a\ne0$, shift $b=b_0+x$, set $U=Q_1$, $A_0=aQ_2+b_0Q_1$,
$B_0=c_2(aP_2+b_0P_1)$, and $G=(Ux+A_0)T-c_2P_1x-B_0$. Use
$1,x,\ldots,x^d,T,xT,\ldots,x^dT$ including **both** top powers.
For $p^{2e}\Vert V^2$ and $p\nmid U$, replace $x^{i+1}T$ by $x^iG$
in descending order $d-1,\ldots,0$; the determinant is multiplied by
$U^d$, a local unit. For $p\mid U$ we have $p\nmid A_0$ at any
occupied fiber. Replace $x^iT$ in ascending order $0,\ldots,d-1$,
multiplying by $A_0^d$. The $x^d$ column is needed for $i=d-1$.
Thus $V^{2d}$ divides the determinant, also for composite $V$ and at two.
Its absolute value for $|x|\le H_*$ is
$\ll_d H_*^{d(d+1)}2^{(d+1)Z}$. With $H_*=c_d2^{\alpha_d}$, small
$c_d$, the maximal determinants vanish. If this width is below one,
use singletons. Otherwise maximal minors supply a nonzero polynomial-height
relation $A(x)+T B'(x)=0$, both degrees at most $d$; in smaller rank take
independent columns and one extra column.

If $B'=0$ only boundedly many $x$ occur. Remove common factors, charging
their boundedly many roots separately. For a nonconstant reduced
denominator the integral values of that denominator divide a fixed
nonzero integer by the Sylvester adjugate identity for the coprime pair
after clearing denominators. Signed divisors followed by bounded-degree
root counting give $\preceq1$ abscissae. All heights are polynomial
because there are only boundedly many fixed-degree rational divisions
and determinants. At each exceptional abscissa retain the floor $2^f$.

### Polynomial exception: exact sign, then a different divisor

If $T$ is a polynomial of degree at most $d$, its determinant with
$1,\ldots,x^d$ on $d+2$ abscissae is zero. Multiply rows by $Ux_i+A_0$
and reduce the last column by (23). For ordered rows let
$\mathcal V=\prod_{i<j}(x_j-x_i)$. The resulting polynomial evaluation
determinant, with last column $c_2P_1x+B_0$, is **exactly**
\[
 (-1)^d U^d(c_2P_1 A_0-B_0U)\mathcal V
       =(-1)^d U^d c_2 a\Delta\mathcal V.                         \tag{25}
\]
In the coefficient matrix in increasing powers the first $d+1$ columns
are bidiagonal. The two last-column terms are
$(-1)^{d+1}B_0U^{d+1}$ and $(-1)^dc_2P_1 A_0 U^d$.
This calculation does not invert $U$ and remains valid when $p\mid U$,
even $U=0$. It proves divisibility by $V^2$, **not** cancellation of
$U^d$ at such primes.

For comparison the Vandermonde-only width would involve
$(V^2/(g_a g'))^\nu$, $\nu=2/((d+1)(d+2))$,
$g_a=(a,V^2)$, $g'=(U^d,V^2/g_a)$. Bounding $g'$ by $(U^d,V^2)$,
the weighted sum over $0<|a|\le A$ costs at most
$2A\sum_{g\mid V^2}g^{\nu-1}\preceq A$: the unit stratum gives the
largest individual upper bound, not necessarily the most actual points.
For $g_0=(U,V)$ and first base coefficient $C=Du$ or $Hu$,
$(g_0,M)=1$ and
\[
 M^2\mid (EP_1(V/g_0))^2+(C(U/g_0))^2.
\]
This follows by cancelling $g_0^2$ in the first sum, not by assuming
$P_1$ primitive. It does not bound $g'$ by a constant.

Instead use the **last sum** of (23). Write $T=P_0(x)/q$ with nonzero
integer $q$ and integral $P_0$ of polynomial height. If $U\ne0$, then
$Q=Ux+A_0$ divides the fixed integer
\[
 (EV\,U^d P_0(-A_0/U))^2+(qF U^d)^2>0.                            \tag{26}
\]
Indeed multiply the last sum by $q^2 U^{2d}$ and reduce using
$Ux\equiv-A_0\bmod Q$. Each divisor fixes $x$. This argument works even if $V=1$ or $Q=1$; the integer in (26) has polynomial height. It is uniform on
**every** stratum $g_0>G_0$ as well as its complement; no distribution,
$J^2/V$ floor deletion, or Vandermonde cap is needed.

There are $\ll A+AB'2^{-\alpha_d}$ intervals, valid also with
singletons. If $U=0$ the horizontal vector is $(\pm M^2,0)$ by lattice
primitivity. Interchange the direction and the fixed index: fix $b$
and vary $a$ along $v_2$, whose second entry is nonzero. The preceding
determinant and (26) do not require a nonzero fixed index. This costs
$\ll B'+AB'2^{-\alpha_d}$ with $B'\ll 2^{X-2m}=2^{D_*-Y}$.
Together with the radial case and $2^f$ this proves (24) for both tags.

For JV, the sign of $\alpha_{d+1}-\alpha_d$ is the sign of
$(d+2)Z-2dy$. Thus $d=3$ is optimal for the linear width on the
old, intermediate and final full rays. Increasing $d$ alone cannot
improve those active widths.

## 3. [PROVED] A second determinant on an auxiliary curve

Here is the common local argument. Work with bounded-degree relations of
polynomial height in two rational coordinates $s,v$ of polynomial height.
Separate any factors depending only on $s$: they have boundedly many
$s$-values. If a relation is constant nonzero there are no points. The remaining factors may be taken irreducible over
$\mathbb Q$ without multiplicity. Their integral primitive coefficients
are polynomially bounded: for products of integer polynomials content
multiplies by reduction modulo each prime. Substitute $(s,v)=(x,x^b)$
with $b$ greater than the original $s$-degree, so coefficients of each
factor are preserved individually. Every univariate factor has leading
coefficient dividing the original one and roots bounded by one plus the
maximum coefficient ratio by the geometric series test. Elementary
symmetric sums give the assertion. This also works after clearing
rational chart denominators.

For a remaining factor $H$, the polynomial $H_v$ is not identically
zero and is coprime to $H$ over $\mathbb Q(s)$ by primitivity and
characteristic zero. Their Sylvester determinant is a nonzero polynomial
in $s$ of bounded degree, so remove also the boundedly many $s$ where
$H=H_v=0$. This handles singularities and projection ramification,
without needing geometric irreducibility.

For any other point choose a prime $p\ll(\log(2N))^2$ avoiding the
coordinate denominators, the nonzero numerator of $H_v$ and any fixed
additional nonzero polynomial-size factors specified below. Here is an
elementary justification. Each $\binom{b}{i}$ divides
$\operatorname{lcm}(1,\ldots,b)$: in the factorial valuation formula
each prime power contributes zero or one. The largest binomial is at
least $2^b/(b+1)$. Higher prime powers in the lcm contribute a factor
at most $b^{\sqrt b}$. Thus the product of primes up to $b$ exceeds
any specified polynomial in $N$ for $b=C(\log(2N))^2$ with large fixed
$C$. Sum over all these primes, not one large prime presumed good for
every point.

For a required log precision $\xi\ge0$, take the least positive $h$
with $p^h\ge C_0 2^\xi$. Over all primes there are $\preceq 2^\xi$
classes of pairs modulo $p^h$ with $H=0,\ H_v$ a unit: for each
$s\bmod p^h$, the nonzero specialized polynomial modulo $p$ has at
most $\deg_v H$ simple roots (an identically zero specialization has
no simple root), and each lifts uniquely by the next linear digit.
Rationals with unit denominators reduce in the usual way.

Within a class, every $b$-row square evaluation determinant of integral
polynomials in $s,v$ gains $p^{h\binom b2}$, also after clearing row
denominators prime to $p$. To see this, center at a representative point.
Solve $H(s_0+x,v_0+u(x))=0$ in formal powers of $x$ with constant term
of $u$ zero, successively dividing by the unit $H_v(s_0,v_0)$.
The coefficients have denominators prime to $p$. Truncating before degree
$k$ gives a solution modulo $p^{hk}$ for $p^h\mid x$, and uniqueness of
simple lifting identifies it with the actual $v$ there. Expand each column
to order $\binom b2$ this way. Repeated powers in a determinant vanish;
the sum of distinct nonnegative orders is at least $\binom b2$. This
proves the claim, including repeated coordinate values. We will only
apply it to a **second** determinant, not treat membership in a curve
as a count.

## 4. [PROVED] Projective inverse determinants

Return to (23). Instead of fixing a lattice coordinate use the slope
$s=P/Q$ directly. Distinct slopes correspond to distinct primitive pairs.
Take arcs in the normalized slope $s2^{Y-X}$ of length at most
$\delta\le1$. For integers $d,e\ge1$ use the rectangle of columns
\[
     P^i Q^{d-i}T^j,\quad 0\le i\le d,\quad 0\le j\le e .
\]
Let $b_0=(d+1)(e+1)$, $I=b_0d/2$, $I'=b_0e/2$ and
$U_*=\sum_{i,j}\min(i,j)$. For any $b_0$ points:
* The shear $P\mapsto P-c_1^{-1}Q$ (an integer lift modulo $M^2$)
  gives divisibility by $M^{2I}$ via triangular column operations.
* Replace each column by
  $P^i Q^{d-i-v}T^{j-v}(QT-c_2P)^v$, $v=\min(d-i,j)$, all at once.
  The change is triangular with diagonal one by $T$-degree, and
  $\sum v=U_*$. Thus $V^{2U_*}$ divides the original determinant.
  These two proofs combine by coprimality, not by imposing both shears
  on the same matrix.
* After extracting $Q^d$ in each row and translating $s$ to the start
  of the arc, the absolute value is
  $\ll_{d,e}2^{I(X+Y)+I'Z}\delta^I$. The translation is triangular
  in each block; the sum of the powers of the centered $s$ is $I$.

For the **affine** rectangle $x^iT^j$ of §2 the same total $U_*$
works locally. With $U$ a unit use
$x^{i-v}T^{j-v}G^v$, $v=\min(i,j)$, triangular by $T$-degree
then increasing $x$-degree. When $p\mid U$ use $x^i T^{j-v}G^v$,
$v=\min(d-i,j)$, reversing the $x$ order within each degree; diagonal
entries are $A_0^v$. Thus the individual assignment $\min(i,j)$ to
the original labels is not needed at bad primes: it is reversed.
In both proofs it is the **changed** columns, not the raw monomials,
that are divisible.

### What a linear relation costs

Suppose the arc additionally has one residue class as in §3 with
$p\nmid MVQ$ and $P/Q$ fixed modulo $p^h$, or no class (write $p^h=1$).
If a nonzero relation of bidegree at most $(d,1)$ in $(s,T)$ holds,
the count on this arc and class is
\[
             \preceq 2^f\big(1+2^{X-2m}\delta/p^h\big).            \tag{27}
\]
Remove common factors in $\mathbb Q[s]$, paying $2^f$ per exceptional
slope. The zero-coefficient cases are immediate if only boundedly many
slopes remain. Otherwise homogenize the coprime numerator and denominator
to the **same** degree, their maximum. They have no common projective
zero, including at infinity. The reduced homogeneous denominator evaluated
at $(P,Q)$ divides a fixed nonzero integer: it divides the numerator, and
Bézout identities on the two charts, homogenized, give fixed nonzero
multiples of powers of $P$ and $Q$ in their ideal. Primitivity lets us
use the product of the constants. The constant-degree-zero case fixes $T$.

For a denominator with at least two distinct projective roots the binary
form lemma of 03 §2 gives $\preceq1$ pairs per nonzero divisor. For a
single root it is proportional to $(aP+bQ)^k$ with rational integralized
linear form (compare adjacent coefficients, exchanging coordinates if
necessary). There are divisor-many possible nonzero values of $aP+bQ$.
If $a\ne0$ then on each such line $T$ is a rational polynomial in $Q$.
Clearing its fixed denominator in the last sum of (23) and evaluating at
$Q=0$ gives a fixed positive integer divisible by $Q$, just as in (26).
Then $P$ is fixed. If $a=0$ we instead have a fixed $Q$. A constant
$T$ also gives divisor-many $Q$'s by that sum. For fixed $Q$, $P$ has
range $O(2^X\delta)$ and one residue modulo $M^2 p^h$ by the two slope
conditions. This proves (27), including the exceptional line parallel
to the $P$-axis. All rational rescalings here have polynomial height.

In particular for $e=1$, put $\delta=c_d2^{-\max(0,D_*-\alpha_d)}$.
The determinant vanishes by the three estimates above and small $c_d$,
and (27) with modulus one gives the stronger linear `Slope` rows
\[
             r\le o+f+\max(0,D_*-Y,D_*-\alpha_d).                 \tag{28}
\]
We use the same six degrees as in (24).

### Wide covering followed by a narrow relation

For $e\le d$,
$U_*=\sum_{k=1}^e(d+1-k)(e+1-k)=e(e+1)(3d-e+1)/6$.
The first determinant therefore permits a width parameter
\[
 L_{d,e}=(2yU_*-I'Z)/I
       =\frac{2ye(3d-e+1)}{3d(d+1)}-\frac ed Z .
\]
Fix $\kappa=7/10$ and take $e/d=\kappa$ with $d$ a sufficiently
large **fixed** multiple of ten. The limit is
\[
       L=\kappa(2y-Z)-\tfrac23\kappa^2 y .
\]
We may use $L$ with an arbitrarily small log-count loss: the difference
is $O(y/d)$, $y=O(\log(2N))$, and the maxima below are Lipschitz.
Equivalently the continuous maximum for $0\le\kappa\le1$ is at
$3(2y-Z)/(4y)$ clipped to that interval when $y>0$. This explains
the choice near the final ray; no nonlinear maximization is silently
put into the linear program.

Take $\delta=c\,2^{-a_0}$, $a_0=\max(0,D_*-L_{d,e})$. On each arc
there is a nonzero relation of bounded bidegree and polynomial height.
Do **not** assume that it is rationally parametrizable. Apply §3 with
coordinates $(s,T)$, avoiding primes dividing $MVQ$. The exceptional
slopes cost $\preceq2^f$ per arc. For the remaining classes use the
second rectangular determinant of bidegree $(d',1)$, $d'=2$ or $3$.
Its excess log after the first two moduli is at most
\[
 d'(d'+1)(D_*-a_0-\alpha_{d'})+O_{d'}(1).
\]
The third divisor supplies $\binom{2d'+2}{2}h\log_2 p$ independently.
Thus with $\rho=d'/(2d'+1)$ it suffices in §3 to take
$\xi=\max(0,\rho(D_*-a_0-\alpha_{d'}))$, increasing $C_0$ to make
the comparison strict. This produces a linear-in-$T$ relation **on
each class**. Apply (27); summing over classes and arcs costs
$\preceq 2^f(2^{a_0+\xi}+2^{D_*-Y})$, since $p^h\ge2^\xi$.
Taking the fixed-degree limit gives `P_JV7_10_d` and `P_WV7_10_d`:
\[
 \boxed{r\le o+f+\max\{0,D_*-Y,D_*-L,\rho(D_*-\alpha_{d'}),
                    D_*-L+\rho(L-\alpha_{d'})\}.}                 \tag{29}
\]
No integer-point bound on a general auxiliary curve was invoked.
In particular a rank defect at high degree alone would not justify
discarding the $\xi$ term.

## 5. [PROVED] Gaussian upgrade: use small discs, not a genus assumption

Revert to the dictionary of 03 §5. Denote the integer modulus by $M$,
its log by $m$, the bases by $x,y_0$ with logs $X,Y$, and hold the
**value** $y_0$ fixed. Write $g=X-Y$, $D_0=4X-2m$. For a nonnegative
covering exponent $\lambda$ defined below put
\[
 \mathcal L(\lambda)=\max\{X-m,\ m/2+g/6,\ \lambda,\ D_0/6,\
 (D_0-g+3\lambda)/6,\ (D_0-2g+4\lambda)/6,\ 0\}.                 \tag{30}
\]
We show that the number of $(x,M)$ in the given boxes is
$\preceq2^{\mathcal L(\lambda)}$. As in 04 §4, for $X\ge2m$ use
Method A. Otherwise write
\[
 x+i y_0=(c+di)(a+bi)^2,\qquad
 y_0=2ab c+(a^2-b^2)d,\quad (a,b)=1,\quad(c,d)\mid y_0 ,
\]
with first length $\asymp A=2^{m/2}$ and second length
$\asymp C=2^{X-m}\le 2^m$. Letters here are local integers.
For $x>8y_0$ the two charts of 04 §4 give slopes $s,v$ in bounded
intervals with $v=f(s)+O(2^{-g})$. The chart denominators have magnitudes
$\asymp A,C$, respectively. The rational functions have bounded derivatives
to every fixed order because the pivot is separated from zero.
One fixed first direction gives $O(1)$ primitive first pairs and
$O(1+C/2^m)=O(1)$ second pairs by the linear equation, whose coefficient
gcd divides two. One fixed second direction has only divisor-many scales
and leaves a binary quadratic of discriminant $4(c^2+d^2)\ne0$.

### First determinant: three choices of covering

Use bidegree $(d_1,e_1)$ in the two slopes including degree zero in
both, $b_0=(d_1+1)(e_1+1)$. Integer row restoration costs log
$b_0(d_1m/2+e_1(X-m))+O_{d_1,e_1}(1)$. On arcs of length
$\delta=c_*2^{-\lambda}$ expand the columns with $v=f(s)+E$.
For a choice of noise powers $j$ in that expansion, let $n_j$ be their
multiplicities. The determinant is bounded by a constant times
\[
 \delta^{\sum_j\binom{n_j}{2}}2^{-g\sum_j j n_j}.
\]
Indeed expand by the groups of columns with the same power of $E$,
factor it from the corresponding rows of each minor, and use the smooth
Taylor determinant estimate of 04 §3 on what remains. This avoids any
assumed independence of noises. Sorting the multiplicities decreasingly
only lowers their noise price when $g\ge0$; a bounded negative $g$ changes
only constants for fixed degrees.

* **`HB21`, `HB22`.** Take $(2,e)$, $e=1,2$. Sort the three
  multiplicities (padding with zero) as $i\ge t\ge v'\ge0$,
  $i+t+v'=3(e+1)$, $v'\le3(e-1)$. These conditions contain all possibilities.
  Set
  \[
  \lambda=\max\left(0,\max_{i,t,v'}
    \frac{3(e+1)(m+e(X-m))-(t+2v')g}
         {\binom i2+\binom t2+\binom{v'}2}\right).               \tag{31}
  \]
  The denominators are positive, so small $c_*$ suffices. If $x\le8y_0$
  then $g=O(1)$; equal multiplicities in the nonzero slots give
  $\lambda\ge X-O(1)$ using $X\ge m-O(1)$. Divisors suffice.
* **`Gaus0`, `Gaus1`.** Fix $q=5/7$ or $16/25$ respectively. Use
  \[
  C_q=\tfrac34(qm+(X-m)/q),\qquad
  \mathcal K=(0,7/10,8/11,11/15,4/5,1).
  \]
  Allow a structural alternative $g\le C_q$. Otherwise put
  \[
     \lambda=\max(0,\max_{i,t\ {\rm consecutive\ in}\ \mathcal K}
                  ((i+t)C_q-itg)).                              \tag{32}
  \]
  For $0\le C_q\le g$, choose the pair bracketing $C_q/g$;
  $g\lambda\ge C_q^2$ by $(C_q-ig)(tg-C_q)\ge0$.
  If $g=O(1)$ outside the guard, $X,m=O(1)$ since $X\ge m-O(1)$;
  this covers also $x\le8y_0$ and bounded endpoint discrepancies.

Here is the fixed-degree justification of (32). For $\lambda,g>0$ any
$b_0$ distinct nonnegative integer pairs have weight sum at least
\[
 \tfrac{2\sqrt2}{3}b_0^{3/2}\sqrt{\lambda g}
                  -b_0(\lambda+g)/2.
\]
Cover each by its upper-right unit square. The integral of
$\lambda x+g y$ on this union is the sum plus $b_0(\lambda+g)/2$.
At fixed area the triangle of lowest weights minimizes this integral:
exchanging the excess region with the missing part cannot increase it.
Its intercept weight is $\sqrt{2b_0\lambda g}$ and its mean is two
thirds of this. Apply the inequality to $(i,j)$, $0\le i<n_j$:
their weights sum to precisely the exponent from the noise expansion.

Take $d_1/e_1=2q^2$ through integer multiples. The restoration cost
divided by $b_0^{3/2}$ is at most
$(qm+(X-m)/q)/\sqrt2=(2\sqrt2/3)C_q$ when $X\ge m$; bounded rounding
is harmless. Outside the guard, away from bounded scales, $g\asymp X$,
$C_q\asymp X$, $\lambda=O(X)$. Increasing $\lambda$ by $\epsilon' X$
therefore gives a margin $\gg_q\epsilon' X$ in the normalized leading
term for $0<\epsilon'<1$. Choose the degrees large but fixed in terms of
$\epsilon'$ so the $b_0^{-1/2}$ error is smaller than half that margin.
Bounded scales cost a constant; taking $\epsilon'$ arbitrarily small
proves the row with the allowed loss since (30) is Lipschitz. No degree
or coefficient bound here grows with $N$ once the loss is chosen.

### From a covering to a point count

In every case the first determinant supplies one polynomial-height
relation per arc. Separate the irreducible factors over $\mathbb Q$ as
in §3. For factors of bidegree at most $(1,1)$ apply the complete count
of 04 §4 on the **original arcs**. To recall why its only exceptional
term is unchanged: a nonsingular bilinear matrix expresses the second
pair in terms of the first, with output content dividing its determinant,
and the substitution gives a binary cubic with divisor-many right sides.
The binary-form lemma works unless that cubic is pure. For the pure
cube with primitive direction $(P,Q)$, length $L_0=\max(|P|,|Q|)$,
04 §4 gives $\preceq1$ heights $h=Pa+Qb$ per direction,
$|h|\asymp L_0 A2^{-g/3}$. Global line length costs $O(1+A/L_0)$;
within an arc the cross determinant gives $O(1+A\delta 2^{g/3}/L_0)$.
Sum the former over directions of length $\le2^{g/6}$ and use the
latter for the boundedly many selected factors per arc at larger length.
Since $g\le2m+O(1)$ the result is $\preceq 2^\lambda+A2^{g/6}$.
Rank-one factors fix a direction. We have not charged a pure cubic
separately on every small residue class.

For every other mixed irreducible factor apply §3 to $(s,v)$, avoiding
both chart denominators. Exceptional first directions have already been
bounded. The second determinant uses $1,s,v,sv$; by the expansion of
04 §4 its integer absolute value is
\[
 \ll 2^{D_0}(\delta^6+\delta^3 2^{-g}+\delta^2 2^{-2g}).
\]
The extra divisor is $p^{6h}$. Use
\[
 \xi=\tfrac16\max(0,D_0-6\lambda,D_0-g-3\lambda,D_0-2g-2\lambda).
\]
There are $\preceq2^\xi$ classes per arc and the new determinant vanishes
in each for large enough $C_0$. The resulting nonzero bilinear relation
**cannot contain** the chosen irreducible factor by bidegree. Hence its
intersection gives only boundedly many first slopes: a vertical relation
does this directly; otherwise the resultant in $v$ is a nonzero
polynomial in $s$ of bounded degree, by coprimality over $\mathbb Q(s)$
and primitivity. Indeed a common factor over $\mathbb Q(s)$ would, by clearing contents in $\mathbb Q[s]$ (reduce modulo irreducibles), give a common mixed factor over $\mathbb Q$. Count each such first direction as above. Thus the
cost is $\preceq2^{\lambda+\xi}$, giving exactly (30) with the pure-cube
and large-$X$ terms. Repeated, reducible, singular and smooth components
are covered. A smooth $(2,2)$ can have genus one; we did **not** use
a rational parametrization of it or a uniform integral-point theorem.

Finally let $d_0=j+w+y-m$ and take $U_0=b+u,c+a,z+h$ in the $V,W,J$
directions respectively. Sum over the fixed smaller base, split products
by divisors, then apply the conditional primitive-ratio lock of 03 §6,
which is valid on *each* split. This gives each of the twelve rows
\[
       \boxed{r\le d_0-X+\mathcal L(\lambda)-\min(U_0,2d_0)}       \tag{33}
\]
with the additional OR guard only for (32). All counts over charts or
roots cost bounded or divisor factors. In particular the calculation
does not require the two Gaussian bases to be coprime to one another.

The methodological background is Heath-Brown,
[Square-free values of $n^2+1$](https://arxiv.org/abs/1010.6217);
its $7/12$ result is not an input to these inequalities.

## 6. [EXACT COMPUTATION] Rational certificates and equality sets

Run `python3 -B scripts/lp_phase3.py` with assertions enabled. In each
row the objective is $r/S$ unless otherwise indicated. Normalize each
generator separately before taking a convex hull. These are **all**
equality sets for the stated menus.

|Cumulative menu|Maximum|$\sigma_3$|Generator|nodes / leaves|
|---|---:|---:|---|---:|
|Phase 2|$23/262$|$239/262$|A|24 / 18|
|+(22)|$23/262$|$239/262$|A|24 / 18|
|+(24)|$13/161$|$148/161$|B|26 / 20|
|+(28),(29)|$377/5397$|$5020/5397$|C|59 / 48|
|+(31),(33)|$377/5397$|$5020/5397$|C|111 / 100|
|+(32),(33)|$377/5397$|$5020/5397$|C|86 / 75|
|$j=0$ through (29)|$3/55$|$52/55$|D|38 / 31|
|$j=0$ add (31),(33)|$159/2954$|$2795/2954$|E|176 / 152|
|$j=0$ final|$241179/4782587$|$4541408/4782587$|F|316 / 273|

In the full coordinate order of §1 the rank-eleven rays are
\[
\begin{array}{c|rrrrrrrrrrrr}
 A&187&383&478&0&0&0&190&0&0&564&0&92\\
 B&55&119&148&0&0&0&58&0&0&168&0&26\\
 C&5149&12173&15060&0&0&0&5774&0&0&16072&0&2262
\end{array}
\]
The rank-ten segments have the form $(0,w,y,0,0,0,c,0,0,z,l,r)$:
\[
\begin{array}{c|rrrrrr}
 &w&y&c&z&0\le l\le&r\\
 D&45&65&13&46&21&6\\
 E&1212&1742&364&1219&576&159\\
 F&1978537&2804050&584334&1978537&841157&241179
\end{array}
\]
At A, (24) with $d=3$ gives $-89+199-51=59$. At B it gives
$-23+67-18=26$; (29) with $d'=3$ gives $6674/525$. On D
`HB22V` gives $11/2$ and `Gaus1V` gives $7039/1600$, both below 6.

Use left-minus-right rows, zero-based alternatives in script order.
The active full certificate at C, independently checked coefficientwise, is
\[
\begin{aligned}
 &310G+1190\,{\rm Wlat+}[0]+2137\,{\rm Vlat+}[0]
       +570\,{\rm resVlat}[0]+1500\,{\rm P\_JV7\_10\_2}[8]\\
 &\quad=5397r-377S+1257k+2120a+377b+3067u+310h+310l .           \tag{34}
\end{aligned}
\]
Here $G=3X_1-2X_2$; the final alternative is the $D_*-L+\rho(L-\alpha_2)$
term with zero floor exponent. This identity is for the binding leaf,
not a substitute for covering the other leaves.

**Method.** Each script row is a rational form $L_i\le0$. For
normalizer $Z_0=S$ or $n$, objective $O=r$ or $-B$, the search uses
$Z_0\le1$, splits the free coordinate into two nonnegative parts and
maximizes $O+4Z_0$. The shift permits negative answers on the unit
section; maximizing $r$ on the unshifted closed ball would include the
origin and never give a negative maximum. Integer pivot divisions are
checked for exactness. At **every node** a separate `Fraction` check
in the original variables verifies
\[
     \sum_i d_iL_i+vZ_0-O=s,\qquad
             d_i\ge0,\quad s\ge0,\quad s_r=0 ,
\]
where $v$ is the shifted value minus four. This certifies $O\le vZ_0$
even without any sign restriction on $r$. Primal feasibility and
the shifted objective are checked independently. A node exceeding the
target splits over every alternative of a violated menu. This terminates
in the displayed finite trees; unused menus need not be assumed at a leaf.

All rows of positive dual weight and axes with positive surplus must vanish at
equality, as must $j$ on the slice. Each tied leaf has exactly the
asserted kernel rank; the independent listed rays span that kernel.
For each ray an unconditional row is negative there and zero on the
others, forcing its coefficient nonnegative. The segment witnesses are
$G,-l$; a full ray uses the strict $3X_2-2n$ row. Conversely the script
tests each unconditional row and a **common alternative** for each menu
on all proposed endpoints, proving inclusion of the whole segment.
This works also at the three tied leaves for F. The script prints all
active dual weights; no numerical solver or sampled optimization is used.

## 7. [EXACT COMPUTATION] Small denominators

The threshold search adds $-r\le0$ and maximizes $-B$ with normalizer
$n$. A second independent run maximizes $r$ at the resulting cap.
The cap row is $B-\theta n\le0$. In the following table the generator
has the same zero entries as D and also $l=0$; the five entries listed
are $(w,y,c,z,r)$. Every optimum has rank eleven.

|Menu and cap|$\max r/n$|Generator|nodes / leaves|
|---|---:|---|---:|
|Phase 2, $1/3$|$-1/351$|$(93,141,0,117,-1)$|25 / 20|
|Final, $1/3$|$-2/353$|$(282,449,25,328,-6)$|91 / 73|
|Final, $41/120$|$-7/14120$|$(11577,17986,1676,12797,-21)$|91 / 73|
|Final, $\theta_*$|$0$|$(1002486,1448398,55331,1190582,0)$|91 / 73|

The 55-node, 52-leaf threshold tree gives
\[
 \boxed{\theta_*=\min_{r\ge0} B/n=1245913/3641466
                    =0.34214599285\ldots}\quad(n>0).
\]
The same last ray has $B=1245913,\ n=3641466$. Its active dual for
$\max(-B/n)$ is
`Gaus0V[22]` $234850/606911$, $-r$ $2200105/2427644$,
$G$ $257305/7282932$, `conic_wtv_modJ[0]` $1260705/2427644$.
For both strict final benchmarks the active weights for
`conic_wtv_modJ[0]`, `Gaus0V[4]`, cap and `VPell` are respectively
$(165,138,219,50)/353$. At the threshold cap the weights of
`Gaus0V[22]`, `conic_wtv_modJ[0]`, cap and $G$ are
$187880/440021,252141/440021,2427644/2200105,51461/1320063$.
These are equality-leaf certificates; the strict leaves are also checked.
The equality ray stays feasible at larger caps, so the strict negativity
claim cannot be extended by this menu.

## 8. [PROVED] Passing from exact rows to actual counts

On the full tree every leaf proves $r\le(377/5397)S$ with the slack
convention of §1. Indeed choose the actual satisfied alternative at each
split, including any structural guard. The finite nonnegative multipliers
absorb all fixed additive errors and arbitrarily small log-count errors,
after decreasing the input epsilon. This argument applies even at $S=0$.
Since $2^S\asymp V_1V_2$ and $2^B\asymp NU_1U_2/(V_1V_2)$, summing
the $O((1+\log N)^{11})$ refined splice boxes proves the full theorem.

There is a useful way to make the threshold tree quantitative **without**
assuming actual $r$ is nonnegative. Follow the splits using only the actual
menus. In the unshifted identity move the term $-\lambda_0 r$ for the
added test row to the other side *before* applying inequalities. On every
leaf this gives
\[
 \lambda_0 r\le B-\theta_* n+O_\epsilon(1)+\epsilon\log_2 N,
 \qquad 0\le\lambda_0\le7095/53 .
\]
The maximum multiplier is verified over all 52 leaves. If $B\le\theta n
+O(1)$ with fixed $\theta<\theta_*$, a zero multiplier leaf is impossible
for large $N$ after shrinking epsilon. The positive multipliers have a
positive minimum on this finite list, so one may take
$\eta(\theta)=53(\theta_*-\theta)/7095$ with arbitrarily small loss.
For the two benchmarks the direct cap trees give the stronger savings in
§7. This also proves strict negativity on the unit section whenever it
is nonempty. No assumption about signs at small dyadic endpoints is made.

For the cap $M_1\le N^\theta$ the difference between $B$ and
$\log_2 M_1$ and between $n$ and $\log_2 N$ is bounded. With $M_1$
in $[M,2M)$ we have
\[
 2^{B+r}\ll_\epsilon 2^B 2^{-\eta n}N^\epsilon
             \ll_\epsilon M N^{-\eta+\epsilon}.
\]
This counts the full dyadic slice, so also bounds any single prescribed
$M_1$ in it. The refined boxes cover all choices even without fixing
the original $U_i,V_i$. Summing them costs only a smaller epsilon;
summing $M$ geometrically up to the cutoff gives
$\ll_{\theta,\epsilon}N^{\theta-\eta+\epsilon}$. This is not an assertion
that a count already summed over denominators has a free $M_1$ on the
right, nor that all such triples are absent.

**Orbit scope.** The archived `core-obstructions/proofs/Departure.lean`
defines `Spaced` using $i^3<4j^2$ and proves `forcedSuffix` with a
trace and forced dyadic multiples. It does not itself state an $M_1$
theorem under that name. Iterating the spacing backwards bounds a root
$h$ places before the end by $4^{1-(2/3)^h}N_*^{(2/3)^h}$.
In the usual prefix application a fixed initial square clearer times the
product of preceding roots clears the remaining tail when squared, by
the lcm property. Summing the exponents for $h\ge R$ gives
$3(2/3)^R$ (with initial-clearer and accumulated constant factors to
account for). Even granting the quoted clean bound for a three-root tail,
$8/9>\theta_*$. The present count therefore does not control all possible
orbit tails by that argument. A bound for a longer tail is not a bound
on its last three roots' incoming clearer.

## 9. [EXACT COMPUTATION] Finite audit

Run `python3 -B scripts/verify_phase3.py`. The script reconstructs the
splice from the rational tails of all 9,401 increasing triples passing
the two strict greedy inequalities with $2\le x_1<x_2<N_*\le112$,
526 boxes, plus the eight targeted words of 04 in seven boxes. It checks
both orientations, including cancellation after dividing by $g_0$.
Among 2,740 test reductions, 218 shortest vectors have nontrivial
ambient content. Local tests include 54 nonzero modular determinants,
42 descending and 54 ascending prime cases, both signs in (25), mixed
composite moduli and two, 12 projective three-factor tests, six implicit
quadratic tests, five conic shears, both Gaussian noise enumerations,
the weight integral inequality, secants and the pure-cube regressions.

All 41 new menus (733 alternatives) are evaluated. A structural guard
counts as such, **not** as a numerical inequality. For example the conic
has 458 numerically applicable exhaustive boxes; the two limiting $J$
menus have none there but two each in the targeted sample. For rational
budget $b/k$ the log-loss ceiling is the smallest integer $h$ with
$\#^k\le2^{b+kh}$, tested by integer bit lengths. The largest applicable
ceiling is zero in the exhaustive sample and negative in the targeted
one. Regression allowances of eight bits per menu and four for combined
bounds are not asymptotic constants. These checks are not used to prove
a uniform estimate.

## 10. [OPEN] Remaining obstruction

At C, $(S,B,n,a_1,X_1,X_2)=(32382,21846,43305,9048,17322,25983)$.
In the JV fiber the cost of $J,V$ is $20209$, leaving $1637$ before
the $2^B$ boundary. Here $B$ denotes the log, not the ray label. The projective area log is $7649$, first width
$4914$, and $\alpha_2=2004$. The arc cost is $2735$ and the local
class cost is $(2/5)(4914-2004)=1164$. Thus (29) pays $3899$,
giving exactly $20209+3899=21846+2262$. Even a constant count on each
of these arcs would still pay $2735>1637$. A concrete missing theorem
is a summed bound on (23) with the last square divisor enforced across
the arcs, saving **more than 2262** in these units, uniformly nearby.
A full above-one result would need control elsewhere too.

For comparison the other orientation pays $w+y=267$ at B before
counting pairs, against $B=226$. With $W,V$ fixed one can also introduce
$P'=KJ$: the two linear congruences on $(J,t,P')$ have determinant
$W^2V^2$ (solve independently for $J$ modulo $W^2$ and $P'$ modulo
$V^2$ with $t$ fixed). Their volume log at B is $55+168+113=336$
against determinant log 534. This rules out three independent short
vectors at large scale, not a single primitive hit. Even one hit per
paid pair does not suffice. The varying $W(x)^2$ in the JV orientation
is not a common CRT modulus across rows; (26) uses it only where it is
a genuine divisor. The Gaussian improvement removes more of the
$j=0$ obstruction but does not decide C. LP equality is not evidence
for an integer family. No long-chain extension is inferred.
