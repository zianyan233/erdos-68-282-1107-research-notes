# 04 · A short progression and a second inverse: breaking 10/11

SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude  
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

**[PROVED]** In the conventions of note 03,
\[
 \boxed{\#\mathcal T_3\ll_\epsilon
 N^{1+\epsilon}U_1U_2/(V_1V_2)^{239/262}}.
\]
The new ingredient on the old triangle is a modular determinant with **six
factors of the same square modulus**, not a density assumption. The old
segment is removed already by the conic argument. A separate Gaussian
estimate gives a further improvement on the section $j=0$.

**[EXACT COMPUTATION]** The full menu below has maximum $r/S=23/262$,
with just one normalized point of equality. **[OPEN]** Neither sharpness
for actual words nor $\sigma_3>1$ follows. No long-chain step is taken.

Section labels apply throughout unless overridden. All references to
numbered equations (1)–(11) or §§1–12 without a note number refer to
[03](03-double-transfer-bound.md); its elementary lemmas, including the
proofs of the ideal, Pell and binary-form bounds, are part of this proof.
In particular $\preceq$ allows $C_\epsilon N^\epsilon$ for every $\epsilon>0$.
We use positive integer factors and lower-endpoint log coordinates
$(j,w,y,k,a,b,c,u,h,z,l)$ for $(J,W,V,R,D,E,K,u,H,t,L)$. Put $s=j+w+y$,
$S=s+k$, $B=h+l+a+b+c+z+u$, $r=\log_2(\#/2^B)$, and retain $a_1,a_2,X_1,X_2,n$
from §5. Logs of products are accurate to $O(1)$, not identities at the
lower endpoints. No coordinate of exponent zero is discarded.

## 1. [PROVED] Independent checks on the input

* **§6.** $DWt$ is coprime to $JHK$ by step two. For the $W$ row,
  $J\mid v_1,u_2$ is coprime to $Et$ by step one and to $V$ by step two;
  thus $(EtV,HuJ)\mid Hu$. For $J$, $(EK,DW)=1$ by the splice and
  $(V,DW)=1$ by step two, so $(EKV,DuW)\mid u$. These are divisibilities
  with full multiplicity, not radical bounds. The two bases are units at
  their modulus by §4. In the remaining pairs $(E,u),(K,D),(t,H)$ the gcds
  are one by $(e_1,u)=1$, $(DW,EK)=1$, $(e_2,u_2)=1$ respectively.
  At the two *other* moduli the first pair consists of units modulo $JW$,
  the second modulo $JV$, the third modulo $WV$, directly from the two
  corresponding unit sums (9). This justifies both divisions and CRT.
* **§7.** Write $g=(u,V)$. At $p\mid V$, $J,D,W$ are units. Both terms
  of $q_JJ^2$ are divisible by $g^2$ locally. If $v_p(V)>v_p(u)$ the
  second term has strictly smaller valuation, giving
  $v_p(q_J)=2v_p(g)$, including in residue characteristic two. Hence
  $(q_J/g^2)J^2\equiv D^2(u/g)^2W^2\pmod{(V/g)^2}$ has a unit coefficient
  at **every surviving prime**. There is no equality assertion at a removed
  prime: $(5,10,55)$ gives $V=u=5$, $q_J=125$. This is not a flaw in §7.
  In actual words $V$ is odd by the unit sum mod four, and even $v_1$
  would require $A_2=3\bmod4$, impossible by (7). No odd-prime lifting
  rule has been applied at two.
* **§8.** The cross product of two independent bounded integral rows has
  polynomial height. In a real plane containing a positive point a pure
  fourth power would be nonnegative everywhere. Its sole zero line would
  include both plane sections $W=0,V=0$ since $\Phi\le0$ there. The plane
  would contain the $t$-axis and have $W=\kappa V$, $\kappa>0$; taking
  $V\ne0$ and $|t|$ sufficiently large gives a negative value instead.
  Eliminating by a nonzero coefficient $b_0$ multiplies the RHS by $b_0^4$;
  there is neither a new denominator count nor a zero RHS. The §2 binary
  lemma uses at most $d!$ embeddings, integral scaled factors with nonzero
  product, and dyadic bins in *all* embeddings. Its constants don't depend
  on the particular plane, discriminant or regulator. Rank one fixes the
  positive radial scale. The monotone bound on $\beta/\rho^2$ is needed
  only on the occupied span, not a larger interval containing a pole.

No invalid implication found in these steps.

## 2. [PROVED] The R fibers, including a nonunit D

For each of the following rows fix all coordinates except the variable
shown and $R$; $A_1$ is initially free. All coefficients on the left and
the multiplier of $R$ on the right are then fixed by (7),(9):
\[
\begin{array}{c|l}
 E & (Kt)^2E^2+A_2u^2=A_1(JWR)^2\\
 t & q_Jt^2+(HuK)^2=A_1(WVR)^2\\
 K & q_WK^2+(Dut)^2=A_1(JVR)^2 .
\end{array}
\]
Here $R\mid v_1$, so $(EKt u A_2,R)=1$. Also $R\mid v_1/J$ is coprime
to $u_2/J=HK$. The middle identity then forces $(q_J,R)=1$ even when
$R$ shares primes with $J$ or $V$. In the last row **do not** take $D$
to be a unit. Choose $g=(D,R)$ among divisors of fixed $D$. Since $K$ is
a unit, $g^2\mid q_W$; divide the entire identity by $g^2$ and put
$R'=R/g$. Now $((D/g)ut,R')=1$, whence $(q_W/g^2,R')=1$. This argument
also handles unequal positive valuations of $D,R$ at one prime. For example
$(125,1025,246000)$ has $D=5,R=25$. The mod-four check above excludes
even $R$; the valuation and gcd arguments themselves require no such shortcut.

Write $i=b,z,c$ and $d_*=0,0,a$ in the three rows. For a fixed $R$ the
unit-root count is $\preceq 1+2^{i-2k}g^2$, with $g=1$ in rows one and
two. The other paid factors cost $2^{B-i+s}$ and $R$ costs $O(2^k)$.
Alternatively pay $2^{a_1}$ for $A_1$. For $C X^2+m_0=A_1 Y^2$ in the
table after any division, solve $(CX)^2-C A_1 Y^2=-Cm_0$ by §2, with
$C,m_0>0$. Recover the variable and $R$ uniquely from the two products.
Thus both rows in each column hold:
\[
 \boxed{r\le s+\max(k-i,-k+2d_*),\qquad r\le s+a_1-i.}             \tag{12}
\]
The names are `R_E`, `R_E_pell`, `R_t`, `Rpell_t`, `R_K`, `Rpell_K`.
Bounding $g\le D$ in Method A loses some strength but costs no extra
choices in the Pell row.

## 3. [PROVED] A conic on each short arc

Use (D), with $C'=A_1R^2J^2$, $m=EK$, $p=Du$, $q=HuKJ$. To avoid a clash
with the integer $E$, put $\mathcal E=w+z+y-\gamma$, $\gamma=2(X_2-X_1)$,
$\mu=2(n-X_2)$, $\lambda=4\mathcal E/15$, $b_*=a_1+j+k-z$.
The new disjunction `conic_wtv` is
\[
 r\le b_*+\lambda\quad\text{or}\quad r\le b_*\quad\text{or}\quad
 \mu\le5\lambda .                                                 \tag{13}
\]

### Determinant and errors

Set $T_0=2^z,V_0=2^y,W_0=2^w$, $\theta=m/\sqrt{C'}$ and
$\rho=(V/t)T_0/V_0$, $u'=(W/t-\theta)T_0 2^\gamma/W_0$. By the exact
formula of §8, $u'=f(\rho)+O(\eta)$, $\eta=2^{-\mu}$, with $f$ and its
first five derivatives uniformly bounded: each positive-order derivative
of $(1-\beta/\rho^2)^{-1/2}$ contains a factor $\beta\ll 2^{-\gamma}$
and the denominator stays separated from zero. The constant term uses
$(1-v)^{-1/2}-1=O(v)$ on the same range.

For six points take $D_6=\det[t^2,tW,W^2,tV,WV,V^2]$. Exactly, up to
column order,
\[
 |D_6|=\Big(\prod t_i^2\Big)
 \left(\frac{W_0 V_0}{T_0^2 2^\gamma}\right)^4
 |\det[1,u',u'^2,\rho,u'\rho,\rho^2]|.
\]
Translations and triangular shears of the two variables have determinant
one on the six columns. On an arc of length $\delta\le1$ put
$x=\rho-\rho_0$, $y'=u'-f(\rho_0)-f'(\rho_0)x=F(x)+e$ with
$F=O(\delta^2)$, $|e|\ll\eta$. Order the columns by
$1,x,x^2,y',xy',y'^2$. For $\eta\le\delta$ the errors in the last three
are $e,xe,2Fe+e^2$, of sizes $\ll\delta^{a+b-1}\eta$ for indices
$(a,b)=(0,1),(1,1),(0,2)$. In particular the squared noise is accounted for.

Any $k$ smooth columns have all $k$-row minors $O(\delta^{k(k-1)/2})$:
Taylor expand to order $k-2$ with remainder $O(\delta^{k-1})$; repeated
monomial vectors give zero and repeated remainders cannot reduce the
exponent. This also holds for coincident abscissae, and $k=1$ is trivial.
Expand in the error columns and then by their rows. For $s'=0,1,2,3$
errors the smooth exponents are $15,10,6,3$; the smallest additional
exponents are $0,0,1,2$. Therefore
\[
 |D_6|\ll 2^{4\mathcal E}
 (\delta^{15}+\delta^{10}\eta+\delta^7\eta^2+\delta^5\eta^3).
\]
If $\lambda\le0$, §8 gives the middle bound or $\mu\le2\mathcal E/3$;
for a negative $\lambda$ with this latter condition, $\mu\ge-O(1)$ forces
$\lambda=O(1)$ and $\mu\le5\lambda+O(1)$. For $\lambda>0$ work outside
$\mu\le5\lambda+C$ and take $\delta=c_0 2^{-\lambda}$, $C\ge\log_2(1/c_0)$.
Then $\eta\le\delta$, and $15\lambda$ is covered by each of
$15\lambda,10\lambda+\mu,7\lambda+2\mu,5\lambda+3\mu$. Choosing $c_0$
small makes the integer determinant zero. All fixed boundary slack is
retained in the structural alternative. The rank is $\le5$, hence a
nonzero quadratic relation of polynomial height by maximal minors, even
if the rank is smaller (choose a free column). There are $O(1+2^\lambda)$
arcs. Fixing the parameters costs $2^{B+b_*}$.

### Uniform count on the quadratic relation

A reducible conic over $\mathbb C$ is a union of at most two lines. A
line with two distinct rational directions has a rational equation given
by their cross product, so §8 applies; with fewer directions radial
scaling suffices. This includes conjugate lines and double lines.

Otherwise take an actual bounded integral point $P_0$, or there is
nothing to count. Complete it by two standard coordinate vectors to a
nonsingular integer matrix $M$ with last column $P_0$. In this frame
$G=ZL(X,Y)+Q(X,Y)$, $L$ nonzero linear, $Q$ quadratic, coprime to $L$.
Projection from $P_0$ parametrizes the conic by
\[
 P(s,t)=M(sL(s,t),tL(s,t),-Q(s,t))^T .
\]
It has no projective base point. The direction of any other integral
solution comes from the first two entries of $\operatorname{adj}(M)$
times that solution, reduced to coprime integers of polynomial height.
The tangent direction maps to $P_0$. For primitive parameters the content
of $P$ divides $|\det M|\,|Q(-L_y,L_x)|$: use the adjugate and
$\gcd(sL,tL)=|L|$; modulo any common divisor of $L,Q$ the vector
$(-L_y,L_x)$ is a scalar multiple of $(s,t)$ by Bézout for $s,t$.
The fixed integer is nonzero. The original point has content $d$ with
$d^4\mid q^2$. Fix this and the parametrization content $e_0$ at divisor
cost. Now $\Phi(P(s,t))=q^2 e_0^4/d^4$; height and RHS are polynomial.
It remains to exclude a pure octic.

### Intersection audit, including the nodes

In real rescaled coordinates $X=W/m,Y=V/p,Z=t/\sqrt{C'}$ the zero quartic
is $X^2Y^2=Z^2(X^2+Y^2)$. Off the axes its reciprocal is the smooth
circle $U^2+V_c^2=T^2$. A parametrization, bijective there, is
\[
 U=2st,\quad V_c=s^2-t^2,\quad T=s^2+t^2,\qquad
 [X:Y:Z]=[V_c T:UT:U V_c].                                      \tag{14}
\]
Indeed reciprocal coordinates invert the map and $[s:t]=[T+V_c:U]$
away from the exceptional pole. The three coordinate vertices are the
only remaining points, all ordinary double points: their tangent cones are
$Y^2-Z^2,X^2-Z^2,-X^2-Y^2$ respectively. Each has two distinct preimages
in (14), from $U=0,V_c=0,T=0$, respectively; the vanishing coordinate
on the circle is a simple local parameter and gives two distinct tangents.
Thus for a smooth conic through a vertex at least one branch has contact
exactly one. The order on a branch is computed by substitution in (14),
and at a smooth intersection either smooth curve can be used as parameter:
in tangent coordinates subtract the two graph series (transverse gives
order one). At a node the two orders add, by factoring the local equation
into its two smooth branches, or directly using the square root expansion
of the nonzero unit in the displayed quartic. The pullback of a nonzero
quadratic cannot vanish identically: evaluation at the vertices first
kills its diagonal coefficients, then division by $U V_c T$ leaves a
linear form vanishing on the whole circle, necessarily zero.

If the octic on the conic were pure, all intersections would have one
image. Pull the conic back instead by (14), getting a real binary octic
$H$. At $(1,0),(0,1)$ its values coincide, and at $(1,1),(1,-1)$ they
also coincide, because the coordinate triples differ only by sign in
each pair. A single smooth image would give a single root of $H$, real
by conjugation. For $H=c(As+Bt)^8$ the two equalities require
$|A|=|B|$ and $|A+B|=|A-B|$, impossible. At the $X$ vertex the only
possibility is $c s^i t^{8-i}$ with $i=1$ or $7$; the second pair has
opposite values. At the $Y$ vertex use $c(s-t)^i(s+t)^{8-i}$ and the
first pair. At the $Z$ vertex conjugation requires orders $4,4$, impossible
since one is one. This excludes all cases over $\mathbb C$ for any real
integral conic, not just a generic one. §2 now proves $\preceq1$ solutions
per conic, completing (13).

### [PROVED] What changes at degree three

For the ten cubics the scale exponent is $10\mathcal E$ (sum of exponents
of each variable is ten), the smooth exponent is 45, so the candidate
is $\lambda_3=2\mathcal E/9$. For $i$ errors take $\binom{10-i}{2}$
plus the first $i$ entries summed from $0,1,1,2,2,2$ by the same expansion.
Thus $\mu>9\lambda_3+O(1)$ suffices for positive $\lambda_3$. This
proves a covering, not yet a count on every curve.

There is a uniform count for **singular absolutely irreducible cubics**
in this covering. Here are details to delimit the genus-zero case. A cubic
has at most one singular point (two would force their joining line by
restriction), hence this point is rational: the singular equations have
finitely many solutions and conjugation over $\mathbb Q$ fixes the unique
one. More explicitly, in an affine chart eliminate one variable between
the irreducible cubic and a nonzero partial of lower degree. Their
Sylvester determinant is nonzero as a polynomial in the retained variable
(by the Euclidean algorithm over the rational function field), has
polynomial height and vanishes at a common point. Do this for each
coordinate; conjugates are again singular and the rational-root divisibility
test bounds the denominators and numerators. The singularity has multiplicity
two (multiplicity three splits). In the same frame the equation is
$ZQ_2+Q_3=0$ with coprime homogeneous forms; replace $L,Q$ above by
$Q_2,Q_3$. Content is bounded by divisibility by a fixed nonzero integer:
apply the adjugate and the two univariate resultant identities in the two
charts, homogenized to give multiples of powers of $s$ and $t$. Their
product as constants suffices by primitivity. These identities come from
the adjugate of the Sylvester matrix, so heights are polynomial. The two
charts also show that the parametrization covers the cubic over $\mathbb C$.

A pure degree-12 restriction would again imply a single intersection image
and a single preimage on the parametrized cubic. The pullback of the cubic
by (14) is nonzero: on the torus the circle identity defines exactly the
quartic; clearing reciprocals shows irreducibility there (a nonsingular
conic is irreducible), and the quartic has no coordinate factor. Equivalently
one can check independence of the ten degree-three pullbacks by expansion.
At the first two pairs of parameters above the values are now **opposite**.
A smooth torus image alone would require a real twelfth power up to a
scalar, impossible. The $Z$ vertex alone gives conjugate orders $6,6$,
also impossible at the first pair. At $X$ or $Y$ the two branch orders
must both be odd by the opposite-value test at the other pair. If the cubic
is singular there, two distinct tangent directions would give two preimages;
with a double tangent at least one quartic branch meets the quadratic tangent
cone transversely in the sense that its substitution has leading order two,
contradicting oddness. If the cubic is smooth there the orders must be
$1,11$. At $X$, up to sign of $Z$ and scalar the unique cubic is
\[
 16X^2(Y+Z)+(Y-Z)(Y^2+6YZ+Z^2),
\]
since its pullback is $U(T+V_c)^5$ and interchanging $s,t$ exchanges the
orders. At $Y$ exchange $X,Y$. This cubic is nonsingular: its $X$ derivative
forces $X=0$ or $Y+Z=0$ at a singular point; on the first line its three
zeros are simple, on the second only the vertex is possible and its gradient
is nonzero. Thus the singular case reduces to §2 as claimed.

**[OPEN]** A smooth cubic does not have this projection parametrization.
No uniform $N^\epsilon$ integral-point estimate on all smooth cubic
components was established; neither this covering nor a non-uniform
finiteness theorem is entered in the LP.

## 4. [PROVED] Attack B: an elementary Gaussian estimate

The methodological reference is D. R. Heath-Brown, *Square-free values of
$n^2+1$*, arXiv:1010.6217. We use no counting theorem from that paper.
In this section $m,X,Y$ are **logs** as in §5, $M$ is the integer modulus,
$x,y_0$ are the positive bases, $x\asymp2^X$, $y_0\asymp2^Y$, $x\ge y_0$.
For each fixed $y_0$ count $(x,M)$ with $M^2\mid x^2+y_0^2$ and
$(xy_0,M)=1$. Put
\[
 g=X-Y,\quad D_0=4X-2m,\quad
 L_0=\max(0,D_0/6,(D_0-g)/3,(D_0-2g)/2).
\]
Then the count is
\[
 \preceq 2^{L_*},\qquad L_*=\max\{L_0,m/2+g/6,X-m\}.                 \tag{15}
\]
For $X\ge2m$ this follows at once by Method A, since $X-m\ge m$: sum the unit roots at each $M$ to get $\preceq 2^m+2^{X-m}$.
In the proof below assume $X<2m$, so $C=2^{X-m}\le2^m$.
No primitivity of $(x,y_0)$ is required. If $x\le8y_0$, $g=O(1)$ and
$X\ge m-O(1)$, so $L_0\ge X-O(1)$ and divisors suffice.

### Charts and determinant

In $\mathbb Z[i]$ the squared absolute value is a Euclidean norm: round
both coordinates of a quotient to get squared error at most $1/2$.
Hence the Euclidean algorithm gives Bézout, irreducibles are prime and
factorization follows by norm descent. For any prime $p\mid M$, $p$ is
odd and cannot remain prime there: it divides the norm but neither
$x+i y_0$ nor its conjugate as a rational integer. Thus $p=\pi\bar\pi$
with norm $p$ factors, nonassociate since equal or zero absolute coordinates
would force $p=2$ or a square. Neither factor can divide both conjugates
(it would divide $2x,2y_0$). Therefore $x+i y_0$ contains the square of
one choice above $p$ to exponent $v_p(M)$, meaning $\pi^{2v_p(M)}$ after
orienting $\pi$. Multiplying gives
\[
 x+i y_0=(c+di)(a+bi)^2,\quad a^2+b^2=M,\quad
 c^2+d^2=(x^2+y_0^2)/M^2,\quad y_0=2ab c+(a^2-b^2)d.
\]
Here $a,b,c,d$ are local signed integers, $(a,b)=1$ by orientation,
$(c,d)\mid y_0$. Set $A=2^{m/2}$ and $C=2^{X-m}$, so the Euclidean
lengths of the pairs are comparable to $A,C$. When $abd\ne0$,
$c/d=(b^2-a^2)/(2ab)+y_0/(2abd)$: for $s'=b/a$ the sign is
$(s'^2-1)/(2s')$.

Do **not** use this denominator everywhere. Unimodularly rotate $(a,b)$
by a Gaussian unit, adjusting the second pair, to make $|a|\ge|b|$.
Write $F=a^2-b^2,G=2ab$. If $|c|\ge|d|$ use $d/c$ and solve with $F$;
otherwise use $c/d$ and solve with $G$. The pivot has absolute value
$\ge M/4$: otherwise the other coefficient has absolute value
$>\sqrt{15}M/4$, and its term dominates the possible cancellation by
more than $M\sqrt{c^2+d^2}/8$, contrary to $x>8y_0$. On the finitely
many resulting subintervals of $[-1,1]$ the chosen slope $v'$ is a smooth
rational function of $s'$ with uniformly bounded derivatives through
order three plus $O(2^{-g})$. Zeros and tiny coordinates require no
additional dyadic sums.

For rows $(1,s',v',s'v')$ on intervals of length $\delta$, the determinant
is $O(\delta^6+\delta^3 2^{-g}+\delta^2 2^{-2g})$. Indeed a single error
leaves three smooth columns; for two errors translate $s'$ to the left
endpoint, gaining $\delta$ both in the smooth pair and the error pair.
Restoring the row denominators costs $O((AC)^4)=O(2^{D_0})$.
Taking $\delta=c_0 2^{-L_0}$ gives rank at most three over the rationals
by integrality. A nonzero bilinear relation of polynomial height exists
by minors on every occupied interval. The rotations and chart swaps only
permute or sign the original variables, so we return to the displayed
Gaussian equation for counting.

### Degeneracies, especially the pure cube

A rank-one relation fixes one projective direction or the other. A fixed
first direction gives a bounded number of primitive pairs. For each such
pair the second pair is on a line of step length $\gg M$ (the gcd of
$F,G$ divides two), so costs $O(1+C/2^m)=O(1)$. This is why the $X-m$ term and the initial
range split matter. A fixed second direction costs divisors of $y_0$
for the scale and leaves a binary quadratic with discriminant
$4(c^2+d^2)\ne0$, covered by §2.

For rank two write $(c,d)^T=\pm(g_2/g_1)M_0(a,b)^T$ with $M_0$ an
integral nonsingular matrix (take the perpendicular to the relation),
$g_1$ the content of its output and $g_2=(c,d)$. The adjugate gives
$g_1\mid |\det M_0|$ and $g_2\mid y_0$. Substituting gives the binary cubic
\[
 (a^2-b^2)(M_0(a,b)^T)_2+2ab(M_0(a,b)^T)_1=\pm y_0g_1/g_2.
\]
There are divisor-many RHS values. The map from matrices to cubics is
invertible: the coefficients for rows $(A,B'),(C',D')$ are
$(C',D'+2A,2B'-C',-D')$. If not pure, §2 applies.

For a pure cube, its sole linear factor is rational (compare the leading
and next coefficients, or interchange variables). Write it $h=Pa+Qb$
with primitive integers $P,Q$ of polynomial height. Up to scalar the
matrix must be
\[
 M_{P,Q}=\begin{pmatrix} Q(3P^2+Q^2)&P(3Q^2+P^2)\\2P^3&-2Q^3\end{pmatrix},
 \qquad \det M_{P,Q}=-2(P^2+Q^2)^3.
\]
It yields $2h^3$. The example $a=b+1,c=-2,d=2b+1$ really gives
$y_0=(a-b)^3=1$ (its real part is negative, which is immaterial by
conjugation and sign). There are linearly many choices up to a bound on
$b$, not on the real part of size $\asymp b^3$. Thus a blanket divisor
estimate per auxiliary relation would be wrong.

Let $L=\max(|P|,|Q|)$. Reapply the content argument to this **canonical**
matrix. In particular $h\ne0$ and $h^3\mid 2y_0|\det M_{P,Q}|$, so only
$\preceq1$ heights $h$ occur for each direction, even over all intervals.
The matrix has norm $O(L^3)$ and inverse norm $O(L^{-3})$ by its determinant.
Since $(c,d)^T=y_0 M_{P,Q}(a,b)^T/(2h^3)$, comparison of lengths gives
\[
 |h|\asymp L A\,2^{-g/3}.
\]
On each line the first pairs differ by multiples of $(Q,-P)$; the second
pair is then uniquely fixed by the first. Globally the line costs
$O(1+A/L)$ points. In one interval the cross determinant of any two first
pairs has absolute value $O(A^2\delta)$ and equals the absolute step
number times $|h|$. Thus the sharper local cost is
$O(1+A\delta 2^{g/3}/L)$. Use the global estimate for $L\le T_*=2^{g/6}$:
there are $O(L)$ directions of a given integer length, so this costs
$\preceq T_*^2+A T_*\ll A T_*$, since $g\le2m+O(1)$. For larger $L$
use the **one selected relation per arc** and the local cost. Summing
$O(\delta^{-1})$ arcs gives $\preceq 2^{L_0}+A T_*$. This proves (15),
including vertical directions and varying $y_0$ by summing actual fibers.

### Pairing and the scope of the gain

Use $(m,X,Y,U_0)$ from the §5 table, $d=s-m$. Split the two products at
divisor cost. In each fiber the missing primitive ratio has exactly the
§6 conditional estimate, giving `HBV`, `HBW`, `HBJ`:
\[
 \boxed{r\le d-X+L_*-\min(U_0,2d).}                                  \tag{16}
\]
The content caps do not enter (15); the unit hypothesis suffices even if
both bases have common factors elsewhere. The old (L+) still uses the caps.
At $X=3m/2,Y=0$ the old cost exponent $m$ becomes $5m/6$. More generally
for $X+Y<2m$, the gap between $X-m/2$ and $(D_0-g)/3$ is $(m-2Y)/6$;
the gap to $(D_0-2g)/2$ is $m/2-Y$. At $X=3m/2$ all gaps are positive
if $Y<m/2$. Away from this transition A or C already beats the half
saving. On each closed subcone $X+Y\le(2-\xi)m$, $\xi>0$, continuity
on $m=1$, $0\le Y\le X$, $1\le X\le2$ gives a uniform positive power
gain over the half saving by taking the minimum of A, C and (15) (empty
subcones need no estimate). Bounded log discrepancies are harmless by
piecewise linearity. This is **not** strict improvement on the pointwise
minimum of A and C throughout the sparse region: at $X=m,Y=0$ C already
costs $O_\epsilon(N^\epsilon)$, and $x^2-2M^2=-1$ has infinitely many
unit examples from odd powers of $1+\sqrt2$. A negative exponent there
is impossible with $N$ polynomial in $M$.

### [OPEN] The R ray

On $(j,w,y,k,a,b,c,u,h,z,l)=(0,0,0,11,1,7,0,0,0,8,0)$, $B=16$,
$a_1=8$, and (12) gives $4,1,3,0$ for `R_E`, `R_E_pell`, `R_t`, `Rpell_t`, respectively.
The unit slice is $A_1 R^2-q_Jt^2=1$, $q_J=E^2+D^2$. The minus sign is
not a Gaussian norm factorization. Fixing $A_1,t$ gives $R$ in divisor-many
classes modulo $t^2$, followed by divisor-many representations of $q_J$;
this costs exponent 16, not less. With general factors the congruence is
$A_1(WV)^2R^2\equiv(HuK)^2\bmod t^2$; that unit-slice argument must not
be applied without checking the gcd. The always valid Pell count in (12)
already gives the same bound on the ray.

For a quantitative determinant check put $Z=b+c+y$, $Q_*=2(Z-j)$,
$g_R=Q_*+2z-2(h+u+c)$ and $D_R=2(k+z+a_1+Q_*)$. After fixing the other
factors the normalized slopes $t/R,A_1/q_J$ lie near a quadratic with
relative error $O(2^{-g_R})$ by the middle identity of §2 of this note.
The bilinear determinant costs $2^{D_R}$ before the arc gain; its three
sufficient arc logs are $D_R/6,(D_R-g_R)/3,(D_R-2g_R)/2$. Here
$D_R=82,g_R=30$, so the single-error term needs $52/3>16$ **even if**
every arc cost one point. The strict deficit persists nearby by continuity
(compare to $a+b+z-s$ after paying $J,W,V,K,u,H,L$). Nor does completing
the reciprocal-square sum mod $t^2$ immediately help: for unit frequencies
at odd $t$, split $R=r_0+t r_1$, expand $R^{-2}$ to first order; the
inner sum forces a cubic congruence in $r_0$ and costs $t$ per surviving
class, already exponent eight before summing $t$. These tests give no
strict improvement at this ray; they do not rule one out. No speculative
R-ray determinant or cancellation estimate is used.

### [PROVED] A subcritical R-ray covering, not a point bound

In fact the determinant obstruction just computed can be beaten at the
**covering** stage. Write the ray as $\tau$ times its displayed vector,
and use $\tau=z/8$ in a neighborhood. Fix $J,W,V,K,u,H,L$. Set
$T=t/R$, $Z'=A_1/q_J$ and normalize each by its own dyadic product scale,
obtaining $s',v'$ of bounded size. Then
\[
 Z'=\frac{T^2}{(WV)^2}+\frac{(HuK)^2}{(R W V)^2 q_J},\qquad
 v'=c_*s'^2+O(2^{-g_R}),\qquad c_*\asymp 1.
\]
Indeed $Q_*=2(Z-j)$ is the log of $q_J$ to bounded error, by the
ordering of the two terms; $a_1-Q_*=2(z-k-w-y)$. Use all monomials
$s'^i v'^j$, $0\le i\le16$, $0\le j\le14$ (local indices). On each
interval in $s'$ of length $2^{-15.9\tau}$ expand in $x=s'-s'_0$
and $e=v'-c_*s'^2$. This is an exact polynomial expansion with bounded
coefficients. In a nonzero determinant term all 255 monomials $x^a e^b$
must be distinct. At the ray their weights in units $\tau/10$ are
$159a+300b$. The 255 smallest weights have multiplicities by $b$
\[
 (30,28,26,24,23,21,19,17,15,13,11,9,7,6,4,2)
\]
(count those at most 4698), and sum to $780459$. Restoring integer
columns $t^i R^{16-i} A_1^j q_J^{14-j}$ costs log at most
\[
 \tfrac{255}{2}\{16(z+k)+14(a_1+Q_*)\}+O(1)=780300\tau/10+O(1).
\]
Hence every maximal determinant vanishes for large $\tau$. Both the weight
margin and $15.9\tau<a+b+z-s$ are strict and persist near the ray:
the minimum over the finitely many distinct monomials in the expansion
is continuous. Small scales cost a constant. Each interval thus has a
polynomial-height bihomogeneous relation of bidegree $(16,14)$ by minors.

A component fixing $t/R$ fixes a primitive pair. Modulo $t^2$ the middle
identity in (12)'s table fixes $A_1$ since $(RWV,t)=1$; $a_1<2z$
near the ray. Conversely a fixed $A_1/q_J$ gives divisor-many scales since
$(A_1,q_J)\mid(HuK)^2$, then use the same Pell equation as in (12).
In either case $q_JJ^2=(EKV)^2+(DuW)^2$ recovers $D,E$ at divisor cost
by Gaussian factorization: each representation divides the fixed rational
integer in $\mathbb Z[i]$, with at most two primes above each prime and
four units. The congruence here does **not** require $A_1$ to be a unit.

**[OPEN]** For a mixed component the rank defect alone does not give a
uniform fiber bound. Even on the ray the saving in the number of intervals
is only $0.1\tau$ versus the budget $16\tau$. One needs total multiplicity
below that budget, not merely one equation on each interval. This result
is not an LP row.

## 5. [PROVED] Attack A: two simultaneous congruences

Keep $J,W,D,E,K,u,H,L$ fixed. There are $\preceq1$ choices of roots of
$-1$ modulo $J^2,W^2$. By §4 all divisions below are by units at the
indicated modulus, including $(J,W)=1$. The first two conditions of (9)
become
\[
 V\equiv i_J DuW/(EK)\pmod{J^2},\qquad
 tV\equiv i_W HuJ/E\pmod{W^2}.
\]
Write $V=V_*+J^2 n'$ in the first progression, then $n'$ lies in an
interval of length $O(2^{y-2j})$. In a subinterval translate $n'$ by an
integer so the new variable $x$ is small. With $Q=W^2$ the second condition
is exactly
\[
 (x+b_0)t\equiv C_0\pmod Q,\qquad (C_0,Q)=1,                         \tag{17}
\]
by division by $J^2$. One may take $b_0,C_0$ reduced modulo $Q$. There is
no assumption on their distribution.

### A short inverse lemma

For integer $d\ge1$ fixed, take $2d+1$ rows
\[
 (1,x,\ldots,x^{d-1},t,xt,\ldots,x^dt).
\]
For $i=d-1,\ldots,0$ replace the $x^{i+1}t$ column by itself plus $b_0$
times the $x^it$ column minus $C_0$ times the $x^i$ column. Descending
order keeps both source columns intact. Thus the original determinant is
divisible by $Q^d$, **including for composite $W$**. If $|x|\le H_*$,
$t\ll 2^z$, its absolute value is $\ll_d H_*^{d^2}2^{(d+1)z}$, because
the sums of the two runs of degrees add to $d^2$. Hence when
\[
 H_*^{d^2}2^{(d+1)z}\le c_d Q^d,\qquad
 H_*^{d(d+1)/2}\le c_d Q,                                         \tag{18}
\]
with sufficiently small positive $c_d$, every maximal determinant vanishes.
A polynomial-height relation $A(x)+tB'(x)=0$ of degrees at most $d-1,d$
exists by minors, also in rank-deficient cases.

We claim $\preceq1$ **distinct abscissae**. If $B'=0$ this is immediate.
Remove the common polynomial factor, setting aside its at most $d$ roots.
If the reduced denominator is nonconstant, it divides a fixed nonzero
integer at each remaining integral solution: clear rational coefficients
in the coprime relation and use the resultant Bézout identity. Polynomial
height follows by the bounded number of rational Euclidean divisions in
fixed degree and the Sylvester adjugate. Signed divisors and then the
root bound for a nonconstant polynomial suffice. This covers a zero
numerator as well by reduction to a constant denominator.

If the denominator is constant, $t$ is a polynomial of degree $\le d-1$.
On $d+1$ distinct remaining abscissae the determinant of
$(1,x,\ldots,x^{d-1},t)$ is zero. Multiply each row by $x+b_0$ and reduce
modulo $Q$. The last column is $C_0$ and the other columns are monic
successive degrees $1,\ldots,d$. Thus $Q$ divides
$\prod_{i<j}(x_j-x_i)$, nonzero and **strictly smaller** in absolute
value by the second part of (18). This contradiction does not require
any individual difference to be invertible. Each abscissa costs
$O(1+2^{z-2w})$ ordinates by (17). This proves the lemma, without any
pure-power or irreducibility assumption on the auxiliary relation.

Take $d=6$ and put $\alpha=(12w-7z)/36$, $\beta=4w/42$.
Partition into $O(1+2^{y-2j-\min(\alpha,\beta)})$ intervals of length
$c2^{\min(\alpha,\beta)}$ when this length is at least one, with $c$
small enough for (18). Otherwise use singletons, whose number is still
within this bound (also when $W=1$). The third condition in (9) can
only discard points. Recover $R$ by divisors of (8). Fixed parameters
cost $2^{B-z+j+w}$. This proves `inv6` on the **entire** cone:
\[
 \boxed{r\le j+w-z+\max(0,y-2j-\alpha,y-2j-\beta)+\max(0,z-2w).}    \tag{19}
\]
On A scaled to $r=5$ one has $10\le j\le11$,
$\alpha=(10+2j)/36$, $\beta=4(30-j)/42>\alpha$, $y-2j\ge3$,
$z-2w=-10$. Thus (19) gives $r\le5-\alpha\le5-5/6$ uniformly,
including all $l$ and boundary vertices. Continuity on $S=1$ gives a
strict saving in a relative neighborhood, not just on the unit slice.

### Why not count the available lattice positions as hits?

In the unit slice fixing $W,V$ and roots yields the two linear relations
$tV=i_W J\bmod W^2$, $tW=i_V P'\bmod V^2$, $P'=KJ$. The map onto the
two residue groups is surjective by varying $J,P'$ separately. Its kernel
has determinant $W^2V^2$ and $(P',J,t)$ is primitive since $(J,t)=1$.
At the first vertex the box volume has exponent 60 against determinant
exponent 90; this prohibits three independent short vectors by the
determinant bound but does not rule out one. Projecting to $(J,t)$ gives
$\preceq1+2^{j+z-2w}$ choices by primitive spacing, then $K$ is locked
modulo $V^2$ for unit $J$. On A this costs $w+y+\max(0,j+z-2w)=45$,
before the free $l$; the analogous unit-slice resultant lock also costs
$a_1+y=45$. Neither proves a saving by itself.

For comparison, Fourier completion of (17) involves complete sums of
$e_{W^2}(h C_0/V+b'V)$ over units, where $e_q(x)=\exp(2\pi i x/q)$.
Writing $V=v_0+Wv_1$ gives $V^{-1}=v_0^{-1}-Wv_1v_0^{-2}\bmod W^2$.
Summing over $v_1$ forces $b'v_0^2=h C_0\bmod W$ and costs $W$ per root.
For unit $h$ this is $\preceq W$; for nonunits one must allow the gcd:
if $(b',W)\ne(h,W)$ there are no roots, otherwise dividing by that gcd
costs at most the gcd in lifts times the unit-root bound. At the first
vertex even the unit estimate has exponent 20 against progression length
exponent 5. Cauchy on a single completed frequency vector also has a
concrete loss: for intervals of lengths $H,T\le Q$ and the inverse
permutation on units, transform the indicator of the image
of the first interval (map each allowed unit to $C_0/(x+b_0)$) and the
indicator of the second. Orthogonality and Cauchy bound the count by
$\sqrt{HT}$ (square sums of the two transforms at most $QH,QT$), here
exponent $35/2$. No average cancellation over moving $J,W$ is claimed.
The determinant instead uses the exact congruence before completion.

## 6. [PROVED] Certificate for the full bound

Use the zero-based row names of note 03 §9, in left-minus-right form.
Write $C_i$ for the three alternatives of (13), in order. Write $I_i$ for
(19) expanded in lexicographic order, **last index fastest**: choose one of
$0,y-2j-\alpha,y-2j-\beta$, then one of $0,z-2w$. Thus
$I_2=r+j-w-y+z+(12w-7z)/36$. In the table $U=\mathrm{resW}$,
$P_V=\mathrm{Pell}_V$. Keep all paths of note 03 §9 except the single
$J_0W_0V_0R_0$ leaf and the three $J_0W_0V_2D_i$ leaves. Their replacements
are below. The other nine bounds are at most $5/87$. This paper proof
does not need the Gaussian or extra R rows, even though they are included
in the full optimization.

|Prefix|Next row|Nonnegative combination|Bound on $r/S$|
|---|---|---|---:|
|$J_0W_0V_0R_0$|$I_0$|$2F+18J_0+23W_0+56V_0+29R_0+15I_0$|$4/47$|
|same|$I_1$|$16G+24F+20U+68J_0+75V_0+122I_1$|$1/285$|
|same|$I_2$|$G+89W_0+240V_0+87R_0+108I_2$|$23/262$|
|same|$I_3$|$2G+42J_0+4W_0+261V_0+216I_3$|$5/523$|
|same|$I_4$|$4F+610W_0+1567V_0+622R_0+630I_4$|$97/1143$|
|same|$I_5$|$8G+12F+10U+34J_0+1349V_0+1281I_5$|$-15/1337$|
|$J_0W_0V_2$|$C_0$|$11P_V+30V_2+15C_0$|$1/14$|
|same|$C_1$|$P_V+2V_2+C_1$|$0$|
|same|$C_2$|$2G+2\mathrm{P1}+4V_2+3C_2$|$0$|

Divide each combination by its positive $r$ coefficient and subtract
$r-cS$ for the last column $c$. Every remaining coefficient is nonnegative
and that of $r$ vanishes. In particular the largest row expands exactly to
\[
 524r-46S+134k+92a+64b+243u+h+l.                                   \tag{20}
\]
The disjunctions cover the actual boxes with the bounded slack of §5 of
note 03. There are finitely many fixed multipliers. Take the epsilon in
each individual estimate sufficiently small, keeping also the fixed
additive constants including those in (13) and (18). This gives
$r\le(23/262)S+O_\epsilon(1)+\epsilon\log_2 N$ without normalizing an
actual box, in particular when $S=0$. Now $2^S\asymp V_1V_2$ and
$2^B\asymp NU_1U_2/(V_1V_2)$. All splice factors are polynomially
bounded, so summing $O((1+\log N)^{11})$ refinements costs another
arbitrarily small epsilon. This proves the theorem, a gain of $9/2882$
in $\sigma_3$ over $10/11$.

## 7. [EXACT COMPUTATION] Optima, all equality sets and finite checks

Run `python3 -B scripts/lp_phase2.py` and `python3 -B scripts/verify_phase2.py`
from the repository root with assertions enabled. Only the standard library
and the two unchanged Phase 1 modules are needed. The following rows are
cumulative; ranks are of equality systems in the twelve coordinates, before
$S=1$. A face is the convex hull **after dividing each generator by its own
$S$**. A and B are exactly the three and two generators, respectively, in
note 03 §10. The union in the first two rows is not a convex hull across faces.

|Menu|$\max r/S$|$\sigma_3$|All equalities (rank)|
|---|---:|---:|---|
|Phase 1|$1/11$|$10/11$|A (9) and B (10)|
|add (12)|$1/11$|$10/11$|A (9) and B (10)|
|add (13)|$1/11$|$10/11$|A (9)|
|add (16)|$1/11$|$10/11$|A (9)|
|add (19)|$23/262$|$239/262$|one point (11)|

The sole final generator in order $(j,w,y,k,a,b,c,u,h,z,l,r)$ is
\[
 \boxed{(187,383,478,0,0,0,190,0,0,564,0,92)},\qquad S=1048.          \tag{21}
\]
Indeed (20) forces $k=a=b=u=h=l=0$ and all five positively weighted
rows to vanish. Then $r=j+w-y$, $c=2y-2w$, $6y=j+7w$,
$z=3j+3w-2y-c$ and $72j-72y+12w+29z=0$ give exactly (21) up to scale.
Feasibility is checked against **every** menu, not just these five rows.
The constraint $F$ is strictly negative there and fixes the sign.

On $j=0$ after (13) the answer is $1/14$ (saving $13/14$) on exactly
$(0,16,26,0,0,0,0,0,0,23,l,3)$, $0\le l\le4$. After (16), with or
without (19), it is $3/55$ (saving $52/55$) on exactly
$(0,45,65,0,0,0,13,0,0,46,l,6)$, $0\le l\le21$. Both have rank ten.
At the proposed Estermann direction $w=1,y=z=2,l=1$ and other logs zero,
(16) for $V$ gives $r\le1-3+5/3=-1/3$; that direction no longer obstructs
an above-one saving.

**How the exact checks exclude further faces.** The search uses note 03's
rational simplex. For each node it recomputes in unshifted coordinates
$\sum d_i L_i-r+vS$, checking $d_i\ge0$, coefficientwise nonnegativity,
and zero last coefficient. The shift used by the tableau therefore imposes
no restriction on free $r$ in the certificate. If $v$ exceeds the proposed
optimum it splits on **every** alternative of a violated disjunction. Strictly
lower leaves cannot contain equality. At each tied leaf every positive
multiplier row and every axis with positive surplus must vanish. For the
first section $j=0$ the linear span also implies $b+c=0$, checked by rank,
so nonnegativity forces both separately. The independent proposed rays
span the resulting common kernel by exact rank. For each ray a row is
strictly negative there and zero on the others, forcing its coefficient
nonnegative. Facet witnesses are $F,G,-l$ on A, $G,-l$ on B and both
section segments, and $F$ on (21). Conversely each disjunction has a
single alternative valid on **all** rays of the given face. The whole face
is therefore feasible. This last test matters for a nonconvex union.
The final full tree has 24 nodes and 18 leaves; the independent integer
combinations in §6 are checked separately.

**Finite audit.** The sample is exactly the Phase 1 sample
$2\le x_1<x_2<N_*\le112$ passing both strict tail tests: 9,401 words,
526 log boxes. A separate eight targeted words occupy seven boxes. The
verifier checks all eleven new row menus using rational powers by integer
comparison, reporting applicable boxes and the maximum ceiling of
$\log_2(\# / \text{raw envelope})$. A satisfied structural alternative of
(13) is not a numeric bound; 458 exhaustive boxes use its numeric part.
The regression ceilings allowed are eight bits per menu and four for the
combined bound; these fixed test tolerances are not asymptotic constants.
The observed menu maxima are all nonpositive. The augmented sample includes
three shared-$D,R$ cases, one with residual $R/g>1$, four with $(u,V)>1$,
and three excess valuations at removed primes. There is no even $v_1$;
two is tested locally, not by inventing an even admissible denominator.

Other checks include 38 prime powers, 107,359 Pell boxes, the conic column
scaling and all noise subsets, pullback ranks 6 and 10, the exceptional
cubic identity, both Gaussian charts and the bilinear expansion, 1,000
pure-cube witnesses, 16,202 primitive-pair/direction tests, the 255-column
weight sum, and seven nonzero modular determinants with their Vandermonde
reductions. These are finite checks, not substitutes for the proofs.

## 8. [OPEN] What still blocks the gate

At (21), $(a_1,a_2,B,X_1,X_2,n)=(368,938,754,570,855,1425)$. The progression length and interval width in logs are $y-2j=104$ and $\min(\alpha,\beta)=18$, leaving
86 in the interval count. Paying $J,W,K$ already costs 760; (19) thus
permits 846, exactly $B+92$. Even replacing the interval count by one
hit per fixed triple would still cost $B+6$. A strict $\sigma_3>1$ needs
fewer than $2^B$ by a power here, as well as control of other directions
including the R ray. One would need, for example, a genuine sparsity result
across the paid parameters using the third congruence, not just a better
fiber length. No matching lower count, smooth-cubic uniform estimate,
strict R-ray saving or decision of Erdős #282 is claimed. The gate is
closed; there is no long-chain note.
