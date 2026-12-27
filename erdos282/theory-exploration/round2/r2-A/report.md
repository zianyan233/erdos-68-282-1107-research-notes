<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# R2-A · Counting Gaussian cofactors instead of fixing \(A_1,K\)

**[PROVED — PAPER] Tier 2 passes, including the weighted occupied-arc test.**
On the closed neighborhood specified in §4, the sum of the T-A1 allowances
over actually occupied arcs, **including the sum over the paid parameters**,
is $\ll 2^{B-y/25}$. The same bound holds for the number of words.
The key is to fix neither $A_1$ nor $K$: fix the Gaussian cofactor of
$DWt+iJHK$ after removing the square over $V$. Its direction localizes
a *primitive* lattice vector much more sharply than the spacing of the
available directions. Its imaginary part after multiplication recovers
$JHK$; this is why there is no separate payment for $K$.

**[EXACT COMPUTATION]** In F units the new unweighted excess bound is
$-256823$. Even charging $D_0/12$ once **per point**, rather than once
per occupied arc, gives $-5588543/36$. These are leading upper exponents,
not measured counts.

**[OPEN]** Strict savings on the whole $j=0$ slice, on the full cone and
for tails reached from a prescribed seed are not established. See §5 for
the distinct outcomes. Each rigor tag below governs its paragraph or
display block, including any associated list or table.

## 1. Object, conventions and what is summed

**[PROVED — PAPER]** Use the increasing greedy terminal triples, minimal
square clearers and splice of [03 §§1,4–5](../../../notes/03-double-transfer-bound.md).
Write $N\le N_*<2N$ for the terminal scale and value. The coordinates are
$(j,w,y,k,a,b,c,u,h,z,l,r)$, the first eleven being base-two logs of
dyadic lower endpoints for $(J,W,V,R,D,E,K,u,H,t,L)$. Lowercase $u$
in an integer identity denotes the factor, not its log. Put
\[
\begin{aligned}
 v&=j+k+w,& U&=j+h+c,& e&=b+c+z,& P&=a+w+z,\\
 B&=h+l+a+e+u,& S&=v+y,& n&=k+l+b+P+y,\\
 X_1&=h+l+a+u+v,& X_2&=k+l+b+U+y,\\
 a_1&=2(e-v),& a_2&=2(P-y),& g&=P-U.
\end{aligned}
\]
Here $2^B\asymp M_1$, $2^n\asymp N$, $A_i\asymp2^{a_i}$ for $i=1,2$,
and $r=\log_2(\# /2^B)$ for a
nonempty refined box. The notation $\preceq$ allows $C_\epsilon N^\epsilon$
for each $\epsilon>0$. A log-count inequality is read with the corresponding
additive loss; structural scale comparisons allow bounded error. All
factors have polynomial height. A log zero on a limiting ray need not
impose the integer value one.

**[PROVED — PAPER]** In integer notation put $x=DWt$, $T=JHK$, $e_1=EKt$.
The relevant equations are
\[
 q_V V^2=x^2+T^2,\quad A_1(JRW)^2=e_1^2+u^2q_V,\quad
 W^2q_W=(EtV)^2+(HuJ)^2,\quad J^2q_J=(EKV)^2+(DuW)^2.       \tag{1}
\]
Here $q_V=A_2$ and the roots are $HLDuJRW,\ RLEJHKV,\ RLEDWtV$.
In particular $x>T$ by the last two root sizes. The two bases at each
modulus are units there, $J,W,V$ are pairwise coprime, and
$(x,T)=(E,u)=(K,D)=(t,H)=1$ by the splice. Retain these hypotheses;
no converse from local solutions to words is used. In the unit slice
$J=R=D=E=H=u=1$, the first two equations give
\[
 A_1=\frac{(Kt)^2+q_V}{W^2},\qquad
 K^2(t^2V^2+1)=W^2(A_1V^2-t^2).
\]
The product $q_Wq_V=(EDt^2)^2+A_1R^2H^2J^4$ follows by multiplication
and (1). It is a consistency test, not an additional independent
probability.

**[PROVED — PAPER]** For [T-A1 §3](../../track-A/report.md) put
\[
 \mathcal E=w+z+y-2(X_2-X_1)-2j,\quad \mu=2(n-X_2),\quad
 b_*=a_1+j+k-z,\quad
 \lambda=\max(2\mathcal E/9,(10\mathcal E-\mu)/36),\quad D_0=\mathcal E-3\lambda .
\]
In the active region in §4 use a common half-open mesh of length
$\asymp2^{-\lambda}$ in $\rho=(V/t)2^{z-y}\in[1/2,2]$, with the
small constant of T-A1. A label is
$\pi=(A_1,R,J,D,E,K,u,H,L)$. Let $I_\pi$ be the mesh cells hit by
at least one actual tuple of label $\pi$. Define
\[
 \mathscr W_{\rm ns}=2^{D_0/12}\sum_{\pi:\ A_1\ {\rm nonsquare}} |I_\pi|.
                                                               \tag{2}
\]
If the $J^2$-root split is also indexed, a tuple specifies its own
class. A bounded overlap also suffices. Every nonempty label-cell
incidence admits a representative, and different incidences need different
tuples. Thus bounding the entire count first and then charging the weight
is sufficient. This is **not** the assertion that an arc contains at
most one point. The square branch is treated separately in §3.

## 2. The joint count

### 2.1 Two-vector lemma

**[PROVED — PAPER]** Let $M^2\mid X^2+Y^2$ for integers $X>Y>0$,
$(XY,M)=1$, $2^m\le M<2^{m+1}$. Suppose $X\asymp2^p$, $Y\asymp2^q$,
with $Y/X\le 8\,2^{q-p}$ as for the product boxes here. Write
\[
 X+iY=\eta\beta^2,\qquad N_G\beta=M,\qquad N_G\eta=(X^2+Y^2)/M^2.
                                                               \tag{3}
\]
Such a lift exists with coprime real and imaginary coordinates of $\beta$.
Indeed $2\nmid M$ by reduction modulo four. In the Euclidean Gaussian
ring a rational prime $p_0\mid M$ cannot stay prime, since it divides
the norm but not both coordinates. Of its two conjugate factors only
one occurs in $X+iY$, and that one occurs to order at least
$2v_{p_0}(M)$. Take half the required order, $v_{p_0}(M)$, in $\beta$.
This proves primitivity without any squarefree assumption. Modulus one
uses a unit. The four unit choices are harmless.

**[PROVED — PAPER]** For **fixed $\eta$**, the total number of triples
$(M,X,Y)$ across the whole smaller-base range is
\[
                     \ll 1+2^{m+q-p}.                           \tag{4}
\]
To see this, take two lifts and set $\beta_1\bar\beta_2=d+if$,
$Q=N_G\eta$. The integer $f$ is a signed two-row determinant. Exactly,
\[
 d^2+f^2=M_1' M_2',\quad X_1'X_2'+Y_1'Y_2'=Q(d^2-f^2),\quad
 Y_1'X_2'-X_1'Y_2'=2Qdf ,
\]
where primes denote the two sample triples, not square clearers or log
forms. Positivity gives $2d^2>M_1'M_2'$. Also
$|Y_1'X_2'-X_1'Y_2'|\le 8\,2^{q-p}X_1'X_2'\le
8\,2^{q-p}Q M_1'M_2'$. Hence
\[
                  |f| <16\,2^{m+q-p}.                          \tag{5}
\]
When $p-q-m\ge4$, $f=0$; primitive parallel vectors differ only by
sign and give the **same** triple. In general use the two charts
dividing by a coordinate of largest modulus. For two directions in one
chart the slope difference is $|f|$ divided by the product of the pivots,
which is between $2^{m-1}$ and $2^{m+1}$. The diameter is
$O(2^{q-p})$ and distinct slopes are spaced by at least $2^{-m-1}$.
This proves (4), including ties and axis directions.

**[PROVED — PAPER]** The number of cofactors is $\ll 2^{2(p-m)}$:
they are lattice points in a disk of radius $O(2^{p-m})$, which on
occupied boxes is bounded below up to constants. Alternatively each
fixed positive norm $Q$ gives at most $4\tau(Q)$ choices, by Gaussian
factorization (each split prime exponent is distributed between its two
factors; inert and ramified primes have at most one choice). Thus for a
specified subset of norms one may replace the disk price by its
cardinality up to divisor loss. The fixed object is the **cofactor**,
not a moving modulus assumed common to different rows.

### 2.2 Reconstruction, with both square tests retained

**[PROVED — PAPER]** Apply (3)–(5) to $(M,X,Y)=(V,x,T)$. The resulting
bound for the whole box is
\[
 \boxed{\quad r\ \le\ R_V:=l+a_2-B+[y-g]_+ +[b+u-2(j+w)]_+,\qquad
 [d]_+=\max(0,d).\quad}                                        \tag{6}
\]
More precisely, restricting $q_V$ to any finite set $\mathcal Q$ costs
at most
\[
 \#\ \preceq\ |\mathcal Q|\,2^{l+[y-g]_+ +[b+u-2(j+w)]_+}.        \tag{7}
\]
These are bounds **summed over $A_1$ and $K$**. In the proof:

1. **[PROVED — PAPER]** Choose $\eta$, then a primitive direction as
   in (4). Up to sign this fixes $\beta$, hence $V,x,T$. Split
   $x=DWt$ and $T=JHK$ in divisor-many ways. In particular $K$ is
   recovered, not selected from a range of length $2^c$.
2. **[PROVED — PAPER]** For each split the last two congruences of (1)
   force $(E/u)^2$ to be $-\big(\frac{DW}{KV}\big)^2\bmod J^2$ and
   $-\big(\frac{HJ}{tV}\big)^2\bmod W^2$. All divisions are by units
   at the indicated modulus; modulus one is vacuous. The root bound
   and CRT in 03 §2 leave divisor-many slope classes modulo $(JW)^2$.
   Distinct primitive pairs in one class have nonzero determinant
   divisible by $(JW)^2$. Their $E/u$ slopes have range
   $O(2^{b-u})$ and spacing $\gg (JW)^2 2^{-2u}$, proving the second
   positive part in (6). In the unit slice just test $W^2\mid t^2V^2+1$
   on each split. The gain there already holds for a containing set
   before this filter; it does not require cancellation between roots.
3. **[PROVED — PAPER]** Now $R^2$ divides the known positive
   $e_1^2+u^2q_V$ and $A_1$ is forced by (1). Pay $O(2^l)$ for $L$;
   all three roots are determined. Discard any failures of the full
   splice, minimality or greediness. This proves (6) and (7).

**[PROVED — PAPER]** The other two orientations give the same rule
$l+2(p-m)-B+[m+q-p]_+ +[T_0-2(j+w+y-m)]_+$ with the following data.
No content assumption on $X,Y$ beyond their local units is needed.
The last primitive ratio is locked by the other two unit sums exactly
as in [03 §6](../../../notes/03-double-transfer-bound.md).

|modulus|$(m,p,q)$|remaining ratio|$T_0$|
|---|---|---|---|
|$V$|$(y,P,U)$|$E/u$|$b+u$|
|$W$|$(w,b+y+z,h+u+j)$|$K/D$|$c+a$|
|$J$|$(j,b+c+y,a+u+w)$|$t/H$|$z+h$|

**[PROVED — PAPER] Independent check without Gaussian integers.**
For fixed $q_V$, $x/V$ is reduced and
\[
 0<\sqrt{q_V}-x/V=\frac{T^2}{V^2(\sqrt{q_V}+x/V)}
                  \ll 2^{2U-P-y}.
\]
Spacing $\gg2^{-2y}$ gives $O(1+2^{y+2U-P})$ fractions. Each fixes
$x,V$ and then the positive $T$. This proves the weaker version of
(6) with $[y+2U-P]_+$ replacing $[y-g]_+$. Even this version crosses
the gate; the Gaussian determinant avoids the extra $U$ in the floor.


## 3. Evaluation at F and arc occupancy

**[PROVED — PAPER]** All exponents in this section are in ray units:
on scaling the displayed log vector by $\tau>0$, multiply every stated
log cost by $\tau$. In particular $2^{2306048}$ below stands for
$2^{2306048\tau}$, not a bound independent of height.

**[EXACT COMPUTATION]** At $(w,y,c,z)=(1978537,2804050,584334,1978537)$,
$j=k=a=b=u=h=0$, $0\le l\le841157$, the following entries are
independent of $l$:

|quantity|value|
|---|---:|
|$P,\ U,\ g,\ g-y$|$3957074,\ 584334,\ 3372740,\ 568690$|
|$a_1,\ a_2,\ B-l$|$1168668,\ 2306048,\ 2562871$|
|$\mathcal E,\ \mu,\ b_*$|$3941430,\ 6745480,\ -809869$|
|$\lambda,\ D_0$|$8167205/9,\ 3657085/3$|
|$b_*+\lambda,\ b_*+\lambda+D_0/12$|$878384/9,\ 2390207/12$|
|$R_V$, rational-only excess|$-256823,\ -241179$|
|$R_V+D_0/12$|$-5588543/36$|

**[PROVED — PAPER]** In particular after removing $2^l$ the count
costs at most $2^{2306048}$ up to the allowed loss, rather than paying
for every label on every arc. The exponent saving relative to the old
weighted price is
\[
 (b_*+\lambda)-R_V=\frac{3189791}{9}>\frac{2390207}{12}.
\]
The $D_0/12$ terms cancel in this price comparison, not in the final
weighted excess. The old relaxed
Fejér diagonal still costs $5366921/2>2562871$ by [T-A §4](../../track-A/report.md);
(6) never estimates that second moment.

**[PROVED — PAPER]** More explicitly, in the unit slice fix $L$ and
let $m_I$ count the distinct nonsquare $(A_1,K)$ occupying cell $I$.
For **any** block $\mathcal I$ of the common mesh, and any $H_0>0$,
\[
 \sum_{I\in\mathcal I}m_I\preceq
 \min\{|\mathcal I|\,2^{1753002},2^{2306048}\},\qquad
 \#\{I:m_I\ge H_0\}\preceq 2^{2306048}/H_0 .
\]
The first term just counts all labels, the second injects incidences
into tuples. For labels witnessed with $q_V\in\mathcal Q$ the second
term may also be replaced by $|\mathcal Q|$ by (7). Over the whole
mesh the mean is $\preceq 2^{12587227/9}$, versus $2^{1753002}$ for
the unrestricted label rectangle. This is an aggregate sparsity result;
it does not assert the mean bound on each particular cell.

**[PROVED — PAPER] Square branch.** If $A_1=s_1^2$, then
$d=s_1JRW-e_1$ is a positive integer by (1), so
\[
               q_V u^2=d(2e_1+d)\ \ge\ 2e_1+1.                 \tag{8}
\]
Consequently $e-a_2-2u\le O(1)$ is necessary. At F the left side is
$256823$ in ray units. Thus this branch is absent at sufficiently
large scales, not merely cheaper. The T-A1 square-plane price would
already give excess $-80393$. At bounded scales (6) counts squares too;
even charging them the same mesh weight does not hurt the estimate.
There is no assertion of universal nonsplitting.

**[EXACT COMPUTATION]** The genuine test $(t,W,V,K)=(14,5,13,1)$ gives
$(A_1,q_W,q_V)=(9,1325,29)$, roots $(5,13,910)$ and equality in (8).
With $L'=13W-5V-t$, $Q'=3WV+tL'$,
$G'=-6WVL'-t(W^2+V^2+L'^2)$ the polynomial identity is
$9W^2V^2-t^2(W^2+V^2)-Q'^2=tG'$. Here $G'=0,\ Q'=-1$.
The quadratic multiples of the three partial derivatives of $G'$ span
all 15 quartics, by exact rank. **[PROVED — PAPER]** A common
projective zero would annihilate every quartic, which is impossible;
the split example really is smooth.

## 4. A closed tube, not just the unit ray

**[PROVED — PAPER]** Normalize the eleven scale coordinates by setting
$y=2804050$ (multiply by $2804050/y$ for $y>0$). Take the nonnegative
closed sup-norm tube of radius **1000** about the entire normalized F
segment, intersected with the structural region. The free count
coordinate is not part of the tube. This is compact and contains a
relative neighborhood including both endpoints. For a linear form $f$
a lower bound on the tube is the smaller endpoint value minus
$1000\|f\|_1$. This test also works before intersecting the structural
region, so bounded log discrepancies at its boundary cause no problem.

**[EXACT COMPUTATION]** The verifier checks positive lower bounds for
$\mathcal E$, $43\mu-70\mathcal E$, $2\mathcal E-\mu$, $D_0$,
$g-y$, $2(j+w)-b-u$ and $3y-n$. The active width throughout is
$\lambda=(10\mathcal E-\mu)/36$; it also exceeds $(10\mathcal E-2\mu)/29$.
With $C=l+a_2-B$ the following conservative margins use the full
coefficient norm, even counting the fixed $y$ coordinate:

|form|certified lower bound in normalized units|
|---|---:|
|$e-a_2-2u$|$245823$|
|$-C-y/12$|$26471/2$|
|$-C-D_0/12-y/20$|$174553/36$|

**[PROVED — PAPER]** Thus $R_V=C$ there and the square branch is
eventually empty uniformly. Rescale by homogeneity. For the actual count
and the nonsquare sum (2), respectively, we obtain
\[
          \#\preceq 2^{B-y/12},\qquad
          \mathscr W_{\rm ns}\preceq 2^{B-y/20}.
\]
Because $n<3y$, taking for instance $\epsilon=1/600$ leaves
$1/20-3/600>1/25$, absorbing constants and any polylogarithmic box
loss at large scale. This proves the claimed fixed $\delta$ with
room to spare. The argument keeps the full $L$ cost and also permits
all the other factors to move.

## 5. Five different conclusions

**[EXACT COMPUTATION]** Coordinate order is that of §1. The tests use
the rows of 03–05, original T-A1 and the two-error variant **before**
applying (6). For each original row they check its inequality, and for
each OR they require at least one valid alternative, including guards.
Here are the witnesses and a replacement on the slice:

~~~text
shift   (0,3208251,4584950,0,0,0,995236,0,0,3208251,1535619,381463)
k>0     (0,13,19,1,0,0,4,0,0,14,0,1)
new j0  (0,13,18,0,0,0,3,0,0,14,0,1)
full    (22610,53740,66465,0,0,0,25450,0,0,71533,0,9885)
small   (0,45480882,65711170,0,0,0,2510153,0,0,54837458,0,0)
~~~

**[EXACT COMPUTATION]** The last column compares the given $r$ to the
new ceiling, not to the old objective. Both positive parts in (6)
vanish on every row of this table.

|witness|$B-l$|$a_2$|$g-y$|$R_V$|$r/S$|test|
|---|---:|---:|---:|---:|---:|---|
|shift|4203487|3663104|836316|−540383|$381463/7793201$|cut|
|$k>0$|18|16|4|−2|$1/33$|cut|
|new $j=0$|17|18|6|1|$1/31$|survives|
|full|96983|117616|10748|20633|$659/9521$|survives|
|small|57347611|69214340|32097017|11866729|$0$|survives|

1. **[PROVED — PAPER] Single F ray.** At $l=0$ the unweighted and
   weighted excess bounds are strictly negative as in §3.
2. **[PROVED — PAPER] Compact neighborhood.** The same strict gate
   holds throughout §4, not just after imposing $j=k=0$.
3. **[OPEN] Whole $j=0$ slice.** **[EXACT COMPUTATION]** Both requested
   positive witnesses are removed. The replacement with $r/S=1/31$
   survives even the two rotated rows, whose ceilings are $21,25$.
   Thus the enlarged menu does not prove strict negativity on the slice.
4. **[OPEN] Full cone.** **[EXACT COMPUTATION]** The full and small
   witnesses survive the rotated rows too, with ceilings $(71533,41627)$
   and $(92787881,79095035)$ respectively. The positive full witness
   and the zero-excess small-clearer witness test different objectives.
   None of the feasible log vectors is an integer lower bound.
5. **[OPEN] Fixed original seed.** **[PROVED — PAPER]** The
   [T-C2 §4.4](../../track-C/report.md) lifted-menu gap persists even
   with (6) and its rotations, by the attachment below. A count over
   arbitrary terminal triples neither certifies nor rules out a specified
   earlier orbit.

### Why the lift still fails as a certificate

**[PROVED — PAPER]** Here $R$ denotes length, not the splice factor.
For the specific structural, adjacent-Pell and terminal-triple menu of
T-C2, let $\theta_{\rm lift}(R)$ denote its no-saving edge after adding
the rows just tested to the terminal triple. Write
$\theta_*=57347611/166029510$. Then
\[
 2^{1-R}\ \le\ \theta_{\rm lift}(R)
 \le\ \frac{2\theta_*}{2^{R-3}+1},\qquad
 \frac{\theta_{\rm lift}(R)}{3(2/3)^R}
 \le \frac{16\theta_*}{3}(3/4)^R <1\quad (R\ge3).                \tag{9}
\]
The lower bound follows by iterating $m_{i+1}\le2m_i$ for the log
clearers. For the upper witness start at log clearer and log count one.
Take $R-3$ prefix cuts with $\log d_i=\log u_i=0$,
$X_i=m_i-1/2$, $m_{i+1}=2m_i-1/2$. They reach
$H'=(2^{R-3}+1)/2$. Attach the small ray scaled by $H'/57347611$,
with suffix log count $H'$. Its $3w=2(c+y)$, $4w>3B$, $3X_2<2n$,
and $\min(a_1+a_2,c+a_2)\ge B$ give the internal spacing and prices.
At the join the preceding root log is $H'/2-1/4$ if there is a prefix;
the first suffix root exceeds $3H'/4$. The incoming suffix deficit
$m_i-X_i$ is below $H'/4$, so the numerator fits the preceding
positive-sum maximum. Each prefix price pays at least one from its own
twice-deficit. The suffix price permits count one since $H'\ge1$.
The final log is $H'/\theta_*$, proving (9).

**[PROVED — PAPER]** Hence this **menu edge** is $\Theta(2^{-R})$.
The competing prefix exponent on a spaced trace is
$\sum_{h\ge R}(2/3)^h=3(2/3)^R$, apart from the initial clearer and
accumulated constant factors (T-C §4.4). This mismatch is not a theorem
about all fixed-length methods or the true support of a particular seed.
It is a reason to seek a relation at the shared cut rather than to
interpret a small change of a three-term optimum as reachability.


## 6. Independent check of the two-error extension (context only)

**[PROVED — PAPER]** Keep [T-A1 §§3.1–3.4](../../track-A/report.md)
and the [audit §3](../../redteam-audit/report.md) change of guard.
Outside $2\mu\le3\mathcal E+O(1)$ and with $\mathcal E>0$, add the
third width $(10\mathcal E-2\mu)/29$ to the maximum in §1. In the
tangent-subtracted cubic determinant the six noisy columns can lose one
vertical factor, leaving at least the sorted extra arc powers
$0,1,1,2,2,2$. With $i$ errors the smooth minor contributes
$\binom{10-i}{2}$ more powers, so the full list is
$(45,36,29,23,19,16,14)$. For $t'=\mu/\mathcal E$ and
$\lambda'=\lambda_{\rm extended}/\mathcal E$ the required comparisons
are $s_i\lambda'+it'\ge10$. They are affine on each piece with endpoints
$3/2,70/43,2$ and nondecreasing on the final constant-width piece.
The same checks give $2\lambda'<t'$, $3\lambda'<1$ and $t'>2/3$,
so the three-row minor and square-plane arguments still apply.
The nonpositive $\mathcal E$ case uses the unchanged constant-arc
argument. This imports T-A1's component and curve counts, not an
assumption that every auxiliary curve is smooth. The additional count
alternative is exactly
\[
             r\le b_*+\mathcal E/12+3(10\mathcal E-2\mu)/116 .
\]

**[EXACT COMPUTATION]** At the old small ray
$(0,1002486,1448398,0,0,0,55331,0,0,1190582,0,0)$ the old four
count rows and guard, left minus right, are
$(703728,43983,184783/8,67495,-883218)$. The guard alone admits it.
The new minimum violation is $651438/29$. At the small witness of §5
the new count row is tight and the new guard fails. The verifier
reconstructs the two-error minimum $B/n$ for $r\ge0$, $n>0$:
\[
        \theta_*=\frac{57347611}{166029510},\qquad
        97\ \text{nodes},\quad 87\ \text{leaves},\quad
        \max d_{-r}=7095/53 .
\]
A feasible equality witness is tested separately. The same witness
survives (6), so the present joint gain does **not** raise this threshold.

**[PROVED — PAPER]** For clarity, the verifier uses a shifted simplex
only to find certificates. At each node for normalized objective $-B$
it verifies in the original coordinates
$\sum_i d_i L_i+v n+B=s_0$, with $L_i\le0$ the selected rows,
$d_i\ge0$, $s_0$ coefficientwise nonnegative and $(s_0)_r=0$.
A leaf has $v\le-\theta_*$; otherwise every alternative of one
violated OR is explored. This proves the lower bound on the minimum.
Moving the artificial $-r$ row back gives
$d_{-r}r\le B-\theta_* n$ up to the allowed losses. As in
[05 §8](../../../notes/05-phase3-lattice-inverse.md), the finite tree
gives a count saving for **strict** caps below the threshold; it gives
no such conclusion at equality. This is an audit of an existing menu,
not the Tier 2 argument.

## 7. Regression ledger and reproduction

**[EXACT COMPUTATION]** From the lab root, with assertions enabled:

~~~sh
python3 -B theory-exploration/round2/r2-A/verify_r2_a.py
~~~

**[EXACT COMPUTATION]** The self-contained verifier uses only standard
library integer and rational arithmetic, no network, data files or
project imports. It checks polynomial coefficients for the two-vector
and radial identities, determinant budgets, tube margins, the witness
rows, the threshold tree and the lifted construction for $3\le R\le80$.
The finite checks are separate from the paper proof:

- **[EXACT COMPUTATION]** With odd $1\le V\le96$, $2\le x\le256$,
  $1\le T\le64$, $T<x$, $(x,T)=(xT,V)=1$, direct divisibility gives
  9607 lifts in the canonical quadrant, 2 same-cofactor pairs in common
  dyadic bins, and 1622 fibers passing the sufficient thinness test.
  The verifier also reconstructs 9401 greedy triples with all roots in
  $[2,112]$ and three larger controls, checking both square conditions,
  the units, the product relation and (8) whenever applicable.
- **[EXACT COMPUTATION]** [02](../../../notes/02-sublinear-families-and-a2-audit.md):
  29 twice-cubic negative-Pell members, including $19^2\mid d$ and the
  smaller multiplier $6b/19$ at member 29; 500 quintic members with
  the corrected class $50\bmod59$; three cross-prime words. Also 32
  odd-power solutions of $x^2-2V^2=-1$, and 15 growing-ladder tests
  from [T-C §4.5](../../track-C/report.md).
- **[EXACT COMPUTATION]** The dense family uses 35 examples, lengths
  3 through 7, with $q=F_0+25i+7$, $0\le i<7$, where $F_0$ is the
  final prefix root. The condition that $q$ be sufficiently large
  matters: $q=7$ fails the strict interval at $625$ in
  $(5,25,625,4375)$.

**[PROVED — PAPER]** The dense obstruction is not inferred from that
sample. For a fixed prefix $5,25,\ldots,F_0$ formed by repeated
squaring, the tail after any prefix digit $x$ in the infinite squaring
sequence is at most $x^{-4}/(1-x^{-4})<2x^{-3}$, inside the greedy
gap. Appending $F_0q$ with $q\ge F_0$ preserves this bound. Over
$(F_0q)^2$ the numerator is $1+q^2 A$ where
$A=\sum_{x\ {\rm in\ prefix}}(F_0/x)^2\equiv1\bmod25$.
For $q\equiv7\bmod25$ this numerator is divisible by 25 and coprime
to $q$, giving $q\mid M_1\mid F_0q/5$. There are $\gg_R N$ such
words with $N\le F_0q<2N$, $M_1<N$, $M_1\asymp_R N$. One of boundedly
many dyadic clearer slices therefore has no power saving at $\theta=1$.
This is a genuine counting obstruction at that cap, not a lower bound
on F or evidence of reachability from any one seed.

**[OPEN]** The remaining issue for the enlarged three-term menu is not
the cost on F. At the replacement slice witness the cofactor price
alone is already $18$ against a budget of $17$. A further step there
would have to exploit which cofactors survive reconstruction or use
a different count. The verifier does not certify the existence of
integer families on any of the surviving log rays.

