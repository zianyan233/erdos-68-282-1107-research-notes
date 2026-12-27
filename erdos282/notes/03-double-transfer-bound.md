# 03 · Two backward transfers: a uniform 10/11 bound

**[PROVED]** For the increasing terminal triples defined below,
\[
 \boxed{\#\mathcal T_3\ll_\epsilon
     N^{1+\epsilon}\frac{U_1U_2}{(V_1V_2)^{10/11}}.}
\]
**[EXACT COMPUTATION]** The exponent is the exact optimum of the
piecewise-linear **upper-bound system in this note**. Its optimum set is
a triangle and a segment, not just one ray.
**[OPEN]** No matching lower count on actual words, no uniform exponent
above one, and no counterexample to all such exponents is proved. In
particular this is not an unconditional decision of the squares variant.

Section labels apply to all statements and calculations in their sections.
The proof uses no numerical optimizer, conjecture or formalization.

## 1. [PROVED] What is counted; minimal square coordinates

Use increasing positive integer roots, $x_1<\cdots<x_R=N_*$,
$r_i=\sum_{j=i}^R x_j^{-2}$, and
$x_i^{-2}\le r_i<(x_i-1)^{-2}$ for $x_i\ge2$. A root one, if allowed,
has no upper endpoint and is harmless for fixed length ($r_i\le R$).
We count distinct root tuples, not possible prefixes. For the theorem
$R=3$, $N\le N_*<2N$, and $U_i\le u_i<2U_i$, $V_i\le v_i<2V_i$;
additional dyadic restrictions may be imposed. Hereafter a terminal
**value** is also written $N$ in exact identities. Scales are powers of two
with nonnegative integer exponents, half-open at the upper end. The last
root is terminal, so $A_R=1,M_R=N$. For $x\ge2$,
\[
 x^3((x-1)^{-2}-x^{-2})=x(2x-1)/(x-1)^2\le6.
\]
Thus $x_i^3<6x_{i+1}^2$ and $1\le r_i x_i^2\le4$ (also for a
root one in a triple). No assertion that every small greedy word must
be strictly increasing is needed.

For reduced denominator $B_i$ let $M_i=\prod p^{\lceil v_p(B_i)/2\rceil}$
and $A_i=M_i^2r_i$. Precisely the multiples of $M_i$ clear $r_i$
when squared; equivalently, minimality of a representation means
$p\mid M_i\Rightarrow p^2\nmid A_i$, **not** $(A_i,M_i)=1$.
By $r_i=x_i^{-2}+r_{i+1}$ the lcm of any two of $M_i,M_{i+1},x_i$
clears the third and so all three pairwise lcms coincide.
At each prime the largest valuation occurs at least twice. Set
\[
 f=(M_i,M_{i+1}),\quad u_i=M_i/f,\quad v_i=M_{i+1}/f,\quad
 d_i=x_i/(u_iv_i),\quad e_i=f/d_i .
\]
Indeed, if the first two valuations differ then the root valuation
is their maximum, and the $d_i$ valuation is their minimum; if they
agree the root valuation is at most that common value and both
$u_i,v_i$ have valuation zero. This proves integrality and uniqueness
under $(u_i,v_i)=1$, and gives
\[
 M_i=d_ie_iu_i,\quad M_{i+1}=d_ie_iv_i,\quad x_i=d_iu_iv_i,
 \qquad A_iv_i^2=e_i^2+A_{i+1}u_i^2.                     \tag{1}
\]
If $p\mid(e_i,u_i)$ then $p^2\mid A_i$; if $p\mid(e_i,v_i)$
then $p^2\mid A_{i+1}$. Both contradict minimality. A prime of
$(A_{i+1},v_i)$ would divide $e_i$. Thus
$(e_i,u_iv_i)=(A_{i+1},v_i)=1$. Also
$\prod_{i<R}(v_i/u_i)=N/M_1$. Every variable has polynomial size
since $M_i\mid\operatorname{lcm}_{j\ge i}x_j$ and length is fixed.

Write $\preceq$ for an upper bound with a factor $C_\epsilon N^\epsilon$
for every $\epsilon>0$. A fixed number of these losses and powers of
$\log(2N)$ can be absorbed by taking smaller exponents. For any fixed
$C$ and $n\le N^C$, $\tau(n)=N^{o(1)}$: for sufficiently large primes
$e+1\le2^e\le p^{\delta e}$, and the finite remaining primes each cost
at most $\sup_e(e+1)p^{-\delta e}<\infty$ in addition. Take $\delta$
arbitrarily small. Splits into a fixed number of factors cost a fixed
power of $\tau(n)$; restrictions on their gcds only reduce the count.

## 2. [PROVED] Uniform arithmetic lemmas

### Roots and slopes

At odd $p$ a unit square has at most two roots modulo $p$, and a root
$x$ lifts uniquely from $p^m$ to $p^{m+1}$ by solving the linear
equation with coefficient $2x$ for the next digit. At two the bounds
for exponents one and two are one and two. For $m\ge3$, divide by one
unit root, if present. For $s^2=1\bmod2^m$ one of $s-1,s+1$ has
valuation one and the other has valuation at least $m-1$; this gives
at most four classes, including the cases $s=\pm1$. CRT therefore
costs at most $4\cdot2^{\omega(n)}\preceq1$ classes for a unit square
modulo any polynomial-size $n$. Modulus one has one class.
For a sum of two unit squares divisible by $m^2$, $m$ must be odd:
the sum is $2\bmod4$ if $m$ is even. In a triple even $v_1$ is
also impossible: $V=v_2$ is odd, $A_2\equiv e_2^2+u_2^2\bmod4$
is not three, whereas even $v_1$ would require three by (1).

For coprime positive $(x,y)$ with $x\asymp X,y\asymp Y$ and
$x\equiv c y\bmod q$, two distinct fractions differ by
$\gg q/Y^2$ since the cross determinant is nonzero and divisible by
$q$. An interval of length $O(X/Y)$ therefore contains
$O(1+XY/q)$ such pairs per class. For nonprimitive pairs with content
at most $G$ **coprime to the modulus**, sum the primitive bound at
$X/g,Y/g$ over $g\le G$ to get $O(G+XY/q)$, since
$\sum g^{-2}\le2$. This argument needs no distribution of roots.

### The ideal count used below, including uniformity in the field

Here are details to make the norm arguments independent of class numbers
or a unique-factorization assumption on elements. In a number field of
fixed degree $n$ let $\mathcal O$ be the algebraic integers. It is a free
abelian group of rank $n$: take a rational basis of algebraic integers
(clear denominators in minimal polynomials), and note that the integral
trace pairings with this basis put $\mathcal O$ inside its trace-dual
lattice. The trace matrix is nonsingular: for any nonzero $x$ the
pairing with $1/x$ is $n$. The trace of an algebraic integer is integral
by its monic polynomial and conjugates. The basic integrality facts here
follow from the finite-module test: finitely many integral generators
span a finite $\mathbb Z$-module as a ring by reducing their powers;
multiplication preserving a nonzero finite free integer module satisfies
its monic characteristic polynomial. This also proves closure under
sums and products and transitivity of integrality.

For completeness, nonzero ideals have finite index (they contain a
nonzero principal ideal, of index the absolute determinant of multiplication,
i.e. absolute field norm). Increasing ideal chains thus stabilize, and
nonzero prime ideals are maximal by finiteness of their quotient domains.
Every nonzero proper ideal contains a product of nonzero prime ideals:
a maximal counterexample would not be prime; adjoining two elements
outside it whose product is inside gives two strictly larger ideals
whose product lies inside, a contradiction. Allow the empty product
for the unit ideal.

For a nonzero prime $P$ and $0\ne a\in P$, take a shortest prime product
inside $(a)$. Some factor equals $P$ by primality and maximality;
the other factors have a product containing some $b\notin(a)$.
Then $b/a\notin\mathcal O$ but $(b/a)P\subset\mathcal O$.
So $P^{-1}=\{x:xP\subset\mathcal O\}$ strictly contains $\mathcal O$.
The ideal $PP^{-1}$ contains $P$ and cannot equal $P$, since otherwise
$b/a$ preserves the full lattice $P$ and is integral. Thus $PP^{-1}=\mathcal O$.
For any ideal $I\subset P$, $I\ne0$, the integral ideal $IP^{-1}$
strictly contains $I$ by the same lattice argument. Iteration factors
$I$; primality and cancellation give uniqueness. Indices multiply:
for invertible $I$, write $1=\sum a_i b_i$ with $a_i\in I,b_i\in I^{-1}$.
Some $ab$ is nonzero mod $P$; scaling $b$ makes $ab\equiv1\bmod P$.
Then $x\equiv a(bx)\bmod PI$ for $x\in I$, with $a\notin PI$.
Thus $I/PI$ is one-dimensional over $\mathcal O/P$; iterate.

Over a rational prime $p$ there are at most $n$ primes, each of index
$p^f$, $f\ge1$, by factoring $(p)$ of index $p^n$. Hence at most
$\tau(m)^n$ ideals have index $m$, including ramified and inert cases.
Also at most $\tau(m^n)^n$ ideals divide $(m)$ (their prime exponents
are bounded by those of $m^n$ above each rational prime).
All bounds are uniform for bounded degree.

### Dyadic Pell fibers, both discriminant types

For fixed positive integers $h,m$ of polynomial size there are
$\preceq1$ positive solutions
\[
                 x^2-hy^2=-m                                         \tag{2}
\]
in polynomial-size dyadic intervals for $x,y$. For $h=s^2$ use
$(sy-x)(sy+x)=m$ with positive factors; parity and divisibility
only discard choices. Otherwise in the **full** integer ring of
$\mathbb Q(\sqrt h)$, even if $h$ has a large square factor,
$x+y\sqrt h$ generates an ideal of index $m$. The preceding count
applies. Two generators of the same ideal differ by a unit of norm
one, positive in both embeddings for these signs. If its first value
is $\rho>1$, its integral trace $\rho+\rho^{-1}>2$ is at least three.
Thus $\rho\ge(3+\sqrt5)/2$. More explicitly, logarithms of the first
values form an additive subgroup with this positive gap in logarithmic
units. If nontrivial it has a least positive element (discreteness),
and division with remainder makes every log its integer multiple.
This is the totally positive fundamental-unit spacing, uniformly
bounded away from zero; no upper bound for the regulator is used.
The values $x+y\sqrt h$ in one factor-two box differ by a factor
strictly less than two, hence at most one per ideal. Fixed-factor
product intervals require only boundedly many dyadic boxes.
No coprimality between $h$ and $m$ was assumed.

### A binary-form lemma for the determinant step

For a homogeneous integral binary form $f$ of bounded degree $d$,
polynomial coefficients and at least two distinct projective zeros
over $\mathbb C$, the equation $f(s,t)=b\ne0$ with polynomial-size
integers $s,t,b$ has $\preceq1$ solutions. By a bounded unimodular
substitution with first column $(1,i)$ for some $0\le i\le d$, arrange
$a=f(1,0)\ne0$. In the splitting field (degree at most $d!$, by adjoining
successive roots), write $f=a\prod(s-\alpha_i t)$. Each $a\alpha_i$
is integral by substituting in the defining polynomial, and all
conjugates have polynomial size by the elementary root bound
$1+\max_{i<d}|a_i/a|$ (use a geometric series). Hence
\[
             \prod_i(as-a\alpha_i t)=a^{d-1} b .
\]
Each factor generates an ideal dividing this fixed nonzero integer.
There are $\preceq1$ possible ideals. In each, the generators under
consideration have conjugate absolute values between $N^{-O(1)}$
and $N^{O(1)}$ up to constants, by the nonzero integral norm and
the upper bounds. Sort all absolute values into dyadic bins, costing
$O((1+\log N)^{d!})$. In a common bin, the quotient by a fixed
generator is an algebraic integer (a unit) all of whose conjugates
have modulus at most two. There are only boundedly many such numbers
in bounded degree: bound the integer coefficients of the monic
minimal polynomial by elementary symmetric sums. Thus two factors
with distinct roots take only $\preceq1$ pairs of values; their
linear independence determines $s,t$. This includes reducible and
repeated-root forms except a single pure power.

## 3. [PROVED] Last step, Methods A–C

For $(d,e,u,v)$ at the last step put scales $(D,E,U,V)$. Then
$u<e$ and $v^2\mid e^2+u^2$ with unit bases. The following count
includes the choice of $d$.
* A: fix $u,v$ and count $e$ by the unit-root lemma and interval
  length. This gives $\preceq DU(E/V+V)$ after summing $v$.
* B: fix $u,e$ and use divisors of the nonzero sum, giving $\preceq DUE$.
* C: the positive integer $h=(e^2+u^2)/v^2\ll E^2/V^2$ has at most
  that order of choices (an upper cutoff below one gives none).
  Fix $u,h$ and use (2) with $m=u^2$, giving $\preceq DUE^2/V^2$.

Use C for $E\le V^{3/2}$ and A otherwise, including equality in
either bound. The result is $\preceq DEU/\sqrt V\asymp NU/V^{3/2}$
in the sense of upper scales. The same argument works for the
larger side $X$ of any unit sum of squares with smaller side fixed:
the count of $(X\text{-variable},m\text{-modulus})$ relative to
the length $X$ is bounded by
$\min(1,X/m^2,m^{-1}+m/X,m^{-1/2})$ up to the allowed losses.
Products in place of variables are split by the divisor bound.

## 4. [PROVED] Exact splice, without squarefree assumptions

From now on $R$ denotes a **factor**, not the chain length. Put
$u=u_1,V=v_2$ and
\[
 J=(v_1,u_2),\quad R=(v_1/J,d_2),\quad H=(u_2/J,d_1),
 \quad L=(d_1/H,d_2/R),
\]
\[
 v_1=JRW,\quad u_2=JHK,\quad d_1=HLD,\quad d_2=RLE.
\]
At each prime first remove the minimum valuation $J$; the two
residual valuations cannot both be positive. Removing the next two
minima gives $(W,d_2/R)=(K,d_1/H)=1$ and $(W,K)=1$. Removing $L$
gives $(D,E)=1$, hence $(DW,EK)=1$.
So $(d_1v_1,d_2u_2)=JRHL$, and the splice $d_1e_1v_1=d_2e_2u_2$
forces $e_1=EKt,e_2=DWt$ uniquely. In particular every prime of $W$
divides $e_2$ and divides neither $u_2$ nor $V$, and every prime
of $J$ divides $u_2$ and not $V$. Thus $J,W,V$ are pairwise coprime,
even when $R,V$ share primes or $J$ shares primes with $R$.
The original conditions (1), not just pairwise coprimality, are retained.

We have
\[
\begin{array}{ll}
 x_1=HLDuJRW,& x_2=RLEJHKV,\quad N=RLEDWtV,\\
 M_1=HLDEKtu,& M_2=HLD\,EKt\,JRW,\\
 A_1(JRW)^2=(EKt)^2+A_2u^2,& A_2V^2=(DWt)^2+(JHK)^2 .
\end{array}                                                        \tag{7}
\]
Consequently
\[
 A_1R^2J^2W^2V^2=(EKtV)^2+(DutW)^2+(HuKJ)^2,                       \tag{8}
\]
\[
 q_J=\frac{(EKV)^2+(DuW)^2}{J^2},\quad
 q_W=\frac{(EtV)^2+(HuJ)^2}{W^2},\quad
 q_V=\frac{(DtW)^2+(HKJ)^2}{V^2}=A_2                               \tag{9}
\]
are positive integer quotients. For $J,W$ cancel respectively $t^2,K^2$
in (8) using $(e_1,v_1)=1$; for $V$ use (7), **not** cancellation
of $u^2$. At $J$, $EK$ and $u$ are units by step one, $D$ by step
two, and $V,W$ by pairwise coprimality. At $W$, $Et,u$ are units
by step one, $HJ$ by step two, and $V$ by pairwise coprimality.
At $V$ use $(e_2u_2,V)=1$. This proves all unit claims including
prime powers. Given everything except $R,A_1$, (8) gives only divisor
choices for $R$ and determines $A_1$.

## 5. [PROVED] Scale convention and the elementary menu

Take base-two logarithms of lower endpoints. The vector
$(j,w,y,k,a,b,c,u,h,z,l)$ corresponds to $(J,W,V,R,D,E,K,u,H,t,L)$;
the log $u$ is distinguished from the integer by context. In linear
forms put
\[
\begin{aligned}
 v&=j+k+w,& U&=j+h+c,& e&=b+c+z,& P&=a+w+z,\\
 B&=h+l+a+e+u,& S&=v+y,&
 X_1&=h+l+a+u+v,\\
 X_2&=k+l+b+U+y,& n&=k+l+b+P+y,&
 a_1&=2(e-v),& a_2&=2(P-y).
\end{aligned}
\]
Here $B$ is a **log**, $\mathcal B=2^B\asymp M_1\asymp NU_1U_2/(V_1V_2)$.
For an occupied refined box let $r=\log_2(\#/\mathcal B)$. Rows
involving $r$ allow $O_\epsilon(1)+\epsilon\log_2 N$ on the right;
structural rows allow $O(1)$. A sum of two bounds becomes the **maximum**
of logs. We work in the homogeneous system and explain the bounded
errors in §9. All coordinates except $r$ are nonnegative. The rows are
\[
 X_1\le X_2\le n,\quad G=3X_1-2X_2\le0,\quad F=3X_2-2n\le0,
 \qquad a_1,a_2\ge0 .
\]
Indeed $A_i=r_iM_i^2$ is between $(e_i/v_i)^2$ and four times
that expression. In particular $A_2\asymp(DWt/V)^2$, not its reciprocal.
These are log-scale inequalities, not literal assertions that all
lower endpoints obey the exact comparisons.

### P1, P2 and their symmetric variants

Fix $A_1,A_2,u,D,H,L$. Apply (2) to
\[
        (EKt)^2-A_1(RJW)^2=-A_2u^2.
\]
The sign is negative and the norm is nonzero. (2) is uniform for
**fixed values**, not for a whole range in one application. The two
products have only divisor-many splits; (7) then determines at most
one positive $V$. Paying for **both** numerators gives
\[
 \#\preceq 2^{a_1+a_2+u+a+h+l},\qquad
 r\le a_1+a_2-e=2a+b+c+3z-2k-2j-2y.                             \tag{P1}
\]
No independence is needed when summing over a containing rectangle.
At $(j,w,y,b,z)=(5,7,10,5,8)$ with others zero this is
$2+10-13=-1$, not a bound with $a_2=0$.

Use the following dictionary. $m$ is the log of the modulus in the
first column; $X,Y$ are the logs of the first and second bases in
(9); $d=j+w+y-m$. The last three columns are used below.

|modulus|$X$|$Y$|paired ratio (log cost $U_0$)|content cap log $g_0$|$s_0$|
|---|---|---|---|---|---|
|$V$|$P$|$j+h+c$|$E/u$ : $b+u$|$0$|$e$|
|$W$|$b+y+z$|$h+u+j$|$K/D$ : $c+a$|$h+u$|$a+u+z$|
|$J$|$b+c+y$|$a+u+w$|$t/H$ : $z+h$|$u$|$h+u+c$|

The three base ratios are $N/x_2,N/x_1,x_2/x_1$, respectively,
so $Y\le X$ and positivity of the quotient gives $m\le X$ up to
bounded log errors. Each quotient has log $2(X-m)+O(1)$.
For the three directions the left-hand products and right-hand
multipliers in the norm equations are
\[
\begin{array}{c|ccc}
 &Z_0&B_0&C_0\\ \hline
 V&EKt&RJW&u\\
 W&Dut&RJV&K\\
 J&HuK&RWV&t
\end{array}
\qquad Z_0^2-A_1B_0^2=-q_m C_0^2 .
\]
Here the subscript on $q_m$ denotes the corresponding integer modulus.
Fix $A_1,q_m$ and all external factors of $\mathcal B$ except those
of $Z_0$. Split the two recovered products and use (9) to determine
the missing modulus. This gives $r\le a_1+2(X-m)-s_0$.
These equations include P1. For P2 alone fix the second base $JHK$
and $A_2$, and solve $(DWt)^2-A_2V^2=-(JHK)^2$; the corresponding
row is $r\le j+w+P-2y$. The larger system below also combines it
with an additional independent **conditional** count, not a product
of two average estimates.

### Single-modulus counts, paired CRT and forward/reverse bounds

For each row of the dictionary, first take the external variables
not in its two bases as free, and recover $R$ by (8). The other two
moduli occur once each in the bases. Method B, C, A and the combined
half saving give respectively
\[
 r\le d+f,\qquad f\in
 \{0,\ X-2m,\ \max(-m,m-X),\ -m/2\}.                             \tag{10}
\]
For example, the interval row is $d+m-X$ for $X\le2m$ and $d-m$
for $X\ge2m$. This uses one fixed smaller base and splits both
products at divisor cost. Both subranges and the overlap are included.

The third congruence recovers $V$ by divisors with everything but
$E,R$ fixed. Then the first two congruences lock $E$ modulo $(JW)^2$.
Likewise recover $W$ then lock $K$ modulo $(JV)^2$, or recover $J$
then lock $t$ modulo $(WV)^2$. In each case the coefficients used
are units by §4. For $(d,s)=(j+w,b),(j+y,c),(w+y,z)$ this gives
\[
                   r\le\max(d-s,-d).                              \tag{11}
\]
The floor term $-d$ cannot be dropped for a general negative $r$.

Bound 1: count step two by §3, split $M_2=d_1e_1v_1$, then count
$u$ in the unit classes $A_2u^2=-e_1^2\bmod v_1^2$. This gives
$\#\preceq NU_2 V_2^{-3/2}(1+U_1/V_1^2)$, or
$r\le\max(v-y/2-u,-v-y/2)$.
Conversely fixing $M_1,A_1$ determines the entire greedy word, so
$r\le a_1$. Fixing $d_1,e_1,u,v_1$ gives $M_2$, with divisor-many
splits into $d_2,e_2,u_2$ and then divisor-many $V$ by (9), giving
$r\le v$. Fix $A_2,d_1,u,e_1$ and recover $v_1$ by divisors to get
$r\le a_2$. Alternatively fix $A_2,d_1,u,v_1$ and count $e_1$
modulo $v_1^2$; discard cases where $A_2u$ is not a unit. This gives
$r\le a_2+\max(-v,v-e)$.

There is also a reverse spacing bound. For each $A_1$, the reduced
fraction $e_1/v_1$ lies just below $\sqrt{A_1}$ with relative error
$O((x_1/x_2)^2)$ by (1) and $r_2\le4/x_2^2$. Different such
fractions are spaced by $\gg2^{-2v}$. Thus at most
$O(1+2^{e+v+2(X_1-X_2)})$ pairs occur. Choose $d_1,u$, and finish
via $M_2$ as above. This gives
$r\le a_1+\max(-e,v+2(X_1-X_2))$.

### All three hyperbolas

Write $C=A_1R^2$, and $p_J=HuK,p_W=Dut,p_V=EKt$.
For any permutation $(m,n,s)$ of the **integer** moduli $(J,W,V)$,
(8) is $Cs^2m^2n^2=p_m^2m^2+p_n^2n^2+p_s^2s^2$. Hence
\[
 (Cs^2m^2-p_n^2)(Cs^2n^2-p_m^2)=p_m^2p_n^2+Cs^4p_s^2 .
\]
Both factors are positive by the equation, and the right side is
nonzero. Fix $s,A_1,R$ and all factors of $\mathcal B$; each divisor
split determines at most one positive pair. Thus $r\le a_1+k+\log_2 s$
using the scale log of $s$. Paying $a_1+2k$ for the combined coefficient
instead would be weaker. For comparison, fixing the left coefficient
and two right terms as **values** also gives a norm fiber in the
remaining right term and $RJWV$ by (2); fixing the left term and one
right term leaves a positive sum of two squares, counted by the same
ideal bound in $\mathbb Q(i)$ (units $\pm1,\pm i$). The shared factors
must still be paid for. The quotient and hyperbola rows above specify
which variables can actually be saved.

## 6. [PROVED] A stronger combination: count a lattice, then the missing ratio

The two bases of (9) have content respectively $1$, at most $Hu$,
and at most $u$ in dictionary order. The first follows from (1). For $W$,
$J$ is coprime to $EtV$, so the gcd divides $Hu$. For $J$, $EKV$
is coprime to $DW$ by §4 and step two. All contents are prime to
the relevant modulus. Count the two bases together by §2 for each
modulus, then sum over its $O(2^m)$ values and split the bases.
Relative to $2^{X+Y}$ the factor is at most
$2^{-m}+2^{m-X-Y+g_0}$ up to divisor costs. Thus append to (10)
\[
                  f=\max(-m,m-X-Y+g_0).                           \tag{L}
\]

Crucially the paired ratio in the same dictionary row does **not**
occur in either base. Once the two bases have been split and their
modulus chosen, do not sum the numerator and denominator of that
ratio freely. In the $V$ row, for example, the two remaining
congruences determine $(E/u)^2$ modulo $J^2$ and $W^2$; in the $W$
row they determine $(K/D)^2$ modulo $J^2,V^2$; in the $J$ row they
determine $(t/H)^2$ modulo $W^2,V^2$. This is obtained by dividing
by the other unit factors in (9). Denominators are units, and the
pairs are primitive since $(E,u)=(K,D)=(t,H)=1$ by (1) and §4.
The moduli in each pair are coprime. By CRT and the determinant
spacing in §2 the ratio costs $\preceq1+2^{U_0-2d}$ instead of
$2^{U_0}$. This works **after each individual fiber** of the first
count; $L$ is free and $R$ is recovered last. Consequently for
every $f$ in (10) or (L) we have the joint row
\[
                  r\le d+f-\min(U_0,2d).                          \tag{L+}
\]
This includes the ratio version of (11) when $f=0$. It is not a
heuristic independence assumption. In particular the four alternatives
for the lattice version are obtained by taking either term of (L)
and either subtraction, keeping the maximum of all four.

## 7. [PROVED] Resultant products and a second slope lock

Multiplying the quotients and using (8) gives the exact three products
\[
\begin{aligned}
 q_J q_W&=CE^2V^4+(DHu^2)^2,\\
 q_J q_V&=CD^2W^4+(EHK^2)^2,\\
 q_W q_V&=CH^2J^4+(EDt^2)^2 .
\end{aligned}                                                       \tag{R}
\]
For example, in the first product the three terms containing $E^2V^2$
sum to $E^2V^2$ times the right side of (8) divided by $J^2W^2$;
the remaining term is $D^2H^2u^4$. The other expansions are identical
after grouping the corresponding three terms.

Fix $A_1,R$ and one modulus $s$, and all external factors except the
one named in the following table. The corresponding product in (R)
is fixed and positive. Split it, use the indicated equation of (9)
as a Pell equation for the two remaining moduli, and recover the
omitted factor by the other equation.

|fixed $s$|omit|use first|
|---|---|---|
|$W$|$t$|$q_J J^2-(EKV)^2=(DuW)^2$|
|$W$|$u$|$q_V V^2-(HKJ)^2=(DtW)^2$|
|$J$|$K$|$q_W W^2-(EtV)^2=(HuJ)^2$|
|$J$|$u$|$q_V V^2-(DtW)^2=(HKJ)^2$|
|$V$|$t$|$q_J J^2-(DuW)^2=(EKV)^2$|
|$V$|$K$|$q_W W^2-(HuJ)^2=(EtV)^2$|

In each case (2) applies with the squared linear term as $x^2$.
This gives $r\le a_1+k+\log_2 s-\log_2(\text{omitted factor})$
in log scales. Positivity excludes a zero norm.

For fixed $V$ omit **both** $K,t$. After splitting $q_J q_W$ put
$g=(u,V)$. We have $g^2\mid q_J$ since $(J,V)=1$, and
\[
 (q_J/g^2)J^2\equiv D^2(u/g)^2 W^2\pmod{(V/g)^2}.
\]
Here $(u/g,V/g)=1$, and $D,J,W$ are units, so the divided coefficient
is a unit too. The primitive slope $J/W$ therefore costs
$\preceq1+2^{j+w+2u-2y}$ by §2. Both $K$ and $t$ are now individually
determined by (9). We get
\[
            r\le a_1+k+y-z-c+\max(0,j+w+2u-2y).                  \tag{R+}
\]
In particular this does not assume $(u,V)=1$.

## 8. [PROVED] A short-arc determinant bound for the sparse branch

This step addresses the second, thin-lattice obstruction left by (R+).
Fix $A_1,R,J,D,E,K,u,H,L$. The only variables left are $W,t,V$.
Set $C'=A_1R^2J^2,\ m=EK,\ p=Du,\ q=HuKJ$; all are positive.
They satisfy the affine quartic
\[
        \Phi(W,t,V)=C'W^2V^2-m^2t^2V^2-p^2t^2W^2=q^2.             \tag{D}
\]
Define
\[
 \gamma=2(X_2-X_1),\qquad \mu=2(n-X_2),\qquad
 \lambda=(w+z+y-\gamma)/3 .
\]
We claim the following disjunction of **three** linear inequalities:
\[
 r\le a_1+j+k-z+\lambda,\qquad
 r\le a_1+j+k-z,\qquad
 \mu\le 2\lambda.                                                   \tag{D+}
\]
That is, at least one holds. The last alternative gives no counting
bound by itself. We prove the first two combined when the third fails.

Let $T_0=2^z,V_0=2^y,W_0=2^w$, and put
$\rho=(V/t)T_0/V_0\in[1/2,2]$, $\theta=m/\sqrt{C'}$.
By (7) and the size of $A_1$, $\theta\asymp W_0/T_0$. Exactly,
\[
 \frac{W}{t}=\theta(1-\beta/\rho^2)^{-1/2}
                  (1+q^2/(m^2t^2V^2))^{1/2},
 \qquad \beta=\frac{p^2T_0^2}{C'V_0^2}.
\]
At an actual point $\beta/\rho^2=p^2t^2/(C'V^2)
\le (x_1/x_2)^2\ll2^{-\gamma}$, because $C'W^2\ge m^2t^2$.
This is uniformly separated from one: for $x_1\ge24$ the gap
bound gives $(x_1/x_2)^2\le1/4$, and otherwise use
$x_1/x_2\le23/24$. On the whole interval spanned by actual $\rho$
the same upper bound holds by monotonicity. Also
$q^2/(m^2t^2V^2)=(x_1/N)^2\ll2^{-\gamma-\mu}$. Thus in coordinates
\[
 \left(1,\rho,\ \frac{W/t-\theta}{(W_0/T_0)2^{-\gamma}}\right)
\]
the third entry is a function of $\rho$ with bounded first and second
derivatives, plus an error $O(2^{-\mu})$. Indeed differentiating
$(1-\beta/\rho^2)^{-1/2}$ once or twice gives $O(\beta)$ on this
interval, and $\beta\ll2^{-\gamma}$. The bound also holds for a
single abscissa by the same pointwise formula.

In an interval of length $\delta\le1$, three such rows have determinant
$O(\delta^3+\delta 2^{-\mu})$: subtract the tangent line at the first
abscissa in column three, then subtract the first row from the other
two. Undo the row divisions by $t$ and the column operations.
The absolute **integer** determinant of the three rows $(t,V,W)$ is
at most
\[
 C_0\,2^{w+z+y-\gamma}(\delta^3+\delta 2^{-\mu})
\]
with $C_0$ absolute. If $\mu>2\lambda$, take
$\delta=c_0\,2^{-\max(\lambda,0)}$. For $\lambda\ge0$ the two
terms after multiplication are at most $c_0^3,c_0$; for negative
$\lambda$ use $3\lambda-\mu<\lambda<0$. Choose fixed $c_0>0$
small enough to make the bound strictly below one. Thus on each
of $O(1+2^\lambda)$ intervals the rank is at most two.

Rank one gives at most one positive triple: scaling multiplies $\Phi$
by the fourth power, while $q^2>0$ is fixed. In rank two a cross
product gives an integral plane through zero of polynomial height.
Its restriction of $\Phi$ is **not** a pure fourth power over
$\mathbb C$. Indeed a real binary quartic with just one projective
zero and a positive value must be a positive multiple of a real
linear fourth power. On the lines $W=0$ and $V=0$ in this plane,
$\Phi\le0$, so both must be that same zero line (the plane contains
a positive triple). This would place the $t$-axis in the plane,
giving $W=\kappa V$ with $\kappa>0$. But the restriction then is
$C'\kappa^2V^4-(m^2+p^2\kappa^2)t^2V^2$, which takes negative values.
Nor can the restriction be zero. Eliminate a coordinate with nonzero
plane coefficient and multiply by its fourth power; the binary form
and nonzero right side have polynomial size, and the other two
integer coordinates determine the eliminated one. The binary lemma
of §2 gives $\preceq1$ points per plane. This deals also with
repeated factors, rational lines and intervals containing fewer
than three points. Charging the fixed parameters costs
$2^{B-z+a_1+j+k}$, proving (D+). At a boundary $\mu=2\lambda$
one may just keep the third alternative.

## 9. [PROVED] From the rows to the theorem

The elementary menu is §5. Level 1 adds §6; level 2 adds §7; level 3
adds §8. To make the numerical proof reproducible, here is a compact
certificate independent of any pivot choice. In a row name below
the expression means **left minus right** (so it is $\le0$).
Use $G,F$ as above, merit rows
$\mathrm{Pell}_m=r-d-X+2m$, P1, $\mathrm{rev}=r-a_1$ and
$\mathrm{resW}=r-a_1-k-w+z$. Write $J_i,W_i,V_i$ for the four
alternatives of (L+) for the named modulus, in order
\[
 (f,\text{subtraction})=(-m,U_0),(-m,2d),
 (m-X-Y+g_0,U_0),(m-X-Y+g_0,2d).
\]
Use $R_0,R_1$ for the two alternatives of (R+) (zero then the
linear term), and $D_0,D_1,D_2$ for (D+) in the displayed order.
All subscripts here start at zero; they do not denote arithmetic
variables. Each row of the table lists the assumptions along one
path, the nonnegative combination, and its implied bound $r\le cS$.
Omitted path rows have zero weight.

|path|combination|$c$|
|---|---|---:|
|$J_0W_0V_0R_0$|$2J_0+2W_0+5V_0+2R_0$|$1/11$|
|$J_0W_0V_0R_1$|$10G+4F+19J_0+19W_0+38V_0+11R_1$|$5/87$|
|$J_0W_0V_1$|$G+2F+4J_0+W_0+8V_1$|$-3/13$|
|$J_0W_0V_2D_0$|$2\mathrm{Pell}_V+6V_2+3D_0$|$1/11$|
|$J_0W_0V_2D_1$|$\mathrm{Pell}_V+2V_2+D_1$|$0$|
|$J_0W_0V_2D_2$|$20G+26F+4\mathrm{rev}+45D_2$|$-3$|
|$J_0W_0V_3$|$F+\mathrm{P1}+5\mathrm{Pell}_V+10V_3$|$-3/16$|
|$J_0W_1$|$W_1$|$0$|
|$J_0W_2$|$G+\mathrm{P1}+3W_2$|$0$|
|$J_0W_3$|$3G+2F+3\mathrm{Pell}_W+7W_3$|$-2/5$|
|$J_1$|$J_1$|$0$|
|$J_2$|$F+3\mathrm{P1}+9\mathrm{resW}+20J_2$|$-7/32$|
|$J_3$|$G+2\mathrm{Pell}_J+4J_3$|$-1/6$|

Explicitly, divide each combination by its coefficient of $r$;
subtract $r-cS$. All remaining coefficients are nonnegative.
This is checked exactly in the accompanying LP verifier. The paths
cover all cases: branch first on $J$, then only at $J_0$ on $W$,
only at $W_0$ on $V$, and then as indicated. The two top expansions
before division are respectively
\[
 11r-S+3k+2a+b+5u+2h,\qquad
 11r-S+2j+4k+2a+2b+2c+4u+6h.
\]
The finite sums of row errors in §5 stay $O_\epsilon(1)+\epsilon\log N$
after reducing the individual $\epsilon$'s. Thus
$r\le S/11+O_\epsilon(1)+\epsilon\log N$ even if the exact lower
endpoints do not lie in the homogeneous cone. For $S=0$ no division
by $S$ is needed. Since $2^S\asymp V_1V_2$, multiplication by
$\mathcal B$ gives the theorem. Only $O((1+\log N)^{11})$ refined
boxes are needed; their sum is absorbed. This argument never drops a
boundary branch by assuming a large modulus.

### Baseline audit

For $r>0$ in the homogeneous system, (11) implies
$B'=r-j-w+b\le0,\ C'=r-j-y+c\le0,\ T'=r-w-y+z\le0$.
Set $Q=b+y+z$, $I=r+j+2w-2b-2c-2z$ (weaken the fixed-$J$
hyperbola by $k$), $P'=r-j-w+2y-P$, $D'=r-j-w+P-y$,
$Y'=r-j-w+y,\ Q'=r-j-y+Q-w,\ W'=r-j-y+w$.
The three original combinations are
\[
\begin{array}{c|l|c}
P\le2y&3F+3I+2P'+3B'+14D'&22r\le7S\\
P\ge2y,\ Q\le2w&10G+4F+3Y'+8(2y-P)+8C'+16Q'&27r\le5S\\
P\ge2y,\ Q\ge2w&4G+6F+12T'+2B'+17Y'+17W'&48r\le14S .
\end{array}
\]
Each omitted surplus is nonnegative. With errors, either $r$ is
already at most the error in (11) or the same branches apply with
that error. This recovers $1-7/22=15/22$ without an unspoken
positivity assumption at $r=0$.

## 10. [EXACT COMPUTATION] Exact optimization, including the whole equality set

Run `python3 -B scripts/lp_double_transfer.py`. It uses only
integer and Fraction operations. It first checks the 13 printed combinations
and their case coverage separately from simplex. It solves the homogeneous relaxations
with $S\le1$ and nonnegative shifted objective variable $r+3S$.
Discarding $r<-3S$ cannot lose a positive maximum. For every node
it reconstructs the nonnegative dual, checks the transposed inequalities
and the objective using the sole nonzero RHS (the scale row), and
also checks the unshifted coefficient surplus, with zero coefficient
remaining on the free $r$. Equivalently the dual objective minus the
claimed bound is nonpositive. If a relaxation exceeds the proposed
limit, a violated disjunction is split **over every alternative**.
A matching feasible point is required. For the final equality leaves
the verifier computes exact ranks of all forced equalities and verifies
the facets and full feasibility of each face, not just a list of samples.

|rows included|max $r/S$|certified $\sigma_3$|
|---|---:|---:|
|§5, including P1, reverse spacing and elementary forms|$37/129$|$92/129$|
|add paired lattice §6|$5/43$|$38/43$|
|add products §7|$3/29$|$26/29$|
|add line determinant §8|$1/11$|**$10/11$**|

The level-2 ray $(0,12,17,0,0,0,1,0,0,13,0)$ has $r=3,S=29$.
There $\gamma=12,\mu=48,\lambda=10$, and (D+) forces $r\le1$.
This illustrates why the determinant step is not a restatement of
the elementary bounds.

The five final vertices are given as integer rays. Divide each row
by its own $S$ before taking convex hulls.

|face|$(j,w,y,k,a,b,c,u,h,z,l)$|$r$|$S$|$(a_1,a_2,B,X_1,X_2,n)$|
|---|---|---:|---:|---|
|A|$(10,20,25,0,0,0,10,0,0,30,0)$|5|55|$(20,50,40,30,45,75)$|
|A|$(11,19,25,0,0,0,12,0,0,28,0)$|5|55|$(20,44,40,30,48,72)$|
|A|$(75,135,175,0,0,0,80,0,0,200,30)$|35|385|$(140,320,310,240,360,540)$|
|B|$(0,13,20,0,0,0,0,0,0,17,0)$|3|33|$(8,20,17,13,20,50)$|
|B|$(0,13,20,0,0,0,0,0,0,17,1)$|3|33|$(8,20,18,14,21,51)$|

## 11. [PROVED] Why these are all the LP obstructions

Only the two leaves with coefficient $1/11$ can bind for $S>0$.
On the first, the surplus forces $k=a=b=u=h=0$. All four active
count rows are equalities. Scaling to $r=5$ gives
\[
 y=25,\quad w=30-j,\quad c=2j-10,\quad z=50-2j,\qquad
 0\le l\le\min(6j-60,165-15j).
\]
These are the triangle A inequalities from $G,F,l\ge0$. On the second
leaf the surplus forces $j=k=a=b=c=u=h=0$. The three active rows
at $r=3$ give $w=13,y=20,z=17$ and $0\le l\le1$ by $G$.
The exact feasibility test uses one common alternative per disjunction
on each whole face. Thus the triangle and segment are the **entire**
optimum set of this bound system. Feasibility in this system is not
a construction of integer points.

The exact Diophantine systems on both faces are (7)–(9), with (1),
minimality at every prime, and the original half-open greedy tests;
take the scales in the table or their faces. More explicitly put
$C=A_1R^2$. On A one must count
\[
 C(JWV)^2=t^2(E^2K^2V^2+D^2u^2W^2)+H^2u^2 K^2 J^2,
\quad
 (q_J,q_W,q_V)=
 \left(\frac{E^2K^2V^2+D^2u^2W^2}{J^2},
       \frac{E^2t^2V^2+H^2u^2J^2}{W^2},
       \frac{D^2t^2W^2+H^2K^2J^2}{V^2}\right)\in\mathbb N^3.
\]
On B the same equation has $J,K$ of exponent zero as well. The
unit-constant slices are respectively
\[
 A_1(JWV)^2=(KtV)^2+(tW)^2+(KJ)^2,\qquad
 A_1(WV)^2=t^2(V^2+W^2)+1.
\]
A zero exponent need not mean the integer one. In particular $L$
does not enter the surface, but scales all three roots and tightens
both greedy inequalities. Omitting it loses a vertex.

## 12. [EXACT COMPUTATION] What the finite audit covers

Run `python3 -B scripts/verify_triangularization.py`. It independently
reduces the rational tails and extracts all coordinates from every
strictly increasing greedy triple with $2\le x_1<x_2<N\le112$.
It checks 9,401 triples in 526 refined boxes, plus five targeted words
including $(5,25,5450)$ with $R=V=5$. The checks cover both minimality
and nontrivial numerator gcds, all (9) units, the three hyperbolas,
the products (R), the divided slope lock, primitive determinant spacing,
the identities used in (D), and prime powers including powers of two.
There are 107,359 finite norm boxes. Evaluating count rows at log
lower endpoints with **all** branches gives maximum sixth power of
the observed count divided by the minimum raw envelope equal to one
in the exhaustive sample. A separate coarse slack checks structural
rounding. Neither test is used to infer an asymptotic constant or
replace the exact dual proof.

## 13. [OPEN] Sharp next problem and gate decision

In the scaling of A ($r=5$), $\mathcal B$ has exponent $40+l$,
and the present count exponent is $45+l$; any positive $\eta$
requires $40+l-55\eta$. For B the corresponding exponents are
$17+l$, $20+l$, and $17+l-33\eta$. The first challenge is to save
**more than** five and three powers, respectively, on these scales
and their neighborhoods. Merely obtaining strict improvement on the
two faces would improve $10/11$ but need not cross one: all other
regions must be reoptimized as well.

A concrete missing estimate on A is a simultaneous count for the
three integral quotients in (9) when $K,t$ are short relative to the
two paired squared moduli. Counting the missing primitive ratio by
one point per sparse residue class does not bound how often that
point exists. On B, the problem is to combine the square divisor
$V^2\mid(DtW)^2+(HKJ)^2$ with the quartic plane count, rather than
take the better of two estimates. No matching infinite lower family
or proof of nonexistence in either region is asserted. An exact
optimum for the true counting function, as distinct from this LP,
remains open. The strict gate fails; no long-chain extension is
claimed or started. Independent review of the partial theorem is
appropriate, but a Phase 2 claim toward the squares variant needs
a new saving.
