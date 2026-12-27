SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R89-X | Almost every root forces numerator growth, uniformly over its entire small-numerator cell

**Paper theorem for the original square rule.** At any ordinary cut with positive reduced remainder $R_i=A_i/B_i$, let $n_i=\lceil R_i^{-1/2}\rceil$ be the actual chosen root. Roots are indexed from the cut, so its previous history is arbitrary. There are absolute $\delta,\eta>0$ such that, outside $O(N^{1-\eta})$ **integers** $n\in[N,2N)$, the following holds simultaneously for **every** rational
$$
 n^{-2}<A_0/B_0<(n-1)^{-2},\qquad A_0\le n^\delta .
$$
There is a positive remainder at some index
$$
 \boxed{1\le i\le 2v_2(n)+5,\qquad A_i>n_i^\delta .} \tag{1}
$$
In particular there is an actual burst **before termination**, if there is termination. The endpoint $1/n^2$ is explicitly excluded. All roots from such a cut are ordinary, whether this is the original input or a later remainder. The bound is $O(1)$ for odd n, not a density estimate in an individual trajectory.

A stronger part of the proof: write $h^2=n^2-1/R_0$, $m=n_1$. If h is irrational and $A_1\le m^\delta$, then outside the same exceptional root set
$$ R_2>0,\qquad A_2\ge\sqrt m . \tag{2}$$
The failure count for (2) is also $O(N^{1-\eta})$ in **starting fractions**, even though there is no denominator grid in the statement. If $A_0=A_1=A_2=1$ and the first two steps are strict, only the exact halving and $h=1$ branches escape this power-saving count (including the rational h analysis below).

The method is not just a sieve over candidate remainders. Two small numerators parametrize a thin family with a large square-root phase. The key is to fit the *actual* rounded root by integer polynomials on short progressions while forcing coprimality of two polynomial functions over the rationals. We separately handle the resonance in which the top derivative is constant, with a **moving** irrational coefficient and all its divisor rescalings. The proof adapts the progression principle of [R80-X](../../round80/r80-X/report.md) and [its content argument](../../round80/r80-X/overlap.md); because parameters move, we include the necessary estimates. Rational branches use the local identities behind [R24-X](../../round24/r24-X/report.md) and [R28-X](../../round28/r28-X/report.md).

## 1. First two small numerators

Use a temporary upper bound $A=A_0,V=A_1\le N^\epsilon$, with $\epsilon\le10^{-5}$; we will reduce $\epsilon$ further. Write $B=B_0$, $C=B_1$. Since the first subtraction is strict,
$$
 G=(A n^2-B,B n^2)=(A n^2-B,n^4),\quad
 A n^2-B=VG,\qquad C=A n^4/G-V n^2 .
$$
The gcd equality uses $(A,B)=1$. In particular $G\mid n^4$, $VG<2An$. The next coordinate and root are
$$ X=\sqrt{C/V},\qquad m=\lceil X\rceil,\qquad
 n^{3/2}/2<X\le \sqrt A\, n^2 . $$
For a positive second subtraction the next reduced numerator is
$$ A_2=\frac{V m^2-C}{(V m^2-C,m^4)}
 \ \ge\ \frac{V(m-X)m}{(m,C)^4} . \tag{3}$$
The lower bound follows by the same gcd equality and $(m,V m^2-C)=(m,C)$.

Factor uniquely
$$
 G=a b^2 c^3 f^4,\qquad n=a b c f e,
$$
with $a,b,c$ squarefree and pairwise coprime, by taking the orders modulo four. Here $f$ need not be coprime to these. The exact formulas are
$$
 C=a^2 b^2 c e^2(Aa e^2-Vc f^2),\qquad
 X=a b e\sqrt{c((A/V)a e^2-c f^2)} . \tag{4}
$$
As $h^2=VG/A$, irrationality of h is exactly that $A V a c$ is nonsquare.

We prove that for fixed $A,V$ the irrational case has only $O(N^{1-\eta_0})$ tuples with
$$ m-X<N^{-1/20}\qquad\text{or}\qquad (m,C)>N^{1/10}, \tag{5}$$
for an absolute $\eta_0>0$ uniform over the stated range. Outside (5), (3) gives $A_2\ge \sqrt m$. Once $\epsilon$ is sufficiently small we can sum over both numerators. This leaves a stronger conclusion than simply bounding the number of n with two unit successors.

Enlarge dyadic boxes for $(a,b,c,f,e)$ that meet the constraints, dropping the squarefree and coprimality restrictions after enlargement. Use $(L_a,L_b,L_c,L_f,E)$ for their respective scales. Then throughout each box $a b c f e\asymp N$ and
$$ (V/A)b c^2 f^3\ll e,\qquad
 z=(V/A)c f^2/(a e^2)\ll 1/N . \tag{6}$$
The number of boxes is $O((\log N)^5)$. It suffices to obtain a uniform power saving in the size of each box, using the nonsquare restriction where needed.

## 2. A fixed-order progression estimate with a power saving

We first give an elementary estimate for the nonresonant cases. Let $D\ge1$ be fixed, $R$ large, I an interval of length comparable to R. Let a positive smooth phase X on I satisfy, with $\alpha_i=X^{(i)}/i!$,
$$
 |\alpha_i|\ll R^{D+1/2-i}\quad(0\le i\le D+3),\qquad
 |\alpha_i|\gg R^{D+1/2-i}\quad(i=D+1,D+2).
$$
All constants are fixed. Let $F\in\mathbb Z[t]\setminus\{0\}$ have fixed degree bound $M\ge1$ and coefficients bounded by a fixed power of R, and assume I is in a fixed power range in R. For every fixed $\zeta>0$, outside $O(R^{1-\eta_1})$ integer t there,
$$
 \lceil X(t)\rceil-X(t)\ge R^{-\zeta},
 \qquad (\lceil X(t)\rceil,F(t))\le R^\zeta , \tag{7}
$$
for some $\eta_1>0$ depending only on the fixed data.

### Oscillation

For any nonzero vector of **integer** multipliers $l_0,\dots,l_D$ of size at most $R^{1/50}$, the normalized exponential sum over t of $\sum l_i\alpha_i(t)$ is $O(R^{-\nu})$ for some $\nu>0$ depending only on D. Write $j$ for the first nonzero index and $d=D+1-j$. The d-th derivative has absolute value between constant multiples of $R^{-1/2}$ and $R^{-1/2+1/50}$ and is monotone by the next derivative: all higher-index contributions lose at least one full power before multipliers. After $d-1$ successive forward differences by positive shifts at most $R^{1/(100(D+1))}$, the first derivative is monotone with magnitude $\gg R^{-1/2}$ and $\ll R^{-2/5}$, by the iterated integral formula. The unnormalized sum is then $O(\sqrt R)$ by the first derivative test (sum by parts using the monotone successive phase differences in the geometric denominator). Apply the elementary van der Corput inequality backwards a fixed number of times: the squared normalized sum is bounded by a constant times the reciprocal shift range plus the mean of the absolute normalized shifted correlations. This inequality itself follows by averaging translates of the zero-extended sequence and applying Cauchy. All overlap intervals have length comparable to R. This proves the assertion, including $d=1$.

We specify an order of choices, so all later power losses can be simultaneous. Take
$$
 \lambda=1/(1000(D+1)),\quad H=\lfloor R^\lambda\rfloor,\quad
 J=\lfloor\gamma\log_2 R\rfloor,\quad s=(D+1)J,
$$
with $\gamma>0$ so small that $(D+1)\gamma<\lambda/10$ and $(M+1)\gamma<\zeta/20$. Use **all** shifts h divisible by $2^s$ up to H, their count denoted by $H_1$. Take a fixed small Fourier cutoff exponent $\chi<\min(\lambda,\nu)/20$. Finally choose a sufficiently small $\tau>0$, for instance less than $\min(\chi,\gamma,\zeta)/(1000(D+1)^3)$, and put $L=\lfloor R^\tau\rfloor$, $\omega=R^{-\tau}$.

At t put a mark on h if each $h^i\alpha_i(t)$ is within $\omega L^{-i}/(100D)$ of an integer for $1\le i\le D$, requiring an **odd** integer at the top. This is a box in the torus after division by 2 at the top coordinate. Its volume V* is $\asymp_D\omega^D L^{-D(D+1)/2}$. We use also an outer mark with the widths enlarged by a sufficiently large fixed factor depending on D. Outside $O(R^{1-\chi/3})$ values of t the counts of inner and outer marks are respectively $\gg H_1 V^*$ and $\ll H_1 V^*$; total outer marks over all t are $\ll R H_1 V^*$.

Indeed every nonzero frequency vector of size $\le R^\chi$ gives an h-average whose mean square over t is $O(H_1^{-1}+R^{-\nu})$. Expand the square, applying the oscillation bound off the diagonal: the multipliers are integer because h is even, nonzero as a vector, and of size $\ll R^\chi H^D<R^{1/50}$. To see the box estimates directly, use triangular functions supported in each side, of height one, or twice such functions on doubled sides as majorants. A triangle of width b has integral $b/2$, sum of absolute Fourier coefficients one and absolute tail $O(1/(b K))$ beyond K by the squared sinc formula. The mean discrepancy for the products is $O_D((H_1^{-1}+R^{-\nu})^{1/2}+R^{-\chi}/V^*)$; apply Markov at the volume scale. The same one-variable argument in the initial oscillation estimate discards offsets within $2\omega$ of either 0 or 1 at a power cost. Enlarging the constant of an outer box does not affect any exponent.

### Polynomial transfer

Write $F=c_0 f_0$ with positive content and primitive part $f_0$. For any primitive polynomial of degree $1\le b\le M$ on an interval of length L, the count of zeros modulo d is
$$ O_b(1+L d^{-1/\binom{b+1}2}). \tag{8}$$
Indeed $b+1$ distinct zeros make their Vandermonde determinant divisible by d by the adjugate and primitivity; subdivide into intervals shorter than $d^{1/\binom{b+1}2}$. A constant primitive polynomial is a unit. Discard $2^J\mid f_0(t)$ by (8), and discard t within $2HL$ of an endpoint. Also omit marks with $(h/2^s,f_0(t))>R^\gamma$. For each surviving t the latter costs at most $H_1R^{-\gamma+o(1)}$ shifts by summing over divisors of $|f_0(t)|$; throughout we use the elementary bound $\tau_{\rm div}(u)=u^{o(1)}$. This loss is negligible compared with $H_1 V^*$.

For each retained mark and $1\le j\le L$, set $w=t-hj$ and form the integer polynomial in Z
$$ P(Z)=\lceil X(t)\rceil+\sum_{i=1}^D p_i(Z-j)^i,\qquad p_i=\operatorname{nearest}(h^i\alpha_i(t)). $$
The leading coefficient $p_D$ is odd. The pair $(w,h)$ determines P: its constant term is the ceiling at w, and its positive coefficients are the nearest integers to $h^i\alpha_i(w)$. Indeed the Taylor remainder on $|Z-j|\le 2L$ is $O(R^{-1/2}(HL)^{D+1})$ and the normalized coefficient errors at w are $O_D(R^{-1/2}(HL)^{D+1} L^{-i})$ by Taylor expansion of the derivatives. The total unrounded error at zero, in addition to the old offset, is at most $\omega/10$ by the mark widths and the same remainder bound. Translation of the coefficient errors enlarges each width by only a bounded factor. Thus $(w,h)$ is outer-marked. This argument only needs the correct ceiling at w and at the target j, not at every other integer Z.

Each retained t supplies $\gg H_1 V^* L$ distinct triples $(w,h,j)$. The number of possible pairs is $O(R H_1 V^*)$. We can therefore bound a target loss by bounding its proportion among $1\le j\le L$ for each pair, plus any exceptional-pair cost normalized by $R H_1 V^*$. This uses the total outer count; using all shifts without that count would lose a factor larger than L.

### Common divisors on the progressions

For each occurring pair, $U(Z)=f_0(w+hZ)$ has content dividing $h^M$ by reversing the substitution, and dividing $f_0(w)$. Since $f_0(w)\equiv f_0(t)\pmod h$, the content is at most $2^J R^{M\gamma}$. Moreover
$$ \operatorname{Res}(U,P)\equiv\pm f_0(w)^D p_D^{\deg f_0}\not\equiv0\pmod {2^s}. $$
Use the Sylvester determinant with the full degrees and $v_2(f_0(w))<J$. For positive degree this resultant bounds every evaluated gcd by divisibility, by the integral resultant identity, and is of size bounded by a power of R. Hence if $(P(j),U(j))>R^{\zeta/2}$, a divisor of this fixed nonzero integer of size at least $R^{\zeta/4}$ divides the value of the primitive part of U. By (8), summing over divisor-many possibilities gives a power saving uniformly in each pair. This step is empty for constant $f_0$.

If $(P(j),c_0)>R^{\zeta/2}$, either the primitive part of P shares at least $R^{\zeta/4}$ with $c_0$ (again (8)), or $(p_D,c_0)\ge R^{\zeta/4}$. In the last case, for fixed h the real function $h^D\alpha_D(w)$ is monotone, has magnitude $O(h^D\sqrt R)$ and derivative of magnitude $\gg h^D/\sqrt R$. Its nearest **nonzero** integer can be divisible by fixed d at only $O(R/d)$ integers w: count the $O(h^D\sqrt R/d)$ nonzero multiples, each with $O(1+\sqrt R/h^D)$ preimages. Sum over divisors $d\mid c_0$ above $R^{\zeta/4}$ and h, dividing by $R H_1 V^*$. The volume loss is smaller than the power saving. This proves (7).


## 3. Boxes with a large odd-exponent variable

Suppose $L_a\ge N^{1/1000}$ or $L_c\ge N^{1/1000}$. Vary such an argument y, holding the others fixed. By (4) and (6) the phase has form $\Lambda y^\alpha(1-z)^{1/2}$, with $\alpha=3/2$ for a and $1/2$ for c, where z is proportional to $y^{-1}$ or y respectively. The amplitude Y at the dyadic scale is between fixed multiples of $N^{3/2}$ and $N^{2+1/1000}$; for any fixed number of derivatives the relative correction to those of the leading power is $O_D(1/N)$ by differentiating the binomial series, since half-power coefficients never vanish.

Take $D=10000$ and $R=Y^{1/(D+1/2)}$. If L* is the argument's dyadic scale, split it into progressions of step $\lfloor L^*/R\rfloor$, hence lengths comparable to R. In the progression variable the normalized derivative bounds of §2 hold. The denominator C in (4) is an integer polynomial of bounded degree and coefficients at most a fixed power of R after the substitution. Apply (7) with $\zeta=1/100$ on each progression. The exceptional fraction is a negative power of N. The resulting bounds are stronger than needed for (5).

## 4. The moving quadratic resonance

Now $a,c\le2 N^{1/1000}$. By (6) and $a b c f e\asymp N$,
$$ E\ge N^{0.49},\qquad f\ll E^{1/3} N^\epsilon $$
for large N. Let $b\asymp L_b$. Put
$$
 \lambda=a\sqrt{A a c/V},\qquad J_*=(V/A)c f^2/a,\qquad
 Q_b(e)=b\lambda(e^2-J_*/2).
$$
Then $X=Q_b(e)+O(N^{-0.28})$ uniformly. In fact the error is $\ll b\lambda J_*^2/E^2\ll N^{4\epsilon} c^{1/2} f/E$ by (6). The leading multiplier b may be nearly as large as E, and simple fixed-coefficient discrepancy constants are not uniform. We keep $A V a c$ nonsquare.

### Good multiples, including every divisor

Outside a fraction $O(N^{-0.006})$ of b, the following hold **for every $v\mid b$**:
$$
 \begin{array}{rl}
 \|j v\lambda\|\ge N^{-0.05}&(1\le j\le N^{0.01}),\\
 \|j v\lambda\|\ge N^{-0.35}&(1\le j\le N^{0.13}).
 \end{array} \tag{9}
$$
Here $\|\cdot\|$ denotes distance to the nearest integer. The quadratic inequality
$$ \|l\lambda\|\ge N^{-0.003}/l\qquad(l\ge1) $$
follows by taking the nearest integer and using $\lambda^2=A a^3 c/V$ nonsquare; the denominator after rationalization is at most $V(2l\lambda+1)$. For the first assertion in (9), $v\le N^{0.02}$ is automatic. On a dyadic range $v\asymp U$ above this, the points $j v\lambda$ are separated modulo one by $\gg N^{-0.003}/(jU)$, so the number of failing v at fixed j is $O(1+U N^{-0.047} j)$. Sum over j and charge $O(L_b/U)$ possible multiples b per v, summing over the $O(\log N)$ ranges that can occur. This proves the stated saving. For the second assertion use $v\le N^{0.17}$ as the automatic range and the bound $O(1+U N^{-0.347} j)$ per j above it. These counts work also if some ranges contain no b.

### Fitting an integer quadratic

For good b the phase $Q_v(e)$ with **any** $v\mid b$ has normalized exponential sums $O(N^{-0.002})$ uniformly for nonzero integer frequencies up to $N^{0.002}$. Difference with shifts through $N^{0.004}$ and apply (9) to the linear sums: each has absolute value $O(N^{0.05})$, while $E\ge N^{0.49}$. Consequently the actual offsets for X within $N^{-\xi}$ of 0 or 1 have power-saving frequency for every sufficiently small fixed $\xi>0$, using the quadratic approximation and a triangular majorant.

For completeness we give parameters for the primitive-polynomial part of the gcd test. Use $D=2$ and the marks of §2 for $Q_b$, substituting N for R in their widths, with
$$
 H=\lfloor N^{0.08}\rfloor,\quad \gamma=10^{-5},\quad J=\lfloor\gamma\log_2 N\rfloor,\quad s=3J,\quad
 \chi=0.002,\qquad \tau=10^{-8} .
$$
Allow the same shifts $h=2^s u\le H$. For a frequency pair $(l_1,l_2)$ of sizes at most $N^\chi$, the marked h-phase is
$$
 2 l_1 b\lambda e h + l_2 b\lambda h^2/2 .
$$
If $l_2\ne0$, difference in u through $N^{0.004}$: for differencing shift r the linear frequency is $l_2 b\lambda 2^{2s}r$. The first line of (9) applies, and the u-length exceeds $N^{0.079}$, so the normalized h-average is $O(N^{-0.002})$. If $l_2=0$ but $l_1\ne0$, expand its mean square over e, applying the second line of (9) with $j=2|l_1(h-\tilde h)|$ off the diagonal. This yields $O(H_1^{-1}+N^{0.35}/E)$ for that mean square. The Fourier comparison of §2 now gives the same inner and total outer mark bounds with a power-saving exceptional proportion, since the volume is $\asymp N^{-5\tau}$.

Use $F(e)=C$ of (4) and its primitive part. The transfer proof of §2 applies to the quadratic with zero Taylor error. Discard offsets of $Q_b$ near both endpoints by the preceding estimate; at retained targets its ceiling equals that of X. The primitive content after shifting is at most $2^J N^{4\gamma}$ and the nonzero resultant argument with (8) shows that the gcd of m with the primitive part of C is at most $N^{1/40}$ except on a power-saving fraction. This uses no monotonicity of the top coefficient.

### The content is handled by all the good multiples

The content of C divides $a^3 c A\, b^2$, and $a^3 c A<N^{0.005}$ for large N. If $(m,b)\ge N^{1/40}$ there exists $d\mid b$, $d\ge N^{1/40}$, with $d\mid m$. Necessarily
$$ \|Q_{b/d}(e)\|\le 2/d, $$
by dividing the ceiling inequality by d. The exponential sum bound for all $Q_v$ applies. A triangular majorant of width $N^{-0.0002}$, with Fourier truncation at $N^{0.002}$, gives a power-saving exceptional proportion uniformly in d. Summing over the divisors of b preserves a power saving. Thus outside the combined exceptions $(m,C)\le N^{1/40}N^{0.005+2/40}<N^{1/10}$. This proves (5) in the remaining boxes.

All the power savings just obtained are absolute for $0<\epsilon\le10^{-5}$: only fixed orders of derivatives, fixed height exponents and fixed positive margins were used. Since each enlarged box has $O(N)$ elements and there are logarithmically many choices per scale, we have the claimed fixed-$A,V$ bound for some $\eta_0>0$. Take $\epsilon<\eta_0/4$ in addition. Summing over integer $A,V\le N^\epsilon$ proves (2) when $\delta$ is sufficiently small, since $m\le n^{2.01}$ there.

## 5. Rational gaps and the two branches not sparse in two steps

We now use the same small-exponent criterion $A_i\le n_i^\delta$ at as many consecutive steps as are needed. Whenever a cut $x=1/\sqrt R$ with root n has a rational gap $h>0$, put
$$
 x'=n x/h,\qquad Y=n^2/h-h/2,\qquad c=2(m-Y),\quad m=\lceil x'\rceil .
$$
The denominators of h and $n^2/h$ are at most $\sqrt{A_0},\sqrt{A_1}$ respectively, since $h^2=n^2-1/R_0$ and $(n^2/h)^2=n^2+1/R_1$. Consequently Y has denominator at most $2\sqrt{A_0 A_1}$. Under the two small-numerator assumptions $m\le n^{2.01}$, whereas
$$ 0<Y-x'=\frac{h^3}{2(n+x)^2}\ll n^{-1/2} .$$
Thus $m=\lceil Y\rceil$, $0\le c<2$, and **the subtraction at m is strict**, even if Y is integral. In particular the next gap satisfies
$$
 (h')^2= m^2-(x')^2 = c m+(h^2-c^2)/4
       = (c/h)n^2+(h-c)^2/4. \tag{10}
$$

If $c>0$ and $h\ne c$, the case with three small numerators is sparse. The integer $D=V(h')^2$ divides $A_2 m^4$ by (3). Clearing denominators in (10), choose $K\in\mathbb N$ of size $N^{O(\delta)}$ such that $K V c$ and $J_0=K V(h^2-c^2)/4$ are integers. Then $D\mid A_2 J_0^4$, by $D\mid A_2 m^4$ and $J_0\equiv -K V c m\bmod D$. The integer on the right is nonzero. There are $O(N^{1/2+O(\delta)})$ choices of $h\le\sqrt{2n}$ of its allowed denominator, and only $N^{O(\delta)}$ choices of $A_0,V,A_2,c$ (the next root $n_2\le m^{2.01}$ if $V$ is small). Here and below a fixed product or sum of rational numbers of height $N^{O(\delta)}$ retains this bound. Given these parameters and a divisor D, (10) determines m and then n uniquely. This costs $O(N^{1/2+O(\delta)+o(1)})$ fractions. All estimates here are finite: the divisor being counted is at most a fixed power of N.

Two branches remain.

* $c=0$ is Dbl: $h^2+2mh=2n^2$ gives h an even integer dividing $n^2$, and $h'=h/2$. If this is followed by exactly one non-Dbl departure with $c'>0,\ h'\ne c'$, the same divisor count applies at that departure: $h'=h/2\ll\sqrt N$, and all the next finitely many roots are polynomial in N under the small-numerator assumptions. The resulting m and h determine n. If $h'=c'$ instead, $h'=1$ and m is odd; this is covered by the next section. Consecutive Dbl edges have the finite exit of §7.
* $h=c$ gives $m=n^2/h$, $h'=n$, and $0<h<2$. Here h has height $N^{O(\delta)}$, but the **next** rational gap n is large; counting its possible values would not save a power. We handle it directly.


## 6. The branch $m=n^2/h$, $0<h<2$

Suppose all numerators through the required following steps are still small. At m use gap n, third root l and offset $j=2(l-m^2/n+n/2)$. By §5, $0\le j<2$ of height $N^{O(\delta)}$, and l is strict. If $j>0$ its squared gap by (10) is
$$ P(n),\qquad P(T)=(j/h^2)T^3+(T-j)^2/4 .$$
If $j=0$, then $n=2r$ and $l=8r^3/h^2-r$, of gap r. If the next offset $j_1$ is positive, the following root is strict and has squared gap
$$ P(r),\qquad P(T)=j_1 T(8T^2/h^2-1)^2+(T-j_1)^2/4 .$$
If instead that offset is zero we have two Dbl edges beginning at m, covered below.

Both polynomial cases are impossible for large N. Write $Z=n$ or r and $s=j$ or $j_1$, positive. Just as after (10), the raw defect D at the indicated strict root is its pre-root numerator times $P(Z)$ and divides the next numerator times the fourth power of a denominator-cleared multiple of $Z^2-s^2$. Here all the multipliers and clearing factors are of size $N^{O(\delta)}$, since at most four further steps are used and each next root is at most the previous one to power 2.01 while its pre-root numerator stays small. It follows that a nonzero integral multiple of $P(Z)$ obtained by clearing its coefficients divides, after a further factor $N^{O(\delta)}$ on the right, the integer $(d Z-p)^4(d Z+p)^4$ for $s=p/d$ reduced. Explicitly, multiply the original divisibility by a common denominator for P, and multiply again by $d^8$ to clear $Z^2-s^2$; the extra pre-root numerator on the left may be dropped.

Remove all linear factors at $T=\pm s$ from P by synthetic division. A nonconstant polynomial remains: the cubic has $P(j)>0$ and cannot be proportional to $(T+j)^3$ because its linear coefficient is negative. The quintic has zero fourth-degree coefficient, incompatible with five roots counted with multiplicity among $\pm j_1$. Its leading coefficient is nonzero. The remaining polynomial after clearing denominators is integral of coefficient size $N^{O(\delta)}$. Its value at Z divides the same right side up to additional factors of that size by multiplying the factorization identity by all its scalar denominators. But its gcd with either $dZ\pm p$ divides the corresponding nonzero homogeneous evaluation at $\mp p/d$, of size $N^{O(\delta)}$. Hence the value has size $N^{O(\delta)}$, impossible since $Z\ge N/2$ and a nonconstant integral polynomial with these coefficients has magnitude $\gg N$ there for sufficiently small fixed $\delta$. This is the finite form of the stripping argument in R28-X.

## 7. Finite exit after two halvings

For clarity we include the local version of the [R24-X](../../round24/r24-X/report.md) exit estimate. At the first failure following at least two Dbl edges write z for the root, H for its integer gap. The previous two roots r,s had gaps $4H,2H$. Strictness gives $r>8H^2$, and
$$
 s=r^2/(4H)-2H>14H^3,\qquad
 z=s^2/(2H)-H>97H^5.
$$
Such a failure must occur: every Dbl produces a positive following gap, and a positive integer cannot be halved through even integers forever. The root at any visited positive-gap cut has an actual next root.

If $H\ge2$, let $m_*=\lceil z\sqrt{z^2-H^2}/H\rceil$ and $q_*=\operatorname{den}(z^2/H)$. The real gap between $Y=z^2/H-H/2$ and the unrounded next coordinate is $<1/(2H)$ by the exact formula in §5 and $H^2<z+\sqrt{z^2-H^2}$. Thus failure means $Y$ is not integral and $m_*=\lceil Y\rceil$. Write $v=2q_*(m_*-Y)$, an integer in $[1,2q_*)$. The pre-$m_*$ numerator is $q_*^2$ and the positive raw defect D at that root satisfies
$$ 4D=4m_* vq_*+(Hq_*)^2-v^2,\qquad D\ge m_*q_* .$$
The difference of squares is positive, so $(D,m_*)\le(Hq_*)^2$. The following numerator is at least $m_* /(H^8 q_*^7)$ and the following root is $\ll m_*^{3/2} q_*^{1/2}$. Since $q_*\mid H$ and $m_*\gg H^9$, either $q_*\ge m_*^{1/91}$ already gives the burst or the numerator after $m_*$ is $\gg m_*^{1/9-7/91}$ at a root $\ll m_*^{14/9}$.

For $H=1$, z is odd by the previous Dbl. The next root is $z^2$ of gap z, then the root is $y=z^3-(z-1)/2$ with positive integer defect
$$ D=y^2-(z^6-z^4)=z^3+(z-1)^2/4,\qquad
 4D=(z+1)(4z^2-3z+1).
$$
Both ceilings follow directly by checking $0<D<2y-1$ and its analogue at $z^2$. The pre-y numerator is 1. Since $4(D-y)=z^2-1$ and $(4z^2-3z+1,z^2-1)\le16$ by evaluation at $1,-1$, the numerator after y is $D/(D,y^4)\gg z^2$ at a root $\ll z^{9/2}$. This case uses only one preceding Dbl if the departure is at gap 1.

Choose $\delta$ sufficiently small for all the previous strict inequalities and absorbing the $O(\delta)$ exponents; choose $\eta>0$ smaller than the absolute savings left. The first Dbl run has length at most $2v_2(n)$ since its gap divides $n^2$. A run starting at m after $h=c$ has length at most $v_2(n)$ since its first gap is n. All other branches have been counted or forced to a burst in at most four further steps. In the irrational case (2) implies (1) because $n_2\le m^{2.01}$ while $V\le m^\delta$. The three-step exit estimate above supplies the stated $2v_2(n)+5$ bound with room to spare.

**Consequence and limit.** A putative infinite orbit eventually satisfying $A_i\le n_i^\delta$ must use only the power-sparse exceptional roots from then on. This does not exclude such a lacunary sequence, and in particular there is no claim that a rational input can stay nonterminal forever. The counting exception is on the **root axis**, not the denominator axis. Run python3 -B audit.py here for finite checks of the arithmetic identities, both large exceptional branches, and polynomial transfer. These checks are not a proof of the asymptotic saving.

