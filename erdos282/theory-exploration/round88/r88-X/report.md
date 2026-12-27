SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R88-X | All scalar recipes of root degrees at most three

**Conclusion for the original square-greedy orbit, under a parametrization hypothesis.** In [R87-X §1](../../round87/r87-X/report.md) impose only the additional bound $\deg Q_{i,j}\le3$. The state maps can have **any bounded degrees** at least two. The row lengths, polynomial coefficients, individual degrees and transition patterns may change throughout. There is $K'=K'(C,D)$ such that, outside the first and last $K'$ **individual roots**, every edge of a sufficiently large admissible finite block is Dbl:
$$
 u=\sqrt{n^2-1/R}\in 2\mathbb Z_{>0},\qquad n'=n^2/u-u/2,\qquad u'=u/2 .
$$
Here R is the actual pre-n remainder. In particular no infinite rational orbit with states tending to infinity can admit such a description eventually with subpower coefficient heights: each sufficiently late starting point can be tested to arbitrary length and an infinite run of positive integral halvings is impossible. This is not an unconditional solution: there is no assertion that arbitrary digit strings have such a description.

**Checks.** From this directory run python3 -B graph.py, python3 -B edges.py and python3 -B quintic.py, with assertions enabled. The last two use [R86-X's exact integer polynomial class](../../round86/r86-X/eliminate.py). We also invoke the two proved local obstructions from [R86-X](../../round86/r86-X/report.md), whose polynomial and norm checks are eliminate.py and fibers.py there. No approximate roots or presumed periodicity are used.

## 1. Eight-state reduction

Use R87-X §§2–5, trimming its bounded final rows. At each single-root position write the rational function as $F=A/B$ in reduced form, $r=\deg Q$, $h=\deg B$. The functional equation is
$$ F=Q^{-2}+F_*\circ T,\qquad d=\deg T, $$
where T is the identity inside a row. The order of F at infinity is $2r$, with positive leading coefficient. Thus
$$
 2r\le h\le H_0,\qquad d h_*\le h+2r,\qquad 2d r_*\ge3r .
 \tag{1}
$$
The final inequality follows also from numerical growth $n'>n^{3/2}/2$ by the small-coefficient estimates there: a strict integer degree gap cannot be hidden if $\epsilon$ is sufficiently small. In particular
$$ h_*/r_* \le \tfrac23 (h/r+2). $$
After boundedly many initial edges we have $h/r<4+1/3$, hence $h\le4r$. This condition persists, and $d\le9$ by (1).

Within this finite graph, repeatedly delete vertices having no predecessor or no successor. The operation costs only bounded initial and final positions. The resulting vertices, in order, are
$$
 A=(1,2),\ B=(1,3),\ C=(2,4),\ D=(2,5),\
 E=(3,6),\ F=(3,7),\ G=(3,8),\ H=(3,9).
$$
Letters used as vertex names below are distinguished by context from polynomial variables. There are no edges from the low set $A,C,E,F,G$ to the high set $B,D,H$. Omitting edges that leave the high set, all transitions (target followed by d) are as follows.

| input | targets |
|---|---|
| B | D1 |
| D | B3 H1 |
| H | B5 D3 |
| A | A2 C1 |
| C | A3 A4 C2 E1 F1 G1 |
| E | A5 A6 C3 E2 |
| F | A5 A6 C3 E2 |
| G | A5 A6 A7 C3 E2 F2 |

A full edge means $d h_*=2h$. We show the high segment is bounded and the low segment consists of full edges away from bounded ends. R87-X §5 then applies to triples.

## 2. High segment: odd poles

Every high-to-high edge has $d h_*=h+2r$. Hence the reduced denominator at the next cut pulled back by T is proportional to $B Q^2$ and the two factors are coprime. In particular on a pair $D\to H\to B$ or $D\to H\to D$ the three pole sets of the D denominator and the two output polynomials M,L are disjoint.

If o counts distinct odd-multiplicity complex poles, $o\ge d o_*-2(d-1)$: each critical point of ramification index e reduces the generic odd count over its image by at most $2(e-1)$, and the sum of $e-1$ is $d-1$. Since a map of degree at least 3 occurs at least every three transitions, boundedness implies $o\le2$ after boundedly many steps. Parity gives $o=1$. This unique odd pole is real and has multiplicity $j=e j_*$ at the input, with e its local degree. There are boundedly many strict drops. It suffices to bound stretches with fixed j.

On a cubic step between cuts of equal j, translate the odd poles to zero. Its fiber consists of a simple point and a double point; affine normalization gives $T=t(t-1)^2$. For $D\to B$, $j\ge3$ would require order at least 6 at 1, impossible with the separate input pole bounds 5 and 4. For $D\to H\to D$, $j\ge3$ is impossible by R86-X §3: the only candidate order 6 forces $L\propto(t-1)^3$ but then cannot cancel the next principal coefficient at 1. For $D\to H\to B$ the quintic instead has shape $t W(t)^2$ with W a monic quadratic nonzero at zero, after affine normalization. If $j=3$ then either one pole must have order 12 or two must have order 6 at the roots of W. At most L could supply even one order-6 pole. A larger j cannot enter B. Thus only $j=1$ can persist.

In a $D\to B$ step with $j=1$, normalize D's function to $(t-a)/(t C^2)$ with C monic quadratic, M monic quadratic, and the next denominator proportional to $z(z-\alpha)^2$ with $\alpha\ne0$ in the cubic coordinate. Then $CM=(t-1)(T-\alpha)$. The principal-part comparison of R86-X §4 for a quadratic M shows that M takes at most one simple point of the nonzero fiber, and no double point. This comparison uses just the pole at that fiber, coprimality, and monicity up to scale. Thus $M=(t-1)(t-m)$. Matching the ratio of the first two pole coefficients at 1 gives $1/(1-m)=1/2$, so $m=-1$, $\alpha=-4$, $C=t^2-3t+4$. Vanishing at order 5 at infinity in the difference forces $a=6$, but the order-6 coefficient is then $-19$, whereas the pullback has positive leading coefficient. This rules out $D\to B$.

A $D\to H\to D$ step cannot have squarefree input C: the next quadratic C-factor cannot be repeated by R86-X §3, and then §§4–5 there give the contradiction. Thus two consecutive such pairs are impossible, since the first ensures squarefreeness at its end. Moreover $B\to D$ supplies a squarefree C directly (one old double pole and a disjoint linear root). It remains only to preclude $B\to D\to H\to B$ with stable simple odd pole.

## 3. Exact quintic obstruction

Translate the odd pole to zero, rescale the variable so the B-output root has its zero at 1, and rescale the functions and squared terms together by a positive constant so the first cost is $(t-1)^{-2}$. The input is $(t-a)/(t(t-b)^2)$, $b\ne0,1$. For the next function to have order 4 at infinity we need $a=2(b-1)$, and the difference is
$$
 \frac{(b-1)(3-b)t-2(b-1)}{t(t-b)^2(t-1)^2}.
$$
Consequently $1<b<3$ and $b\ne2$ (else there is cancellation). Divide by the positive leading coefficient and put
$$ y=1/(3-b)>1/2,\qquad a_D=2y,\qquad C=(t-b)(t-1). $$
The next two costs can be written $M^{-2}$ and $sL^{-2}$ for monic M,L of degrees 2,3 and $s>0$. Thus
$$
 \frac{t-a_D}{t C^2}-\frac1{M^2}-\frac{s}{L^2}=O(t^{-10}),\qquad
 P=C M L = W(t)\big(tW(t)^2-d_0\big) . \tag{2}
$$
The polynomial identity comes from coprime pole sets and the normalized quintic, with $d_0$ the nonzero double pole of the outgoing B.

Here are the exact elimination steps in quintic.py. Use Laurent variables $y,s$ with $b=3-1/y$. Let $f_j$ be the coefficients of $(1-a_D X)(1-bX)^{-2}(1-X)^{-2}$, and $m_j$ those of $(1+uX+vX^2)^{-2}$, with
$$ M=t^2+u t+v,\qquad u=-f_1/2,\qquad v=(s-f_2+3u^2)/2.$$
Then $L=t^3+p t^2+q t+r$ is forced by (2):
$$
 p=-(f_3-m_3)/(2s),\quad q=(3p^2-(f_4-m_4)/s)/2,\quad
 r=(-4p^3+6pq-(f_5-m_5)/s)/2.
$$
With $P_i=[t^i]P$ and $W=t^2+A t+B$, put
$$ A=P_6/3,\qquad B=P_5/3-A^2,\qquad d_0=3AB^2-P_2 .$$
The remaining coefficients of $P-W(tW^2-d_0)$ at indices 4,3,1,0 must vanish. Remove only monomial and nonzero rational units to get integer polynomials $E_i$ of bidegrees $(12,4),(16,6),(24,9),(28,10)$ respectively in $(y,s)$.

The three Sylvester resultants in s of $E_4$ against $E_3,E_1,E_0$ have degrees $88,132,152$ in y. Their primitive gcd after removing factors shared with $y(2y-1)(y-1)$ is **$(5y-2)^6$**, impossible since $y>1/2$. The removed values were already excluded. For reproducibility the determinants are evaluated by integral Bareiss elimination at consecutive integers $0,\ldots,aB+bA$ for bidegrees $(a,b),(A,B)$, retaining the full matrix size even at degree drops. The determinant degree bound follows by multilinearity in the rows. Forward differences reconstruct the polynomial exactly, with one extra check at $-2$. A common finite zero makes each Sylvester determinant zero, with no need to assume constant degrees after specialization. This finishes the high segment.


## 4. Low segment: minimal denominators and a quintic exit

Whenever $h=2r$, write $F=1/B$ with B polynomial. Let $P=Q^2-B$. This has positive leading coefficient and degree $4r-2d r_*$ by (1) and the subtraction formula
$$ F-Q^{-2}=\frac{P}{B Q^2}. $$
If the edge is full and the next cut is minimal ($h_*=2r_*$), P is a positive constant. In particular at A all outgoing edges give this conclusion. At E every exit except $E\to A$ with $d=5$ does as well.

Suppose $E\to A$ with $d=5$ and there is one further edge in the low segment. Write $Q=M$ cubic. The inverse of the post-M remainder is
$$
 Y=B M^2/P=M^4/P-M^2=N^2-c,\qquad \deg N=5,\quad c>0 ,
$$
since the next A has a full edge to another minimal cut. Now $\deg P=2$ and $P\mid M^4$. If $P=U^2$ with U linear over the reals, then $U\mid M$ and
$$ N^2-(M^2/U-U/2)^2=c-P/4. $$
A nonzero difference of two squares of quintics has degree at least 5, impossible. Otherwise P is squarefree, so $P\mid M$. Translate to center P and normalize M,P monic by dilating the variable and applying a common real output scaling (scaling P by its square). For initial leading coefficients $m,p$ use a dilation $\lambda$ with $\lambda^4=p/m^2$ and output factor $1/(m\lambda^3)$. Then $P=t^2+r$, $r\ne0$, $M=(t+a)P$. Choose N monic. Expansion at infinity gives
$$ N=(t+a)^2(t^2+r)^{3/2}-\sqrt{t^2+r}/2+O(t^{-3}). $$
The coefficients at $t^{-1},t^{-2}$ must both vanish, so
$$ -r^3/16+3a^2r^2/8-r/4=0,\qquad -a r^3/8=0 .$$
This would give $a=0$ and $r^2=-4$. Thus E always has a full exit away from the final boundary.

## 5. Two-root exclusions from C

At C followed by F or G the map is the identity. Use M quadratic at C, L cubic next, $F_C=1/B$, $P=M^2-B$, and
$$
 \Delta=P L^2-B M^2,\quad G_0=B M^2 L^2,\quad
 Y=G_0/\Delta.
$$
Here $\deg P=2$ with positive leading coefficient. We examine three patterns, each with post-pair order 12, so $\deg\Delta=2$.

1. $C\to F/G\to C$ with $d=3$ at the second edge: R86-X §2 applies exactly, since Y is a polynomial of degree 12 composed through the cubic. Its only possibility has $M=P=t^2-1/3$, $B=M(t^2-4/3)$ after normalization. But then the post-M denominator $B M^2/P$ has degree **6**, not 7 or 8.
2. $C\to F/G\to E$ with $d=2$ at the second edge and E having a full exit: Y is polynomial, even about some center because it factors through a quadratic, and is a polynomial square minus a positive constant by §4.
3. $C\to G\to F$ with $d=2$ at the second edge, followed by $F\to E$ or $F\to C$. Here $G_0,\Delta$ are separately even about the same center: the reduced denominator degree of $F_F\circ T$ is $2\cdot7=14$, already the degree of $G_0$. Thus no cancellation occurs. Also $F_F=Q_F^{-2}+O(t^{-12})$ in its own variable, so $Y=(Q_F\circ T)^2+O(1)$ at infinity.

For cases 2 and 3 use the normalized charts of R86-X §2. These charts require only the degree conditions on P and $\Delta$, not divisibility. Let D and G be the script's integral multiples of $\Delta,G_0$, and let $D_j,G_j$ index coefficients in the input variable. Exclude only the known nonzero factors $d E D_2 G_{14}$ in the notation of that section.

In the asymmetric chart and case 2 impose $D\mid G$ by the two pseudo-division remainder coefficients. The primitive gcd after stripping has degree 30. Write $W=G/D$ and take $U=-W_{11}$, $V=12W_{12}$; a center of evenness must be $U/V$. The coefficient at degree 9 after this translation must vanish. Clearing by $V^3$ and taking the gcd gives 1. As in R86-X one may use just the first four pseudo-division steps to obtain $W_{12},\ldots,W_9$ up to a common nonzero factor. For case 3 take $U=-G_{13},V=14G_{14}$; now $V D_1+2 U D_2=0$ and the translated degree-11 coefficient of G vanishes. Again the stripped gcd is 1.

In the symmetric and vertical charts write $z=t^2$, $g_i=G_{2i}$, $k=g_7 D_2$. The quotient $G/D$ is even about zero. For case 3 the quadratic T must be centered there by the center of G, so $Q_F\circ T$ is cubic in z. For case 2 the sextic whose square gives Y up to a constant is even (its square is even and it has even degree). Thus in either case $G/D$ is a scalar times a cubic square in z up to $O(1)$. The same test therefore applies to any symmetric chart giving Y a sextic-square-minus-constant form, even without a quadratic T.

For the monic Laurent expansion in z of $G/D$, multiply its relative coefficient at depth j by $k^j$ to give
$$ h_0=1,\qquad h_j=g_{7-j}D_2^j g_7^{j-1}-D_0 g_7 h_{j-1}\quad(1\le j\le5). $$
A monic square through these terms has square root with coefficients $1,A/2,B'/8,C'/16$ after this scaling, where
$$ A=h_1,\qquad B'=4h_2-A^2,\qquad C'=8h_3-A B'. $$
The remaining tests are
$$ 64h_4-4 A C'-(B')^2=0,\qquad 64h_5-B'C'=0 . $$
In edges.py their stripped gcd is 1 in the vertical chart and $(p-1)^4$ in the symmetric chart. But $p=1$ gives the degree-6 post-M denominator in case 1. This proves all three exclusions.

## 6. A standard C cannot escape

By §5 any C far enough from the ends of the low segment must have predecessor A,C or E. Indeed a preceding G comes directly from C, and a preceding F comes from C or from a G which comes from C. Thus case 1 or case 3 would forbid the alternative. Each of A,C,E enters C by a full edge from a minimal cut. The denominator at C therefore satisfies
$$ B_C(T)=Q^2(Q^2-c)/c,\quad c>0,\qquad \deg T=\deg Q.$$
T is affine in Q. To see this, normalize each inner polynomial to monic with constant term zero by an affine output transformation. In a composition with quartic outer polynomial the coefficients strictly above degree $3\deg T$ determine all nonconstant inner coefficients successively by expanding the fourth power. Thus an affine change of the C variable and common output scaling put
$$ B_C=t^2(t^2-1). $$
Here and in §5 real transformations only serve to test the identities; the rational Dbl conclusion will be applied in the original coordinates.

Normalize the quadratic root polynomial to positive leading sign. It has to be $M=t^2+b$, since the next term has order at least 6; put $P=(2b+1)t^2+b^2$. The only nonfull exits to minimal cuts are $C\to A$ with $d=3$ or $C\to E$ with $d=1$. In either, $p=2b+1>0$ and $Y_1=B_C M^2/P$ is a cubic square minus a positive constant by the subsequent full exit. Since $P\mid M^4$, $b\ne0$ would force P proportional to M, giving $b=-1$ contrary to positivity. But $b=0$ gives $Y_1=t^4(t^2-1)$, having a zero of multiplicity 4 impossible for a cubic square minus a nonzero constant.

Finally consider $C\to F/G$. Again $p>0$. If $b=0$ the post-M denominator has degree 6; otherwise $P,M$ are coprime so its degree is 8. Only G is possible, with $b\ne0$. All exits of G have order at least 10 after L, forcing L odd by matching the odd inverse powers through $t^{-9}$ against the even post-M function. Hence G cannot enter F: its degree-8 denominator and $L^2$ share a zero at zero, incompatible with the required degree $2\cdot7=14$. Exits to C,E are already excluded in §5. For the remaining exits $G\to A$, write $z=t^2$, $e=b^2/p$ and $L=t(t^2+a)/\sqrt p$ up to sign. Then
$$
 \Delta=z\big[(z+e)(z+a)^2-(z-1)(z+b)^2\big].
$$
The bracket at zero is $e a^2+b^2>0$. Thus $\Delta$ cannot be constant, excluding $d=7$. For $d=6$ the same symmetric-chart test of §5 applies: P and M are already centered together, $\deg\Delta=2$, and Y is a sextic square minus a positive constant. For $d=5$, Y is even and a quintic square minus a positive constant. The quintic must be odd, giving $Y(0)<0$. But $G_0$ vanishes to order at least 4 and $\Delta$ to order 2 at zero, so $Y(0)=0$.

Every interior C now has a full exit to a minimal cut. No F,G can remain away from bounded ends since every such position originates at a C within two steps. Together with §4 this proves the promised single central run by the three-full-edge criterion. All exclusions on the low segment use only bounded neighborhoods; deleting a further ten roots at each end there is more than sufficient.

