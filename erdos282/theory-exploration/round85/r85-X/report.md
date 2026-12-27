SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R85-X | Cubic iterates with two actual roots per step: the last Chebyshev case

**Paper result for an attempted counterexample, not a decision of Erdős #282.** Let $T,M,L$ be real polynomials of degrees $3,2,3$, respectively. The main algebraic result is
$$
 \boxed{\text{There is no }F\in\mathbb R(t)
 \quad\text{with}\quad F-F\circ T=M^{-2}+L^{-2}.} \tag{1}
$$
The leading sign of T is unrestricted. No real zero of a chosen root polynomial is assumed. This is a different regime from the exchange or saddle hypotheses of [R83](../../round83/r83-X/report.md) and [R84](../../round84/r84-X/report.md). Along a large integer trajectory the successive root log ratios here are $3/2$ and 2, within the genuine greedy range. Section 6 turns (1) into an obstruction to **actual algebraic sums and finite low-height shadows**; assuming a rational formula for the remainders is unnecessary.

## 1. The denominator budget

Suppose the identity holds. A pole of F at infinity is impossible by comparing orders of growth. Subtract its constant value there. Its first decaying power is then exactly $t^{-4}$ by the identity, since the order for composition with T is tripled. Write $F=A/B$ in lowest terms, $h=\deg B$, so $\deg A=h-4$. The reduced denominator of $F\circ T$ is $B(T)$, since composing a polynomial Bézout relation maintains coprimality. Thus
$$
 D=\frac{B M^2 L^2}{B(T)}\quad\text{is a nonzero polynomial},\qquad \deg D=10-2h.
 \tag{2}
$$
More precisely $B(T)$ divides $\operatorname{lcm}(B,M^2,L^2)$, up to nonzero constants. Hence $h=4$ or 5. Any overlap of these three denominator polynomials costs its full excess multiplicity: at a point with multiplicities $i,j,k$, D has order at least $i+j+k-\max(i,j,k)$.

At any real periodic point of T the function F has a pole. In fact telescoping to its period gives a sum of real reciprocal polynomial squares which is strictly positive, or has a pole with positive leading coefficient of even order. This cannot equal the value zero obtained from two regular values of F at the same point. This argument is an identity of rational functions also at the singular points.

## 2. Excluding h = 5

In this case D is constant and $B,M,L$ are pairwise coprime. Let o be the number of **distinct** complex roots of B with odd multiplicity. In $B(T)$ each such root contributes three odd preimages counted as distinct points unless there is ramification. A preimage of multiplicity e can reduce the count from e by at most $2(e-1)$. The total finite ramification of a cubic is 2 by its derivative. Consequently $B(T)$ has at least $3o-4$ odd roots, but (2) gives exactly o. As o is odd, $o=1$.

Write r for the unique odd root, necessarily real. Its only odd preimage is itself. Thus $T(r)=r$ and
$$ T(t)-r=c(t-r)W(t)^2 $$
for a real linear W and real nonzero c. Since the right side of (1)'s proposed identity is regular at every real pole of F in this case, composition must cancel the leading pole at r. A critical fixed point would increase its order, and a noncritical point of odd pole order requires $T'(r)=1$. Hence $cW(r)^2=1$. There is another real fixed point $r'$ with $W(r')=-W(r)$. It has $T'(r')=5$ by differentiation. The pole of F there cannot cancel its composition, again contradicting regularity of the right side.

## 3. A fixed point from the second iterate when h = 4

Now $A$ is constant; normalize it to 1. In particular $B$ has leading coefficient equal to the square of the leading coefficient of M. Put $G=T\circ T$. Its leading coefficient is positive, so $G(t)-t$ has a real root r at which it crosses from negative to positive. Thus $G'(r)\ge1$; either $G'(r)>1$ or
$$ G(r+x)=r+x+c x^k+O(x^{k+1}),\qquad k\ge3\ \text{odd},\quad c>0. \tag{3}$$
At a real pole of order j of F with leading coefficient a, $F-F\circ G$ has leading behavior $a(1-G'(r)^{-j})x^{-j}$ in the first case and $ajc\,x^{k-1-j}$ in the second. This follows by subtracting the Laurent expansions; the lower pole orders do not affect the displayed term. The two-step right side must be finite strictly positive or have positive leading coefficient and even pole order. Hence j is even and at least 2, with $j\ge k-1$ in (3).

If r lies on a genuine 2-cycle, then $T'(r)T'(T(r))=G'(r)\ne0$, so the germ of G at the other point is conjugate by the local diffeomorphism T. In (3) the order k is unchanged and the leading sign remains positive since $k-1$ is even. Thus both points would consume at least two denominator degrees each. A real cubic T also has a real fixed point distinct from these, impossible. We have proved $T(r)=r$ and $|T'(r)|\ge1$.

### If B is a square

If all roots of B have even multiplicity, write $B=C^2$ with C quadratic of the same leading coefficient as M. Then $C^{-2}-M^{-2}$ has exact order 6 at infinity (the term $F(T)$ is of order 12), forcing $M-C$ to be a nonzero constant. Translate the variable, conjugating T as well, to make C even about zero. Then M is even. The difference $L(t)^{-2}-L(-t)^{-2}=O(t^{-12})$ forces $L(t)^2-L(-t)^2$ to be a bounded odd polynomial, hence zero. Thus L is odd. It follows from (1) that $C(T(t))^2$ is even, so $C(T(t))$ is even by its degree 6. Since C is centered quadratic, $T(t)^2$ is even and T is odd. Therefore zero is fixed, hence a pole of F, and $C(t)=m t^2$ with $m\ne0$.

At zero $B$ has order 4, M does not vanish, and L vanishes. The degree-two budget for D forces L to vanish simply there and $D$ to be proportional to $t^2$. Write $T=t(\alpha t^2+\beta)$; then (2) implies
$$ M L\ \text{is proportional to}\ t(\alpha t^2+\beta)^2. $$
Here $\beta\ne0$ since $M L$ has order one at zero. As M and $L/t$ are even quadratics, both must be proportional to $\alpha t^2+\beta$ (factor as polynomials in $t^2$). This additional common factor violates (2). This disposes also of the case of a fourth-order pole at r.

## 4. Two odd denominator roots force Chebyshev

We are left with
$$ B(t)=b(t-r)^2 H(t),\qquad H\ \text{monic quadratic with distinct roots},\qquad H(r)\ne0. $$
We prove
$$ H(T)=H\,W^2 \tag{4}$$
for a real quadratic W.

If $|T'(r)|>1$, the one-step right side has a double pole at r. The overlap with B consumes the entire degree-two budget, hence $D$ is proportional to $(t-r)^2$. By (2) the odd root sets of $H(T)$ and H are identical, giving (4): H is squarefree and the leading ratio is positive.

If $|T'(r)|=1$, (3) forces $k=3$ since $j=2$. In coordinates centered at r, if $T'(r)=1$ then necessarily $T(x)=x+c_1 x^3$ with $c_1>0$ by direct composition. If $T'(r)=-1$, write $T(x)=-x+c_2x^2+c_3x^3$; the cubic coefficient of $G(x)-x$ is $-2(c_2^2+c_3)>0$. Thus in both cases T has two conjugate nonreal critical points and two distinct conjugate nonreal critical values. Indeed the derivative discriminant in the latter case is $4c_2^2+12c_3<0$, and a common critical value would demand two double preimages of a cubic.

By (2) the symmetric difference of the odd-root sets of H and $H(T)$ has size at most two. If neither root of H is a critical value, $H(T)$ has six distinct simple roots, impossible. So both roots of H are the critical values, by conjugation. Each has one double and one simple preimage; the two simple ones form a nonreal conjugate pair. This pair must meet the roots of H, hence is exactly that pair. Again (4) follows.

Center H by another real translation, so $H(t)=t^2-d$ with $d\ne0$. Then
$$ T^2-d=(t^2-d)W^2 .$$
Here the square on T is a polynomial square, not composition. Since $(T,W)=1$, differentiation gives $W\mid T'$; equality of degrees and leading coefficients up to sign implies $T'^2=9W^2$. Differentiate $(t^2-d)T'^2=9(T^2-d)$ and divide by $2T'$:
$$ (t^2-d)T''+tT'=9T .$$
Comparing coefficients, and then the constant term of the squared identity, gives
$$ T(t)=\pm(4t^3/d-3t). \tag{5}$$


## 5. The final coefficient mismatch

For $d>0$, (5) has at least two distinct real fixed points with derivative of magnitude greater than 1: zero and $\sqrt d$ for the plus sign, zero and $\sqrt{d/2}$ for the minus sign. Each must be a pole of F of even order by the same two-step argument. B has only one even-order pole location, impossible.

For $d=-h_0<0$, (5) is $T(t)=\pm t(3+4t^2/h_0)$ with zero its only real fixed point. Thus $r=0$, $B=m^2 t^2(t^2+h_0)$ for $m$ the leading coefficient of M, and $D$ is proportional to $t^2$ by the repelling fixed-point calculation. Since $F-M^{-2}$ has order 6 at infinity and F is even, M has zero linear coefficient. As above L is odd, and (2) shows
$$
 M=m(t^2+a),\qquad L=\ell t(t^2+b),\qquad
 \{a,b\}=\{3h_0/4,h_0/4\}.
$$
Here we used $T^2+h_0=(t^2+h_0)(1+4t^2/h_0)^2$. Comparing coefficients of $t^{-6}$ at infinity yields
$$ \ell^{-2}=(2a-h_0)/m^2>0,$$
so $a=3h_0/4,\ b=h_0/4$. But the coefficient of $t^{-2}$ at zero in $F-F\circ T$ is $8/(9m^2h_0)$, whereas on the proposed right side it is $\ell^{-2}/b^2=8/(m^2h_0)$. This factor of nine completes the contradiction.

## 6. Actual numerical separation

For each fixed $s\ge1,\ C>0$ there exist $\epsilon>0,\ J_0,\ X_*$ such that the following holds. Let $T,M,L$ be rational polynomials of the degrees above, **one triple per block**, with individual coefficient heights at most $X^\epsilon$. Suppose $X\ge X_*$ is integral, $x_0=X,\ x_{j+1}=T(x_j)$ and $x_j$ are positive integers through $J\ge J_0$, and both $M(x_j), L(x_j)$ are positive integers for $0\le j<J$. Then
$$
 \left|\alpha-\sum_{j<J}\left(M(x_j)^{-2}+L(x_j)^{-2}\right)\right|>x_J^{-2}
 \tag{6}
$$
for every real algebraic $\alpha$ of degree at most s and naive height at most $X^C$.

Suppose not, using witnesses with $\epsilon\to0,\ X,J\to\infty$. Eventually $x_j^{5/2}\le x_{j+1}\le x_j^{7/2}$, and $x_j^{3/2}\le M(x_j),L(x_j)\le x_j^4$ uniformly: the leading coefficients are bounded below in magnitude by $X^{-\epsilon}$ and the lower terms are negligible at every $x_j\ge X$. Form the ordered field K of the finitely many moving coefficients as in [R84-X §2](../../round84/r84-X/report.md) by diagonal stabilization of polynomial signs and fraction formation. Every nonzero fixed element specializes eventually to nonzero rationals with numerator and denominator $X^{o(1)}$. Let $S=M^{-2}+L^{-2}$ and in the Laurent expansion at infinity form
$$ f=\sum_{j\ge0} S(T^{\circ j}),\qquad f=S+f\circ T. $$
The order of each term in $1/t$ is $4\cdot3^j$.

In fact f is transcendental over $K(t)$. Otherwise its monic minimal polynomial $P(t,Z)$ divides $P(T(t),Z-S(t))$; these have the same Z-degree and are monic, hence coincide. Minus the penultimate coefficient divided by this degree gives a rational F over K satisfying (1)'s forbidden identity. After clearing finitely many denominators every coefficient identity holds on specialization eventually, producing the same impossible real identity with a nonzero denominator. No embedding of a non-Archimedean field into the reals is needed.

Now at the numeric middle $i=\lfloor J/2\rfloor$ use $R_i=\alpha-\sum_{j<i} S(x_j)$. The pair $1/x_i,R_i$ has a common algebraic-integer clearer of size at most $x_i^{20+o(1)}$: use $x_i$, the product of earlier squared roots, and the leading minimal-polynomial coefficient of $\alpha$. The earlier state logs sum to at most $(2/3)\log x_i$ so this is more than sufficient. All conjugates of the numerical remainder are bounded above by $x_i^{o(1)}$ by the algebraic root bound and the earlier reciprocal-square sum. Choose an integer $H>40s+1$ and individual degree E sufficiently large. There is a nonzero $P_*(U,Z)$ over K of individual degrees at most E with $P_*(1/t,f)$ vanishing through order $HE$ in $1/t$: at most $HE+1$ linear conditions on $(E+1)^2$ unknowns. Its actual first order $b>HE$ is finite by transcendence.

Choose fixed r with $3(5/2)^r>b+1$. Replacing f by the first r terms leaves the first coefficient unchanged. The resulting rational expression at $t=x_i$ specializes to a nonzero value of magnitude $x_i^{-b+o(1)}$ by leading-term dominance in its numerator and denominator. Replacing that r-term sum by $R_i$ incurs only $O(x_{i+r}^{-3})+x_J^{-2}$ before the subpower derivative bound for $P_*$ on bounded inputs. Thus $P_*(1/x_i,R_i)$ remains nonzero of that same magnitude. Clearing to power $2E$ of the common clearer plus a subpower coefficient denominator and taking the algebraic norm gives $b\le40sE$, a contradiction. This proves (6).

As in [R83-X §1](../../round83/r83-X/report.md), (6) excludes arbitrarily long late blocks of these integer iterates as actual ordinary rational greedy roots whenever the incoming rational height is polynomial in X and the next omitted root is at least $x_J^{3/2}$. It also makes the infinite sum for any fixed such growing orbit transcendental: if algebraic, the height of its tail at a late state is at most a fixed power of that state by clearing the finite rational prefix, contradicting (6). There are real greedy orbits in the scope: for $T=t^3$, $M=t^2$, $L=t^3$, integer $X\ge3$, the growth at each step is at least $n^{3/2}$. The tail after n is below $n^{-3}/(1-n^{-1})<(n-1)^{-2}-n^{-2}$, so the exact infinite digits are the ordinary greedy digits of the real sum. One may also take $T=t^3+1,M=t^2+1,L=2t^3+1$ at sufficiently large X.

**Boundary.** This disproves the attempted two-output cubic construction, not Erdős #282. It gives no route yet from arbitrary terminal words or a general infinite rational orbit to such a parameterization. In particular (6) requires fixed coefficients within a block.

**Checks.** Run python3 -B audit.py in this directory. It checks the exact final branch, including the sign and coefficient mismatch, the degree budget on finite controls and actual ordinary prefixes. It is not a proof of the asymptotic statement.

