SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R86-X | The cubic two-output obstruction survives arbitrary coefficient changes

**Paper argument with two finite exact polynomial eliminations.** This strengthens [R85-X §6](../../round85/r85-X/report.md) by dropping the fixed-polynomial hypothesis, not by assuming any common parameter recurrence for arbitrary square-greedy roots.

Fix an integer $s\ge1$ and $C>0$. There exist $\epsilon>0,\ J_0,\ X_*>0$ with the following property. Take positive integers $x_0,\ldots,x_J$ with $x_0\ge X_*,\ J\ge J_0$, and for $0\le i<J$ let
$$
 x_{i+1}=T_i(x_i),\qquad M_i(x_i),L_i(x_i)\in\mathbb N,
 \qquad (\deg T_i,\deg M_i,\deg L_i)=(3,2,3).
$$
Use rational polynomials of coefficient heights at most $x_i^\epsilon$ in each row. The maps and both outputs may change at **every step**. Then for every real algebraic $\alpha$ of degree at most s and naive height at most $x_0^C$,
$$
 \boxed{\left|\alpha-\sum_{i<J}\big(M_i(x_i)^{-2}+L_i(x_i)^{-2}\big)\right|>x_J^{-2}.}
 \tag{1}
$$
In particular arbitrary switches among bounded coefficient triples cannot produce a rational infinite ordinary square-greedy orbit this way. More generally the actual sum of an infinite such array with $x_i\to\infty$ and coefficient heights $x_i^{o(1)}$ is transcendental, by applying (1) to the algebraic tail after a long prefix if the sum were algebraic. Clearing earlier root squares gives height polynomial in the first remaining state by geometric log growth, and the tail beyond the tested block costs $O(x_J^{-3})$. The same proof excludes arbitrarily long late blocks on a fixed rational ordinary trajectory, dropping a final row to control the omitted remainder and using the incoming height bound in [R83-X §1](../../round83/r83-X/report.md). It does not force arbitrary digits to admit the stated low-height parameterization.

The proof permits no appeal to a common real fixed point: the polynomials move. Two exact checks are part of the argument, not empirical evidence. They use only integer polynomial operations in one variable. From this directory run python3 -B eliminate.py and python3 -B fibers.py with assertions enabled. Precisely which conditions the scripts check is specified below.

## 1. Why a long chain of rational functions would be necessary

If (1) fails with $\epsilon\to0,\ J,x_0\to\infty$, the integer states and roots eventually obey, uniformly,
$$
 x_i^{5/2}\le x_{i+1}\le x_i^{7/2},\qquad
 x_i^{3/2}\le M_i(x_i),L_i(x_i)\le x_i^4 .
$$
Use the centered moving coefficient field K of [R84-X §2](../../round84/r84-X/report.md), now in one variable. Thus at fixed offsets from the middle, coefficients have subpower height relative to any fixed-offset state. Stabilize vanishing and signs of each rational polynomial expression in finitely many coefficients diagonally, then take fractions after quotienting by eventual zero. For the formal tails at infinity
$$
 f_i=S_i+f_{i+1}\circ T_i,\qquad S_i=M_i^{-2}+L_i^{-2}
$$
use the series of all later row costs; the term r rows later has order $4\cdot3^r$ in $1/t$. These tails satisfy algebraic equations over $K(t)$ of uniformly bounded degrees in t and the last variable. For clarity, the dimension calculation of [R85-X §6](../../round85/r85-X/report.md) goes through unchanged with the composed maps in their actual order. At a fixed offset i, the numerical remainder after subtracting earlier rows from $\alpha$, together with $1/x_i$, has common algebraic-integer clearer at most $x_i^{20+o(1)}$: use $x_i$, the earlier root squares and the minimal-polynomial leading coefficient. The conjugate remainders are at most $x_i^{o(1)}$. Choose fixed $H>40s+1$ and sufficiently large E. An equation of individual degrees at most E killing through order $HE$ exists by $(E+1)^2>HE+1$. A nonzero first term at order $b>HE$ would persist after a fixed r-row truncation with $3(5/2)^r>b+1$. Its numerical specialization has size $x_i^{-b+o(1)}$ by the subpower leading coefficient bounds. The difference to the numerical remainder costs $O(x_{i+r}^{-3})+x_J^{-2}$ times a subpower derivative bound. The norm comparison after clearing to power $2E$ gives $b\le40sE$, a contradiction.

The degrees in the last variable of the monic minimal equations are nondecreasing by substitution and translation, hence stable on a right half-line. Taking the normalized traces as in [R84-X §3](../../round84/r84-X/report.md) gives rational functions of uniformly bounded degree there with
$$ F_i=S_i+F_{i+1}\circ T_i . \tag{2}$$
Every finite segment of these identities specializes to real rational-function identities of the same degrees: all coefficients involved are fixed expressions in finitely many sequences, and coprimality is preserved by specializing a Bézout identity. We may first analyze orders at infinity over K. A polynomial part of positive degree of $F_{i+1}$ gives triple that degree at i, so on a sufficiently late half-line all are regular at infinity. Their common constant there can be subtracted. Each decays first at order at least 3, then exactly 4 by (2).

Write $F_i=A_i/B_i$ in lowest terms, $h_i=\deg B_i$, so $\deg A_i=h_i-4$. As
$$ B_{i+1}(T_i)\mid B_i M_i^2 L_i^2,\qquad 3h_{i+1}\le h_i+10, $$
on a sufficiently late half-line $h_i\in\{4,5\}$. A 4 forces a subsequent 4. Thus either there are three consecutive degree-four denominators, or there is an arbitrarily long stretch of fives. We rule out both on finite real segments.

## 2. Four followed by four: all local possibilities

Here and below suppress the input row index. The coefficient of $t^{-4}$ in F equals that of $M^{-2}$, so normalize $F=1/B$. The next F has the same form. Put
$$ P=M^2-B,\qquad \Delta=P L^2-B M^2,\qquad
 B_{\rm next}(T)= B M^2 L^2/\Delta . \tag{3}$$
The last equality, with the chosen normalizations, is exact. Comparison at infinity gives $\deg P=2$ with positive leading coefficient (the order of $F-M^{-2}$ is 6), and $\deg\Delta=2$. Translate to center P, rescale the variable and both roots by a common nonzero output factor to make M and P monic, and choose the sign of L to make it monic as well. More explicitly if the leading coefficients of M and P are $m,p$ take the input dilation $\sqrt p/m$ and multiply both roots by $m/p$, B and P by its square. The next denominator is then rescaled by a constant, harmless for decomposition and root multiplicities. Write
$$ M=t^2+v t+c,\qquad P=t^2+r. $$
From $L^2=M^4/P-M^2+\Delta/P$, expand the positive leading square root formally:
$$ L=M^2/\sqrt P-\sqrt P/2-P^{3/2}/(8M^2)+O(t^{-3}). $$
The polynomial part and the two vanishing negative coefficients give
$$
 L=t^3+2v t^2+(v^2+2c-(r+1)/2)t+v(2c-r),
$$
$$
 c^2-r(v^2+2c)/2+3r^2/8-r/4-1/8=0,\qquad
 v(-rc+3r^2/4+1/4)=0. \tag{4}
$$

### Exact elimination in one variable

There are three charts, all covered by [eliminate.py](eliminate.py).

* Symmetric: $v=0$. The conic in (4) parametrizes by $c=1+p(r-1)$, $r=1+(4-8p)/(8p^2-8p+3)$. This includes $(r,c)=(1,1)$; the remaining vertical point is $(1,0)$.
* Asymmetric: $v\ne0$, so $r\ne0$, $c=(3r^2+1)/(4r)$ and $v^2=(3r^4-4r^3+1)/(8r^3)$. Substitute $t=v z$ and take r as the parameter.
* Vertical: $v=0,r=1,c=0$, checked separately.

For reproduction, let d be the common denominator used for M,P and the transformed L (for $v\ne0$, first divide $L(vz)$ by v). In the three cases d is $2(8p^2-8p+3),8r^3,1$ respectively. Let E denote d except on the asymmetric chart, where $E=d v^2$. The cleared polynomials $m,p_0,l$ in the script are d times M,P and the indicated L. Thus
$$
 b=m^2-dp_0,\qquad D=E p_0 l^2-bm^2,\qquad G=b m^2 l^2
$$
give D proportional to $\Delta$ and $G/D$ proportional to (3), by nonzero parameter factors. The three conditions used are:

1. $d E D_2\ne0$, where $D_2=[z^2]D$ and z is the input variable on each chart.
2. The two coefficients of the remainder of G on division by D vanish.
3. A necessary composition equation for $W=G/D$ holds. Namely normalize the inner cubic by an affine change of its output to $z^3+a z^2+b' z$. Then $W/W_{12}$ is its fourth power plus $c'$ times its cube plus terms of degree at most 6. Put $D_0=W_{12}$ and
$$ A=W_{11},\quad B'=8D_0 W_{10}-3A^2,\quad
 C'=32D_0^2 W_9-2A^3-3A B'.$$
These are $4D_0 a,32D_0^2 b',32D_0^3 c'$ by the first three coefficients. The degree-8 coefficient forces
$$ 512 D_0^3 W_8-2A^4-12A^2 B'-3(B')^2-12A C'=0 .$$

The script uses pseudo-division: multiply the remainder by $D_2$ at each step and subtract the leading multiple of D. It captures the coefficients from degree 12 down through 7 after six steps, so these W coefficients are all scaled by $D_2^6$, harmless in the homogeneous equation. Take the primitive integer gcd of the two final remainders, remove all common factors with $d E D_2$ repeatedly, then take the gcd with the degree-8 test. The resulting table is:

| chart | degree before degree-8 test | final gcd |
|---|---:|---|
| symmetric | 22 | $(p-1)^4$ |
| asymmetric | 30 | 1 |
| vertical | both remainders identically zero | 1 |

Thus only $v=0,r=c=-1/3$ survives. There
$$
 M=P=t^2-1/3,\quad B=M(t^2-4/3),\quad L=t(t^2-1),\quad
 \Delta=(4/27) M,\quad B_{\rm next}(T)=(27/4)L^2(L^2-4/27).
$$
The input B has **four simple roots**. Every inner cubic in the last decomposition is an affine transform of L by the degree-11 and degree-10 comparisons just used. Consequently $B_{\rm next}$ has a **double root**. It cannot itself be the input of another four-to-four step. This rules out the three consecutive fours.


## 3. Five followed by five: the only possible odd pole

Take a segment with $h_i=5$ at indices $0,\ldots,5$. Now $B_i,M_i,L_i$ are pairwise coprime, because the degree-15 denominator $B_{i+1}(T_i)$ divides $\operatorname{lcm}(B_i,M_i^2,L_i^2)$ whose degree is at most 15. It is proportional to their product with the two squares. Let $o_i$ count the distinct odd-multiplicity complex roots of $B_i$. By the cubic ramification count of [R85-X §2](../../round85/r85-X/report.md),
$$ o_i\ge3o_{i+1}-4 .$$
So $o_i\le3$ from index 1 and $o_i=1$ from index 2. The unique odd root is real. Its multiplicity j is 1,3 or 5; the input odd root must map to the next odd root, with input multiplicity equal to output multiplicity times a local degree 1 or 3.

Consider a step with equal odd multiplicities at both ends. Normalize the input variable so the odd root is 0 and the other preimage of the next odd root is 1 (of multiplicity two). Normalize the output parameter by another affine transform so the cubic is
$$ T=t(t-1)^2.$$
This is possible since the odd preimage is simple. We may also rescale F and both reciprocal-square terms by a common positive factor, so M is monic and the input F has leading coefficient 1 at order 4. All scalar signs in the positive square terms are preserved. We write the next rational function in the new parameter as $F_*$.

If $j=5$, the preimage at 1 has pole order 10, larger than any of the disjoint input pole contributions there. If $j=3$, it has order 6, so $L$ must be proportional to $(t-1)^3$. The order-6 term of $F_*(T)$ comes from a nonzero multiple of $t^{-3}(t-1)^{-6}$ and has a nonzero order-5 term as well, which cannot be canceled by $L^{-2}$. The other terms of $F_*$ give poles of order at most 4 there, and the input F and M are regular there in the required sense. This excludes both cases. Thus from index 3 onward the odd multiplicity is 1.

Write
$$ F=(t-a)/(t C(t)^2),\quad C\ \text{monic quadratic},\quad C(0)\ne0,\quad a\ne0.$$
The next denominator is proportional to $z C_*(z)^2$ in the normalized output coordinate z. We have the factorization
$$ C M L\ \text{proportional to}\ (t-1) C_*(T). \tag{5}$$
The three input factors on the left are pairwise coprime. When 1 belongs to the L factor, let $L=\ell(t-1)J$ for monic J. The principal part at 1 from the next simple pole at zero is a multiple of $1/[t(t-1)^2]$. Matching both coefficients with $L^{-2}$ gives
$$ J'(1)/J(1)=1/2. \tag{6}$$

If $C_*$ has a double root $\alpha$, (5) has only one factor of odd multiplicity, at 1. Therefore 1 belongs to L, and $C,M,J$ are squares of linear factors, necessarily real and with distinct roots. Say $J=(t-l)^2$. Equation (6) gives $l=-3$, so $\alpha=T(-3)=-48$. But $T+48=(t+3)(t^2-5t+16)$ has no other real root, a contradiction. Applied from index 3 this shows that both quadratics at the step from index 4 to 5 are squarefree. We analyze that step.

## 4. Assigning fibers in the squarefree case

Each root $\alpha$ of $C_*$ gives a cubic fiber $T(t)=\alpha$. We first show:

* M takes at most one point of a fiber, with multiplicity one.
* L does the same unless it equals a scalar multiple of the entire cubic fiber.

If the fiber has a repeated point it is double since $T'$ has only simple zeros. The repeated point must belong with multiplicity two to M or L by (5) and squarefreeness of C. Denote that polynomial by U. Write $T-\alpha=(t-x)^2(t-z)$ with $x\ne z$. At x, $F_*$ has a double-pole term at $\alpha$ whose composition gives the two leading pole orders 4 and 3. Matching them with $U^{-2}$ forces the logarithmic derivative of $U/(t-x)^2$ at x to be $1/(x-z)$. It cannot be constant, and if linear its zero must be z. This proves the claim here.

Otherwise suppose U takes the distinct points x,y in a simple fiber with third point z. Let $H=(T-\alpha)/U$. If the principal coefficients of $F_*$ at $\alpha$ are $A,B$ of orders 2 and 1, multiplication by $(T-\alpha)^2$ shows
$$ H(x)^2=H(y)^2=-A,\qquad
 H(x)H'(x)/T'(x)=H(y)H'(y)/T'(y)=-B/2. $$
For quadratic U, H is proportional to $t-z$, and the two derivative expressions are opposite nonzero numbers. For cubic U with third zero w other than z, H is proportional to $(t-z)/(t-w)$. Here $w\ne x,y$ by (5). Set $p=x-z,q=y-z,c=w-z$. The two leading values of H must be opposite, since the fractional-linear function is injective. So $2pq=c(p+q)$, in particular $p+q\ne0$. The derivative equality gives $(x-w)^3+(y-w)^3=0$, yielding $p^2+pq+q^2=0$ after substitution. Since $p+q=2-3z$ and $pq=T'(z)$, this is
$$ 6z^2-8z+3=0. $$
But z is real: two preimages in a real cubic U of a nonreal $\alpha$ would require two further conjugate roots, impossible. For real $\alpha$, the selected pair must be real or conjugate, else the omitted conjugate would be w and equal z. Thus the displayed equation is impossible. This proves the claims.

If L takes a whole fiber, then M must take 1 and one point m of the other fiber. At 1 the same principal-part comparison as in (6) gives $1/(1-m)=1/2$, so $m=-1$. Then the other fiber is $T+4=(t+1)(t^2-3t+4)$, giving $C=t^2-3t+4,\ M=t^2-1$. The coefficient of $t^{-5}$ in $F-M^{-2}$ must vanish, giving $a=6$. But the coefficient of $t^{-6}$ is then $-19$, whereas it must be the positive leading coefficient of $L^{-2}$. This excludes a whole fiber.

## 5. Exact norm check for the remaining assignment

There are therefore two simple fibers. Each contributes one point to each of M,L,C; the extra point 1 belongs to L. Write $J=(t-l_1)(t-l_2)$, where $l_i$ are the chosen L points. By (6)
$$ (l_1+1)(l_2+1)=4,\qquad l_1=v-1,\quad l_2=4/v-1,\quad v\ne0. $$
The roots of M and C in this fiber are the other two choices
$$ (2-l_i\pm\sqrt{l_i(4-3l_i)})/2 $$
by dividing $T(t)-T(l_i)$ by $t-l_i$. The signs can be chosen independently.

Here are all the operations of [fibers.py](fibers.py). Dilate the variable by $2v$, so the distinguished root 1 becomes $b=2v$, multiplying the identity by $(2v)^{-4}$ after substituting the old variable $t/(2v)$. The transformed cubic can be written $t(t-b)^2$ by rescaling the next parameter. These are algebraic operations over the complex numbers if necessary. Set
$$
 L_1=v(v-1),\quad L_2=4-v,\qquad A_i^2=D_i=L_i(4v-3L_i),\\
 m_i=2v-L_i+A_i,\quad c_i=2v-L_i-A_i .
$$
Then the roots of the transformed monic M,C are $m_i,c_i$, and those of the transformed monic cubic output polynomial are $b,2L_1,2L_2$. Write z for the scalar multiplying the last reciprocal-square term in this normalization. Define $f_j,m_j',l_j'$ by the following respective series coefficients of $X^j$:
$$
 \prod_i (1-c_i X)^{-2},\quad
 \prod_i (1-m_i X)^{-2},\quad
 (1-bX)^{-2}\prod_i(1-2L_i X)^{-2}.
$$
Matching $t^{-5},t^{-6},t^{-7}$ at infinity gives, using a for the transformed numerator root,
$$
 a=f_1-m'_1,\qquad z=f_2-a f_1-m'_2,\qquad
 E_1=f_3-a f_2-m'_3-z l'_1=0 .
$$
The next simple pole at zero has coefficient $-a b^2/(c_1 c_2)^2$ by the input pole at zero. Comparing its pullback at b to the cubic output gives
$$ E_0=z c_1 c_2-a b m_1 m_2=0 .$$
Indeed $(b-2L_1)^2(b-2L_2)^2=m_1m_2c_1c_2$ by $m_i c_i=4(v-L_i)^2$.

Both expressions live in the basis $1,A_1,A_2,A_1A_2$ over integer polynomials in v. Multiply over both signs of each radical, equivalently for coefficients $p,q,r,s$ in that basis take
$$
 [p^2+q^2D_1-D_2(r^2+s^2D_1)]^2-D_1[2pq-2D_2rs]^2 .
$$
This product vanishes at a common solution even if the radicals specialize degenerately. The resulting polynomials for $E_0,E_1$ have degrees 28,24 and primitive gcd $(v^2-4)^2$, by the exact integer computation in the script. Hence $v=\pm2$, forcing $l_1=l_2$, impossible since they belong to distinct fibers.

This rules out the stretch of fives, completing the proof of (1).

**Boundary.** The state variable and the output polynomials are not assumed unique, but their existence for a long block is a substantive restriction. The proof does not apply merely because the log ratios happen to be near $3/2,2$. No full solution of Erdős #282 is claimed.

