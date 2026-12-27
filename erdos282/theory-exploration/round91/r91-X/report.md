SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R91-X | Two successive defects in arbitrary-degree scalar blocks

**Scope.** This is a paper theorem about actual rational square-greedy words under the finite scalar hypothesis of [R87-X](../../round87/r87-X/report.md). The degree bound on the root polynomials is now arbitrary, not three. The extra local hypothesis is that the two consecutive *incoming* reduced-denominator degrees are minimal; no minimality at the third cut is needed. This is not a solution of Erdős #282. An arbitrary orbit has not been put into these coordinates.

## 1. Setup and results

Pull the next root back to the current variable in R87-X (the map may be the identity inside a row). At a minimal cut the rational remainder function is the reciprocal of a polynomial. Denote the consecutive roots by $Q,N$, choose positive leading signs, and denote the first denominator by $B$. Put
$$
 P=Q^2-B,\quad B_1=Q^4/P-Q^2,\quad A=N^2-B_1 .
$$
Here $B_1$ is polynomial by minimality of the second cut. Assume two strict subtractions, so $P,A$ are nonzero with positive leading coefficients. By the ordinary cells and the small-height specialization bounds of R87-X,
$$
 r=\deg Q>0,\quad l=\deg P\le r,\quad P\mid Q^4,\qquad
 s=\deg N=2r-l/2,\quad k=\deg A\le s.
$$
In particular l is even and the leading coefficient of P is a rational square. All the algebraic assertions below need just these polynomial hypotheses.

Write $K=P/4-A$. If $K=0$ then $P=U^2$ for a rational polynomial U with positive leading coefficient, and
$$ N=Q^2/U-U/2.$$
Indeed $(Q^2-P/2)^2=PN^2$, so P is a square in the rational function field and hence in the polynomial ring. At the actual point $h=U(x)>0$ satisfies $h^2+2N(x)h-2Q(x)^2=0$; by monicity and parity it is an even integer. This gives an **actual Dbl edge**, with the next positive gap $h/2$.

Otherwise put $m=\deg K$. Then

* **No root-type condition:**
$$
 \boxed{ r\le l+k+2m-2\le4\max(l,k)-2. } \tag{1}
$$
If $A$ is a positive constant, necessarily $3l\ge r+2$. Even if both defects move, one must have degree at least $(r+2)/4$ in the common variable.
* **All odd-multiplicity zeros of P real:**
$$
 \boxed{m\ge 2r-l.} \tag{2}
$$
Thus $l<r$ forces $k\ge 2r-l$; at $l=r$ equality is the only additional case with $k<r$. This includes square P, for which the stronger $m=s$ holds. In the original logarithmic growth degrees $g=s/r$ and $g_+=2-k/(2s)$ (when the next root is available), the nonsquare case with $l<r$ pays $g_+\le1+1/g$. No hypothesis is made that $A$ itself has real roots.
* In the nonsquare real-odd-root case, equality in (2) forces **every** zero of P real, and every multiplicity either one or two. All double zeros are in the open negative intervals of its squarefree part. There are additional interlacing restrictions below.
* For $l=r$ and **squarefree** P, the case $k=0$ has just a cubic Chebyshev form, even if P has nonreal zeros. Its constant $A$ is **not a rational square**. Thus if one further rational polynomial root is available, this case cannot occur. In particular, an earlier nonconstant defect whose zeros are all simple and real cannot immediately precede a constant defect in the interior of the scalar block.

These are adjacent restrictions, not a bound on how often minimal denominators must occur.

## 2. A low-degree polynomial with many zeros

Use the branch of $\sqrt P$ positive near positive infinity and put
$$ G=Q^2-P/2,\qquad H=G/\sqrt P,\qquad H^2-N^2=K.$$
The two leading coefficients are equal, hence $H-N$ has growth degree $m-s$. Consider the polynomials
$$
 D=(2P G'-P' G)N-2P G N'=2P^{3/2}(H'N-HN'),\qquad T=A P'-P A',
$$
$$
 \Phi=4A D^2-P^2 T^2.
$$
Primes here mean derivatives in the common variable. Let $p_0,k_0$ be the leading coefficients of P,K. Subtract N from H in the Wronskian. Since $m\le s$, its leading term is $k_0(m-2s)t^{m-1}/2$, including the case $m=s$ when the difference starts with a constant. Thus D has growth degree $3l/2+m-1$ and leading coefficient $p_0^{3/2} k_0(m-2s)$. If this degree were negative we already have a contradiction to polynomiality.

In fact $\Phi\ne0$ and
$$ \deg\Phi=k+3l+2m-2. \tag{3}$$
If $k\ne l$, use $\deg T\le k+l-1$; the first term wins since $2m>k+l$. If $k=l=m$, the leading terms in T cancel and the same conclusion follows. If $m<l=k$, write $T=PK'-KP'$ and note that A has leading coefficient $p_0/4$. The candidate leading coefficient in (3) is then
$$
 p_0^4 k_0^2\big((m-2s)^2-(m-l)^2\big)>0
$$
because $s>l>m$.

At a complex zero of Q let $a=\operatorname{ord}Q,\ b=\operatorname{ord}P$, so $0\le b\le4a$. We claim
$$
 \operatorname{ord}\Phi\ge
 \begin{cases}
 2a-1& b=0,\\
 3b+2a-2&0<b\le 2a,\\
 2b+4a-2&2a<b\le4a.
 \end{cases} \tag{4}
$$
For $b>2a$ one has $\operatorname{ord}G\ge2a$, $\operatorname{ord}D\ge b+2a-1$ and $\operatorname{ord}T\ge b-1$. For $b\le2a$, use
$$ 2ND=2(2PG'-P'G)N^2-2P G(N^2)'.$$
Replacing $G$ by $-P/2$ and $N^2$ by A gives $-P T$; both substitutions cost errors of order at least $2a$ before differentiation, since $Q^4/P-Q^2$ has order at least $2a$. Thus $2ND+PT$ has order at least $b+2a-1$. The other factor $2ND-PT$ has order at least $\max(0,2b-1)$, and $\operatorname{ord}D\ge\max(0,2b-1)$. Now use
$$ \Phi=(2ND+PT)(2ND-PT)-4(N^2-A)D^2.$$
This proves (4) without assuming that A and Q are coprime.

Let $z_Q,z_P$ count distinct complex zeros. Summing (4) gives the stronger form
$$
 2r-z_Q-z_P-\sum_{Q(\alpha)=0}(b_\alpha-2a_\alpha)_+
          \le k+2m-2 . \tag{5}
$$
Use $z_Q\le r$ and $z_P+\sum(b-2a)_+\le l$ to obtain (1).

## 3. Positive moments on the real cuts

Write $P=C^2 p$ with C positive leading and p monic squarefree. If p is constant then $C\mid Q^2$ from $P\mid Q^4$. Thus H is polynomial and $m\ge s$ from $H\ne N$, giving the stronger claim. Otherwise suppose all zeros of p are real, write $\deg p=2d,\ \deg C=c_0$, and list its zeros in increasing order as $a_1,b_1,\ldots,a_d,b_d$. Write $I_j=(a_j,b_j)$. The polynomial
$$ U=Q^2/C-Cp/2 $$
is defined since $C\mid Q^2$. We have $H=U/\sqrt p$. For any polynomial J the coefficient of $t^{-1}$ at infinity in $JH$ is
$$
 \frac1\pi\sum_{j=1}^d(-1)^{d-j}
 \int_{I_j} \frac{J(x)U(x)}{\sqrt{|p(x)|}}\,dx. \tag{6}
$$
Indeed cut the plane on the closed intervals and take the product of the d branches $\sqrt{(t-a_j)(t-b_j)}$ asymptotic to t. On the upper side of $I_j$ the boundary value of $\sqrt p$ is $i(-1)^{d-j}\sqrt{|p|}$. Shrink the coefficient contour onto these cuts; the endpoint arcs tend to zero by the inverse square-root bound.

In each gap $(b_j,a_{j+1})$ choose one point and let L be the monic polynomial of these $d-1$ roots. With $J=CL$ the integral is positive: $CU=Q^2-P/2$ and p is negative on the intervals. Since J has degree $l/2-1$, the growth degree $m-s$ of $H-N$ must be at least $-l/2$, proving (2).

For equality, observe that on each interval away from finitely many zeros U has the sign of C. Therefore a sign test J in (6) can also be made by taking one simple root at each *odd* zero of C strictly inside the intervals, then at most one per gap as needed to get the required signs on successive intervals, and choosing the overall sign. If any degree of C were left over, this J would have degree below $l/2-1$, a contradiction. Hence C is squarefree, all its zeros lie strictly inside these intervals, and all are distinct from the zeros of p. This proves the multiplicity assertion. It also forces $Cp\mid Q$, since $P\mid Q^4$.

### Endpoint signs when A is constant

For equality with constant $A>0$ we have $l=r$, and the preceding $U$ is divisible by $Cp$. For the earlier monic gap polynomial L, set
$$ D_0(z)=C(z)L(z)(H(z)-N(z)). $$
This is $O(1/z)$ and has the Cauchy-transform representation off the cuts
$$
 D_0(z)=\int\frac{d\mu(x)}{z-x},\qquad
 d\mu(x)=\frac{|L(x)|(Q(x)^2-P(x)/2)}{\pi\sqrt{|p(x)|}}\,dx
 \quad (x\in\bigcup I_j).
$$
The same contour proof as (6) gives it, with no polynomial part. It has precisely one zero in each open gap (the chosen zero of L), since the derivative is strictly negative there. It is negative to the left of all intervals and positive to the right. At an endpoint H tends to zero, and $N^2=A$ there, from $Cp\mid Q$. Thus D has negative left endpoint values and positive right endpoint values on every interval (here D denotes $D_0$, not the Wronskian). In particular
$$
 \operatorname{sgn} N(a_j)=\operatorname{sgn}(CL)(a_j),\qquad
 \operatorname{sgn} N(b_j)=-\operatorname{sgn}(CL)(b_j).
$$
At each root $\xi$ of C we again have $N(\xi)^2=A$. The boundary derivative of $D_0$ from above is $-C'(\xi)L(\xi)N(\xi)$ since H vanishes there. By the integral formula it is strictly negative: the density has a double zero there, so the integrand for the derivative is dominated along the vertical approach. Consequently
$$ \operatorname{sgn} N(\xi)=\operatorname{sgn}(C'L)(\xi). $$
On each closed interval the prescribed signs alternate along the endpoints and intervening roots of C, and across each gap the two signs agree. These additional restrictions do not say that every zero of Q is real.

## 4. The squarefree endpoint

Suppose $P$ is squarefree, $l=r$ and $A$ constant. Then $Q=aP$ for a positive rational a, and
$$ N^2=Z(P),\qquad Z(y)=a^4 y^3-a^2 y^2+A.$$
If Z had three distinct roots then the three pairwise coprime factors $P-\alpha$ would each be a polynomial square over $\mathbb C$. Even two would be impossible since their difference is a nonzero constant. As $A>0$, the repeated root can only be $2/(3a^2)$, and
$$ A=4/(27a^2),\qquad Z(y)=a^4(y-2/(3a^2))^2(y+1/(3a^2)).$$
Consequently $P=W^2-1/(3a^2)$ with W a rational polynomial and $N=a^2 W^3-W$ after choosing the sign. Conversely this identity holds algebraically. A is not a rational square. If the third root is a rational polynomial after pullback, its squared leading coefficient has to be the squared leading coefficient of $N^2$ divided by A, by the ordinary cell and the exact post-N inverse $N^4/A-N^2$. This is impossible. No minimality at the third cut is being used.

## 5. Checks and boundary

Run **python3 -B verify.py** in this directory. It constructs polynomial examples by taking the positive part of the square root at infinity, checks (3)–(5) by exact rational arithmetic and synthetic divisions, and separately tests the equality identities and alternating signs on a family built from ordinary Chebyshev polynomials. These are polynomial tests, not assertions that every formal row lifts to an integer orbit.

Repeated real roots at the endpoint are not disposed of by §4. Roots of nonreal odd multiplicity do not give the positive measure in §3. Neither restriction proves that a general rational orbit has a sequence of minimal cuts, much less a scalar description.
