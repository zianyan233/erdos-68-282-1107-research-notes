SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R95-X | A common norm for every shortest square-class circuit

For the **original square-greedy problem**, not a variant. Consider a hypothetical infinite rational orbit. Its late roots are ordinary by [R80-X §1](../../round80/r80-X/report.md); write $\lambda=\liminf_i\log n_{i+1}/\log n_i$. For each integer $d\ge2$ let $\theta_d$ be the unique number in $(1,2)$ with
$$
 \boxed{\quad (\theta_d-1)(\theta_d^{d+1}-\theta_d)=2^{d+1}-4 .\quad}       \tag{1}
$$

**Theorem.** If $\lambda>\theta_d$, every sufficiently late window of $d+1$ consecutive pre-root remainders is linearly independent modulo rational squares. The first thresholds are $1.86516155\ldots,1.95291966\ldots,1.98113983\ldots$. The first is exactly the three-cut threshold of [R94-X](../../round94/r94-X/report.md). In general $2-\theta_d\sim2/((d+3)2^d)$.

**Edge of the theorem.** For each fixed d there are $\epsilon_d,c_d>0$ such that if $\lambda>\theta_d-\epsilon_d$, every sufficiently late dependent window of length $d+1$ has **exactly one** nonempty relation:
$$ [R_0 R_1 R_d]=1 . $$
Here and below indices are relative to the window. Write $R_0=A/B$ in lowest terms and $U=A n_0^2$, $J_*=2^{d-1}-1$. In such a window one has the additional positive-integer restriction
$$
 \boxed{\quad 2^{8J_*-1}\, U^{\,2^{d+1}-4}\, n_1^2/n_{d+1}^2
      = \text{positive integer} + O_d(n_0^{-c_d}) .\quad}               \tag{2}
$$
There is no bound on the number of different classes in the hypotheses. This is a growth-dependent obstruction; it does not settle whether arbitrary rational inputs terminate.

## 1. Raw data, normalized variables, two parities

Let $P_0=A,B_0=B$ and $P_{i+1}=P_i n_i^2-B_i,\ B_{i+1}=B_i n_i^2$ without reduction. Then $R_i=P_i/B_i$. Introduce
$$
 C=P_1,\quad T=U-C/2,\quad Z=U(U-C)=T^2-C^2/4,\quad
 s_i=P_{i+1}\prod_{j=0}^{i-1}P_j^{\,2^{i-1-j}}\quad (1\le i\le d),
$$
and polynomials in T with dyadic rational coefficients
$$
 F_i=Z\prod_{1\le j<i}F_j+s_i .
$$
At the actual T, $U-C=B$ and
$$
 F_i=\left(\prod_{j<i}P_j^{\,2^{i-1-j}}\right)P_i n_i^2,\qquad
 [F_i]=[R_{i-1} R_i].                                               \tag{3}
$$
For the equality induct on i: $F_1=AB n_0^2+A P_2$, and the product multiplying $P_{i+1}$ in $s_i$ squares and gains a factor $P_i$ at the next step. This is the scaled version of [R52-X §1](../../round52/r52-X/report.md). In particular $A^2\mid F_i$ at actual T for $i\ge2$.

Take any relation among the states involving both endpoints 0 and d. Express it in the basis change $[AB],[F_1],\ldots,[F_d]$. The last factor is selected; **exactly one** of $AB,F_1$ is selected since $[R_0]$ occurs in just those two generators. Thus
$$
 G=\prod_{i\in S}F_i,\qquad d\in S\subseteq\{2,\ldots,d\},\qquad
 J=\sum_{i\in S}2^{i-2}\le J_*,
$$
and precisely one of the following descriptions applies to the chosen relation:
$$
 \begin{array}{c|cccc}
 & E^2 & L & M & D \\\hline
 \text{odd cardinality}& ABG & Z   & AB n_0 & AB\\
 \text{even cardinality}& F_1G & F_1 & F_1 & F_1
 \end{array}                                                       \tag{4}
$$
Here E is the positive integer square root. In both cases $E=M\sqrt{G/L}$ and $M^2=DL$.

## 2. A norm on an integer grid

Since $\deg_T G=4J$ and $\deg_T L=2$, both even polynomials in T, write at infinity
$$
 \sqrt{G/L}=T^{2J-1}\sum_{r\ge0} b_r T^{-2r},\quad b_0=1,\qquad
 Q=\sum_{0\le r<J} b_r T^{2J-1-2r}.
$$
We use formal coefficients and below justify evaluating on the positive branch. Define
$$
 I=(E-MQ)^2/D-b_J^2
   =L(\sqrt{G/L}-Q)^2-b_J^2 .                                     \tag{5}
$$
Then **$2^{8J} I$ is an integer**. In the odd case, $A^2\mid G$ and $E^2=ABG$ give $A\mid E$; in either case $E^2/D=G$ and $M/D$ is an integer. The formal series in $T^{-2}$ is obtained by products of normalized factors and their square roots or inverse square roots. At index r the $C^2/4$ terms cost at most $4^r$ in denominators and binomial coefficients together cost at most another $4^r$ (use $4^k{\pm 1/2\choose k}\in\mathbb Z$). Thus $2^{4r}b_r$ is integral. Substitution of the half-integer T shows $2^{4J}Q$ integral, as required.

Suppose $[R_0]\ne1$ and $[R_0R_1]\ne1$. If $I=0$ and $b_J\ne0$, then D is a rational square, contradicting one of these exclusions. If $I=b_J=0$, then $G=LQ^2$ at the actual T and therefore
$$
 L\mid 2^{8J}G,\qquad
 L\mid 2^{8J}\prod_{i\in S}s_i .                                    \tag{6}
$$
The latter holds since either candidate for L divides each $F_i-s_i$ for $i\ge2$. Showing the right side of (6) smaller than L thus suffices to exclude zero. This replaces the step of deriving a polynomial identity from a single equality of values.

## 3. Binary coefficient estimates

Put $n=n_0$. Fix $t$ sufficiently near $\theta_d$, with $1<t<2$, and require $n_{i+1}\ge n_i^t$ for $0\le i\le d$. For fixed d the ordinary cells give
$$
 \frac{C}{U}=\frac{n^2}{n_1^2}(1+O(n^{-1})),\qquad
 \frac{s_i}{U^{2^i}}=\frac{n_i^2}{n_{i+1}^2}(1+O_d(n^{-1})).
                                                                         \tag{7}
$$
Indeed $s_i/(F_i-s_i)=n_i^2 R_{i+1}$ and $F_i-s_i=Z\prod_{1\le j<i} F_j$. Induct using $Z/U^2=1+O(n^{-1})$ and $n_i^{2-2t}\ll n^{-1}$; also $T/U=1+O(n^{-1})$. No upper bound on the jumps enters (7).

Assign $C^2,s_1$ index 1, and $s_i$ index $2^{i-1}$. Every $b_r$ is weighted homogeneous of index r, since this holds in the normalized polynomials and is preserved by the binomial expansion. After scaling by $T^{-2r}$ the cost of $s_i$ is $O_d(n^{-2(t-1)t^i})$; $C^2$ costs $O(n^{-4(t-1)})$, strictly smaller than the bound for $s_1$. For each nonnegative integer r write
$$
 r=\sum_{i=1}^d m_i 2^{i-1},\qquad m_i\in\{0,1\}\ (i<d),\quad m_d\ge0,
 \qquad H(r)=(t-1)\sum_{i=1}^d m_i t^i .
$$
This binary decomposition minimizes the cost exponent over all partitions into the permitted indices: replacing two copies by the next index lowers the cost strictly since $t<2$. For some constant $K_d$,
$$
 |b_r|T^{-2r}\le K_d^{r+1} n^{-2 H(r)} .                            \tag{8}
$$
For example, the coefficient absolute sums are bounded exponentially by expanding the finitely many normalized polynomial factors $(1+p)^{\pm1/2}$ using coefficient absolute values, evaluating the resulting majorants at a fixed small positive argument with each $|p|$ majorant less than $1/2$. This and the bounds in (7) prove (8).

There is a uniform positive lower bound for $H(r+1)-H(r)$ at these t. A carry ending at index i gives exactly $t-(2-t)t^i$, positive if $(2-t)t^{d-1}<1$. At $t=\theta_d$ use
$$
 2=(2-t)(t^{d+1}-t)+(2^{d+1}-t^{d+1})-(2-t)
   \ge (2-t)((d+1)t^d-1),
$$
which suffices, and then continuity. The upper bound on the increment is $H(1)=t(t-1)<2$. In particular (8) makes every tail after a fixed r geometrically small for large n, on the branch positive at infinity and at the actual T (the normalized factors differ from 1 by $o(1)$ throughout the interval from T to infinity).

## 4. Optimization

Write $L=T^2+\ell$, so $|\ell|T^{-2}\ll n^{-2H(1)}$. Equations (5) and (8), subtracting the constant term, give
$$
 I=O_d\left(U^{4J} n^{-2(H(J)+H(J+1))}\right).                       \tag{9}
$$
Indeed the first correction is $(2b_J b_{J+1}+\ell b_J^2)/T^2$; the second summand obeys the same bound by $H(J+1)-H(J)\le H(1)$. All subsequent terms have a strict extra power saving by the positive increments.

In a late window on a single infinite rational orbit with $t<\lambda$, one has
$$ U\le n^{2/(t-1)+o(1)}.$$
The denominator B divides a fixed earlier denominator times the product of preceding squared roots, whose logs sum geometrically backwards. Also $B\sim U$. Thus the log exponent in (9), divided by two, is at most
$$ 4J/(t-1)-H(J)-H(J+1)+o(1).                                      \tag{10}$$
This is maximized strictly at $J=J_*$ since each H increment is less than 2. At that J, $H(J)=t^d-t$ and $H(J+1)=(t-1)t^d$. Hence its maximum without the $o(1)$ is
$$ (2^{d+1}-4)/(t-1)-(t^{d+1}-t).                                  \tag{11}$$
The analogous exponent for $(\prod_{i\in S}s_i)/L$ is at most $(4J-2)/(t-1)-H(2J)+o(1)$, again maximized at $J_*$. There $H(2J_*)=t^{d+1}-t^2$, so at $t=\theta_d$ the bound without the $o(1)$ is $t(t-1)-2/(t-1)<0$. It remains negative in a neighborhood. Thus (6) is impossible there.

The roots in (1) are strictly increasing with d: at $t=\theta_d$, $(t-1)(t^{d+2}-t)=t(2^{d+1}-4)+t(t-1)^2<2^{d+2}-4$. Their asymptotic follows by the displayed estimate in §3 (giving $2-\theta_d=O(1/(d 2^d))$ since $\theta_d^{d+1}\gg 2^d$ by (1)) and the mean value theorem at 2.

For the main theorem now take $t$ slightly above $\theta_d$ but below $\lambda$. Then (11) is negative, so (9) forces $I=0$ on its integer grid. Singletons and adjacent pairs are eventually absent by [R94-X §5](../../round94/r94-X/report.md) and [R93-X §1](../../round93/r93-X/report.md). Induction on d excludes all proper subwindows. A remaining relation must use both endpoints, contradicting §2. This proves the theorem.


## 5. The equality scale

Now take t slightly below $\theta_d$, but still above all preceding thresholds. At $\theta_d$ the exponent in (10) is strictly negative except for $J=J_*$. Thus shrinking this neighborhood on the left excludes every proper subset of $\{2,\ldots,d\}$ by the same norm argument. For the full subset the extremal monomials of $b_J$ and $b_{J+1}$ are respectively
$$ \prod_{i=1}^{d-1} s_i,\qquad s_d.$$
These are the unique monomials with their binary minimum costs. All others have a strictly positive extra cost at the threshold by the strict carry rule, including any replacement of $s_1$ by $C^2$. The cost of $\ell b_J^2$ in (9) is strictly greater too, since $J_*$ ends in at least one 1 in binary. As d is fixed, all these inequalities and the power savings of the higher tails persist for t sufficiently close to the threshold. More explicitly, at the threshold each error has a log exponent bounded above by a negative number depending only on d in the units of (10); there are only finitely many costs to check through index $J+1$, and subsequent indices are bounded geometrically by the positive increment estimate of §3. Hence after shrinking the neighborhood all errors are $O_d(n^{-c_d})$ for some $c_d>0$.

To compute the coefficients, write $V=\prod_{2\le i<d} F_i$. Then
$$ G/L= V^2 K + s_d V/L,\qquad
 K=F_1\text{ in the odd case},\quad K=Z\text{ in the even case}.$$
The $s_d$ term first occurs at index $2^{d-1}=J+1$ in the normalized series, with coefficient $1/2$ after the square root. Through index J use $V\sqrt{K}$. The polynomial V has normalized degree $J-1$ in $T^{-2}$, so a contribution at index J requires a positive index from $\sqrt K$. In the even case this must contain $C^2$; the binary minimum monomial of $b_J$ is absent. In the odd case this monomial has coefficient $1/2$: modulo $C^2$, the constant term in T of V equals $\prod_{2\le i<d}s_i$, and the required first term in $\sqrt K/T$ is $s_1/(2T^2)$.

Consequently even parity still gives $I=o(1)$ and is impossible. In odd parity
$$
 I=\frac{\prod_{i=1}^d s_i}{2T^2}+O_d(n^{-c_d})
  =\frac{U^{4J_*} n_1^2}{2 n_{d+1}^2}+O_d(n^{-c_d}).
$$
Here (7) telescopes and its relative $O_d(n^{-1})$ error gives an absolute power saving since (11) vanishes at the threshold. As $2^{8J_*}I$ cannot be zero and the main term is positive, this integer is positive eventually. Finally $[AB]\prod_{i=2}^d[F_i]=[R_0R_1R_d]$ by (3). These give all the claims of (2).

## 6. Reproduction and boundary

Run **python3 -B verify.py** here. It tests the norm and zero-divisibility implications on ordinary rational windows, computes extremal coefficients by an independent truncated-series recurrence, and checks the threshold inequalities with rational arithmetic. These checks are not substitutes for the infinite-orbit argument. The theorem gives neither a lower bound of the required size for $\lambda$ nor an upper bound for the rank of a general trajectory.

