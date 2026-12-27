SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R38-X, part I | Iterating across the rounding discontinuities

This is a paper argument for a local lemma. [Part II](report.md) transfers it to the original rational grid. No primes, independence of digits or hypotheses about the input distribution are used in the lemma.

## 1. Statement

For $x>1$ put
$$ m=\lceil x\rceil,\quad \theta(x)=m-x,\qquad
 \mathcal T(x)=(x^{-2}-m^{-2})^{-1/2}
 =x^{3/2}\theta^{-1/2}\frac{1+\theta/x}{\sqrt{2+\theta/x}}
 \quad(\theta>0). $$
Record the successive offsets $\theta$ under this map. At an integer the offset is zero, and we **pad all later offsets by zero**. This is exactly the ordinary square greedy operation in inverse-root coordinates, with a convention only for counting after termination.

Let $Q\to\infty$, $\eta=\exp(-\log Q/\sqrt{\log\log Q})$ for large Q. Work along any sequence of real intervals I containing N consecutive integers and positive smooth functions X on I, with fixed constants $A>b>0$, $A/b\notin\mathbb Z$. Suppose
$$ N=Q^{b+o(1)},\qquad
 |X^{(i)}(w)|=Q^{A-i b+o(1)}\quad(w\in I,\ i=0,1,\ldots). \tag{1}$$
The bounds are two-sided and uniform in w for each fixed derivative, not uniform in derivative order. Here and below use only the closed interval joining the extreme integer points if necessary.

**Lemma.** For each fixed k the first k offsets starting at $X(a)$, for integers $a\in I$, have box discrepancy $O_{A,b,k}(\eta)$ on $[0,1)^k$. This means an absolute error in proportion, uniformly over boxes, including endpoint conventions. For fixed $A,b,k$ the constant can be taken independent of the sequence once Q is sufficiently large for that sequence.

In particular this is an iterated statement, **not** a claim just about the continuous coordinates before taking ceilings. We prove it by an averaging argument on short arithmetic progressions whose rounding polynomial is known exactly. The length of those progressions will remain a fixed power of Q up to subpower factors, even after any fixed number of applications. Their exponents can deteriorate very rapidly with k.

## 2. Two discrepancy estimates

Write $e(t)=\exp(2\pi i t)$, $d=\lfloor A/b\rfloor\ge1$, $\alpha_i=X^{(i)}/i!$. All power savings in this section are allowed to depend on A,b. For $0\le i\le d$ and integers $0<|l|\le Q$ there exists $\nu>0$ such that
$$ \left|N^{-1}\sum_{a\in I\cap\mathbb Z}e(l\alpha_i(a))\right|\le Q^{-\nu}. \tag{2}$$
Indeed the derivative of order s of $l\alpha_i$ has magnitude between $FQ^{-\xi}N^{-s}$ and $FQ^\xi N^{-s}$ for each fixed $\xi>0$ and large Q, where $F=|l|Q^{A-ib}$. Take an integer $s\ge3$ with $(A+1)/s<b/2$. Use $H=\lfloor NF^{-1/s}\rfloor$ and $s-2$ applications of the translated Cauchy estimate, as in [R37 §2](../../round37/r37-X/report.md). For clarity, on a subinterval a normalized sum of absolute value D satisfies
$$ D^2\ll 1/H+H^{-1}\sum_{1\le h<H}D_h ,$$
where $D_h$ is the absolute sum of the differenced phase on the intersection normalized by N. This follows by averaging H translates with zero extension and applying Cauchy. After raising to power $2^{s-2}$ and iterating, the last sums have second derivatives of constant sign and magnitude $Q^{\pm\xi}\Lambda$, with $\Lambda=F\prod h_j/N^s$, by integration. The ordinary second derivative bound in [R35 §2](../../round35/r35-X/report.md) gives normalized size
$O(Q^{O(\xi)}(\sqrt{\Lambda}+1/(N\sqrt{\Lambda})))$: partition the monotone first derivative into unit strips, remove the parts within $\sqrt\Lambda$ of an integer and telescope on the remaining increments. The factor accounts for both derivative bounds; for $\Lambda$ large the trivial bound suffices. Averaging by $\sum_{h\le H}h^{-1/2}\le2\sqrt H$ gives
$$ D^{2^{s-2}}\ll_s H^{-1}+Q^{O_s(\xi)}(F^{1/s}/N+F^{-1/s}). $$
The lower endpoint $A-db$ is strictly positive. Taking $\xi$ small proves (2).

We recall an elementary discrepancy conversion used twice. In fixed dimension D, power-small nonconstant Fourier averages for integer vectors of sup norm through $Q^\zeta$ give power-small discrepancy, decreasing the cutoff if needed. To see this, convolve expanded and contracted boxes with the product of the kernels
$K_R(t)=R^{-1}|\sum_{0\le j<R}e(jt)|^2$. Each has integral one and mass $O(R^{-1/2})$ farther than $R^{-1/2}$ from zero by the sine formula. Expand or contract each side by that distance, allowing empty or full intervals, to sandwich the indicator up to $O_D(R^{-1/2})$ in pointwise additive error. The nonconstant terms cost at most $(2R)^D$ times the Fourier bound. Take R a sufficiently small positive power of Q. This also handles intervals crossing the origin and singletons. In particular the first offset alone has power-small discrepancy by (2), since $\theta(x)=\{-x\}$.

Choose a fixed $\mu>0$ so small that
$$ (d+1)\mu<\tfrac14\min\{b,(d+1)b-A,1\} ,\qquad H_0=\lfloor Q^\mu\rfloor . $$
For all but $O(N Q^{-\sigma})$ points a, the vectors indexed by $1\le h\le H_0$,
$$ (h\alpha_1(a),\ldots,h^d\alpha_d(a))\pmod1 \tag{3}$$
have box discrepancy $\le Q^{-\sigma}$ for some $\sigma>0$.

To prove this, fix a nonzero frequency vector of size $\le Q^\zeta$, $\zeta<1/4$, and let i be its last nonzero coordinate. Apply $i-1$ translated Cauchy differences in h with step bound $H_0$ to its polynomial Fourier sum normalized by $H_0$ (none if $i=1$). The final phase is linear in h with slope $i!l_i\alpha_i(a)\prod h_j$, where $l_i$ is the last frequency. For each fixed list of shifts the **mean square over a** of the last normalized sum is $O(1/H_0+Q^{-\nu})$: expand the square, count the diagonal, and apply (2) to each nonzero difference, since $i! Q^\zeta H_0^i\le Q$ for large Q. Its constant term cancels. Thus, by Cauchy and taking the fixed roots of the moment bounds, the original absolute average in h has mean over a at most $O(Q^{-c})$ for some $c>0$ independent of $\zeta<1/4$. Markov and a union bound with $d\zeta<c/4$ give power-small simultaneous Fourier bounds off a power-small exceptional set. The discrepancy conversion proves (3). No pointwise Diophantine hypothesis on any coefficient is made.

## 3. Selection of progressions and stability of the selection

Let $w_1=1$, $w_i=2i$ for $2\le i\le d$, $W=\sum_i w_i$. Choose $\lambda>0$ so small that
$$ \lambda<\mu/10,\quad W\lambda<\sigma/4,\quad
 10(d+1)\lambda<(d+1)b-A,\qquad (3A/2)/\lambda\notin\mathbb Z. \tag{4}$$
Write $R=Q^\lambda$, $L=\lfloor R\eta^2\rfloor$. Unlike a shorter trial length, this makes the next interval length $Q^{\lambda+o(1)}$. Mark the pair $(a,h)$ when the centred representatives $c_i$ in (3) satisfy
$$ R^{-1}\le c_1\le2R^{-1},\qquad |c_i|\le R^{-2i}\ (2\le i\le d). $$
Let V be this box's volume, $V=2^{d-1}R^{-W}$. The **outer** mark enlarges each side at both ends by $\eta R^{-w_i}$. Off the exceptional set of (3), both counts of h per base are $H_0 V(1+O_d(\eta))$ since $Q^{-\sigma}=o(\eta V)$. Even giving all shifts to exceptional bases costs $o(\eta N H_0 V)$ in total.

If $(a,h)$ is marked and $a+jh\in I$ for an integer $|j|\le L$, then $(a+jh,h)$ is outer marked. Indeed the translated i-th coefficient modulo one is
$$ \sum_{s=i}^d {s\choose i} c_s j^{s-i}
   + O_d(Q^{A-(d+1)b+o(1)}h^{d+1} R^{d+1-i}). \tag{5} $$
The removed integer coefficients contribute integers by the binomial formula. Terms with $s>i$ cost $O_d(R^{-w_i-1})$, and (4) and the choice of $\mu$ put the error below this size. The zeroth-order offset changes on the circle by $O(\eta^2)$ since the linear term moves at most $2\eta^2$. These estimates hold in either translation direction. For an outer mark one also has the same $O(\eta^2)$ offset motion.

## 4. The next phase is smooth on a marked progression

Take an outer marked base $(a,h)$ with $\eta/2\le\theta(X(a))\le1-\eta/2$ and the forward progression of length L inside I. Define for real $0\le z\le L$
$$ P(z)=\lceil X(a)\rceil+\sum_{i=1}^d(h^i\alpha_i(a)-c_i)z^i,\quad
 X_*(z)=X(a+hz),\qquad D(z)=P(z)-X_*(z). $$
P has integer coefficients. On putting $v=z/R$ we have, uniformly for $0\le v\le L/R$,
$$ D(Rv)=\theta(X(a))-Rc_1 v+O(R^{-2}),\qquad
 X_*(Rv)/X(a)=1+O(Q^{-\kappa}) \tag{6}$$
in each fixed $C^s$ norm for some $\kappa>0$. For the first estimate the terms of degree at least two from marked coefficients contribute $O_s(R^{-2})$; the rescaled remainder and its derivatives through degree d are bounded by $O_s(Q^{A-(d+1)b+o(1)}(H_0R)^{d+1})$ by Taylor's formula. Above d, use directly $Q^{A-sb+o(1)}(H_0R)^s$ for the s-th derivative. The second estimate follows from $H_0R\ll Q^{b-\kappa'}$ for some $\kappa'>0$. These estimates need only real smoothness, not analytic continuation or any bound uniform as $s\to\infty$.

In particular $D$ lies in $(0,1)$, bounded away from each endpoint by at least $\eta/3$ for large Q. At integer j, P is **exactly** the ceiling of $X_*(j)$. Hence the function
$$ Y(z)= X_*(z)^{3/2}D(z)^{-1/2}
       \frac{1+D(z)/X_*(z)}{\sqrt{2+D(z)/X_*(z)}} $$
gives the correct next inverse root at every such point. It satisfies
$$ |Y^{(s)}(z)|=Q^{3A/2-s\lambda+o(1)}\qquad(s\ge0). \tag{7}$$
For both bounds, in the v coordinate divide by $X(a)^{3/2}$. The result differs in each fixed $C^s$ norm from
$2^{-1/2}(\theta(X(a))-Rc_1 v)^{-1/2}$ by a power-small error. Indeed all losses from differentiating reciprocals are bounded by fixed powers of $\eta^{-1}=Q^{o(1)}$. Every derivative of the model has magnitude bounded below by a positive constant depending on s, since $1/2<Rc_1<3$ and the argument is at most one. This prevents cancellation of the leading derivative. Thus Y on $[1,L]$ is another instance of (1), with parameters $3A/2,\lambda$. Nonresonance is guaranteed by (4), regardless of the original Taylor degree.

## 5. Counting back on the original interval

We prove the lemma by induction on k. The first-offset case is proved in §2. For a target $B_0\times B_1$ (one first interval and a box of $k-1$ later offsets), discard bases with initial offset outside $[\eta,1-\eta]$, exceptional bases from (3), and bases within $2LH_0$ of either endpoint. This costs $O(\eta N)$ by (2)–(4). Each remaining target point a contributes
$$ (1+O_d(\eta)) H_0 V L $$
triples $(a,h,j)$ with a marked pair and $1\le j\le L$. Map them injectively to $(w,h,j)$ with $w=a-jh$. By (5) the pair at w is outer marked. Its offset is in $B_0$ enlarged by $O(\eta^2)$ and in $[\eta/2,1-\eta/2]$. The entire forward progression at w lies in I. For each such pair the number of j realizing the remaining target is at most
$$ L\big(|B_1|+O(\eta)\big) $$
by (7) and induction, with $|B_1|$ the box volume. **Uniformity:** for the fixed new exponents, the bounds in (6)–(7) hold uniformly over progressions for each derivative order. If a uniform induction bound failed, selecting violating progressions along a subsequence would give a sequence satisfying the same hypotheses. One can fix the induction constants successively for each pair of exponents, since the only unquantified errors outside the inductive estimate are fixed power savings or $O_d(\eta)$.

By the first-offset estimate there are at most $N(|B_0|+O(\eta))$ eligible w. Their outer-mark count is at most $NH_0V(|B_0|+O_d(\eta))$, including exceptional w by §3. Dividing by the lower triple count per target point gives the required upper bound $N(|B_0||B_1|+O(\eta))$. Apply this upper bound to the disjoint decomposition of the complement into at most $2k$ boxes for the lower bound. Padding zeros ensures the space really is partitioned even at a terminating input. This proves the lemma. Constants may depend on the fixed exponents; the argument never needs a rate uniform in the number of iterates.

**Scope.** This proves a local distribution statement under (1). The [exact model checks](lift.py) alone would not justify averaging over the original grid. In particular a collection of individually convenient progressions with no weight comparison in §5 would be insufficient.
