SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude  
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Track T-C — Reciprocal tails and compression along a terminal chain

## 1. Executive verdicts

* **T-C1 [PROVED].** In the bounded quadratic regime, rational coefficients of controlled height give an **if and only if**: rationality requires the bounded rounding error to equal the *next reciprocal coefficient* eventually, and this suffices. For a periodic real coefficient word of product one we can even dispense with the height hypothesis: all its letters must be rational. Product one alone fails spectacularly: the five-letter example below sums to $1/8$ with **every denominator $1\bmod 8$**, no cancellations, and both rises and drops. It is not a counterexample to odd greedy.
* **T-C2 [PROVED].** The homogeneous transfer/spacing cone has minimum $2^{1-R}$, with a unique projected doubling profile. An adjacent-Pell count improves the **actual** sufficient cap to $1/D_R$ (strictly below the endpoint), where $D_R\sim(5/6)2^{R-1}$. Even after adding the entire Phase 3 terminal-triple menu by backward lifting, this method's threshold is $\Theta(2^{-R})$, **faster** decay than the prefix exponent. The obstruction is a family of simultaneous feasible rays, not an extrapolation of one LP value.
* **T-C2 [OPEN].** The true counting threshold is not defined by a list of upper bounds. We prove $1/D_R\le\Theta_R\le1$ for actual words, with the improved lower bound $\theta_*(3)$ at length three. A cubic ladder gives actual length-$R$ examples with ordinary denominator exponent $5/6+1/(2\cdot3^{R-2})$ and square clearer exponent at most $1/2$. Sparse examples bound the support edge, not the counting threshold. Whether the **actual** counting threshold beats the prefix exponent eventually is unresolved.
* **D [PROVED] — fail as a uniform late-clearance argument.** There is a quantitative lower bound at the clearance cut, including a factor of the entire inert product. The collision law and (34) alone do not force a positive fraction of terminal log-height uniformly in the remaining length. **[EXACT COMPUTATION]** At $1/3$ the debt disappears at step 9 and returns at 16. **[OPEN]** No arbitrarily early *final* clearance on terminating pure-inert inputs is inferred.

Labels govern their subsections. Proofs here are on paper; the script checks finite identities and examples, not Lean kernels or the full Phase 3 tree.

## 2. The map and the exact odd law [PROVED]

The [pinned Formal Conjectures source, lines 29–62 and 88–102](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/282.lean#L29-L102)
deletes the chosen element; index zero is **after** the first subtraction. For infinite $S$ start at $s_0=0,r_0=x$ and, while positive, put
\[
 s_i=\min\{s\in S:s>s_{i-1},\ s\ge1/r_{i-1}\},\qquad
 r_i=r_{i-1}-1/s_i .
\]
This is equivalent: a skipped smaller unused element was already too small and the threshold only increases. Zero is never selected, and a zero remainder stays zero. For finite $S$ one must additionally allow failure when the set is empty. The odd theorem takes $0<x<1$ with odd **reduced** denominator; $1$ is available but not chosen. The square variant takes $[0,\pi^2/6-1)\cup[1,\pi^2/6)$, including the subtraction of $1$ in the upper window. These conventions agree with the archived Shadows.R and InertUpstream trace. The questions in the pinned source are not proofs.

Use $r_{i-1}=a_i/b_i$ reduced, and suppress $i$ for one step. Write $\lceil\cdot\rceil_o$ for the least odd integer at least its argument. At the first step take $n=\lceil b/a\rceil_o$; subsequently take the maximum with $n_{\rm prev}+2$. Then
\[
 e=an-b,\quad g=(e,bn),\qquad (a',b')=(e/g,bn/g).
\]
Here $(\ ,\ )$ denotes gcd. Equality $e=0$ means $a=1,b=n$ and ends the calculation. Otherwise $e>0$; **exactly when the unrestricted odd ceiling is used**, $e<2a$. Equality $e=a$ would make $b=a(n-1)$ even. Both $b'$ and $g$ are odd, so $a'\equiv a-1\bmod2$. The exact next digit is
\[
 n'=\max\{n+2,\lceil (a/e)n^2-n\rceil_o\},
 \qquad bn/e=(a/e)n^2-n.                                      \tag{1}
\]
For an unrestricted $n\ge5$, $bn/e>n^2/2-n>n$, so the next maximum is redundant. This persists. At $9/11$, for example, $3$ leaves $16/33$; the next unrestricted choice is $3$, not the required $5$, which gives $e=47>32$. On any infinite orbit clipping cannot persist forever: consecutive odd reciprocals have divergent sum. Thus (1) eventually has error in $[0,2)$, and $r_i\to0$ (also $r_{i-1}<1/(n_i-2)$ there). The same simple ceiling argument need not apply to arbitrary sparse $S$.

A drop $0<e<a$ gives $a/e>1$, a rise $a<e<2a$ gives $1/2<a/e<1$; these refer to **raw** numerators. In particular $2/(2n-1)$ with odd $n\ge3$ gives $e=1$ and $n'=2n^2-n$. Because $n^2-n+1$ is odd and at least $n+2$ for $n\ge3$,
\[
 n'>n^2-n+1\quad\Longleftrightarrow\quad (a-e)n^2>e .
\]
Thus a drop alone is not the exact test. On an infinite orbit $a_{i+1}<2a_i$ eventually while the digits grow at least quadratically up to constants, so all sufficiently late drops do pass. Rises do not.

Put $P_k=\prod_{i\le k}n_i$, $L_k=\operatorname{lcm}_{i\le k}n_i$, $G_k=\prod_{i\le k}g_i$, with empty values one. Before termination,
\[
 \prod_{i=1}^k a_i/e_i=\frac{a_1}{a_{k+1}G_k},\qquad
 b_{k+1}=\frac{b_1P_k}{G_k}\ \mid\ \operatorname{lcm}(b_1,L_k).
                                                               \tag{2}
\]
The first two equalities telescope; the divisibility follows by subtracting the prefix. At a single step $(b,n)\mid g$; further cancellation is possible. At $8/15$, subtracting $1/3$ leaves $1/5$: $g=9$ and $3\nmid5$. Nor is $n'\mid bn$ a general law: $4/7$ uses $3$ then $5$, and $5\nmid21$. A zero-cancellation return in numerator has coefficient product exactly one; its digits need not be periodic. On any hypothetical infinite odd orbit the sum **must** equal $a_1/b_1$, by the exact remainder and its vanishing limit. An irrationality criterion covering every such orbit would prove termination, not merely describe its limit.

## 3. T-C1 — arithmetic rigidity of the error

### 3.1 The classical boundary [PROVED]

Write $T_i=\sum_{j>i}1/n_j$. If eventually $n_{i+1}\ge n_i(n_i-1)+1$, then
\[
 1/n_j=1/(n_j-1)-1/[n_j(n_j-1)]
 \le 1/(n_j-1)-1/(n_{j+1}-1).
\]
Hence $T_i\le1/(n_{i+1}-1)\le1/[n_i(n_i-1)]$, strictly below the last bound if the step is strict. If the sum has denominator $q$, the positive integers $qP_iT_i$ are nonincreasing eventually, since $n_iT_i\le1/n_i+T_i=T_{i-1}$; every strict step gives a strict decrease. Thus even infinitely many strict steps suffice under the eventual weak inequality. Eventual equality telescopes to a rational. This is a tail proof of the unit-fraction boundary, not a claim that Badea used this proof.

### 3.2 A multi-step and lcm test [PROVED]

Assume increasing integers with $n_{i+1}\asymp n_i^2$ eventually. Define
\[
 h_i=\frac{n_i^2}{n_{i+1}},\quad d_i^*=n_i-1/T_{i-1}
     =\frac{n_i^2}{n_i+1/T_i},\quad
 H_i=P_i/n_{i+1},\quad K_i=P_i/L_i .
\]
Then $T_i=1/n_{i+1}+O(n_{i+1}^{-2})$ by summing a quadratically decreasing tail, $1/T_i=n_{i+1}-O(1)$, and
\[
 H_i/H_{i-1}=h_i,\quad
 \frac{L_iT_i}{L_{i-1}T_{i-1}}
  =\frac{d_i^*}{(L_{i-1},n_i)},\qquad
 L_iT_i=(1+O(1/n_{i+1}))H_i/K_i.                             \tag{3}
\]
The middle identity uses $n_iT_i/T_{i-1}=d_i^*$. Consequently:

1. If $\liminf H_i/K_i=0$, the sum is irrational: the positive numbers $qL_iT_i$ could not all be integers. Equivalently one can use unbounded $K_i\prod_{j\le i}c_j$ when $n_{i+1}=c_i n_i^2-n_i+O(1)$ with $c_i$ bounded above and away from zero: the relative errors in $h_ic_i=1+O(1/n_i)$ are summable and the infinite product is positive. When the prefix products of the coefficients are bounded above and away from zero, any unbounded accumulated lcm compression suffices. In particular a hit $n_{i+1}\mid b_i n_i$ in the odd setting implies $n_{i+1}\mid b_1 P_i$ by (2), hence $L_{i+1}\mid b_1 P_i$ and $K_{i+1}\ge n_{i+1}/b_1$. Infinitely many such hits contradict rationality in the bounded-product regime.
2. An exact multi-step descent works without an asymptotic sign guess. For consecutive disjoint blocks $(s,t]$ covering a tail, if $\prod_{i=s+1}^t d_i^*\le K_t/K_s$ always and strictly infinitely often, (3) contradicts rationality. A **digits-only** sufficient upper bound for each $d_i^*$ is $n_i^2/(n_i+n_{i+1}-C)$ for all large $i$, whenever $n_{i+2}\ge\lambda n_{i+1}^2$ eventually and $C>1/\lambda$: indeed $n_{i+1}-1/T_i\le n_{i+1}^2 T_{i+1}\le1/\lambda+o(1)$. This handles mixed signs within blocks.
3. For an exact digits-only test even with slow compression, for each integer $q>0$ let $z_i$ be the nearest integer to $qL_i/n_{i+1}$ (ties arbitrary). Rationality is equivalent to **some** $q$ satisfying eventually
\[
 z_i=(L_i/L_{i-1})z_{i-1}-qL_i/n_i .                          \tag{4}
\]
Indeed $H_i=\exp(O(i))$ from the bounded ratios and $n_i$ grows doubly exponentially, so $qL_i(T_i-1/n_{i+1})=o(1)$. For rational sums with denominator $q$ the rounded integer is exact. Conversely divide (4) by $qL_i$ and telescope, using $z_i/(qL_i)\to0$. The test is an infinite criterion, not a finite decision procedure.

### 3.3 Locking the next letter [PROVED]

**Theorem.** Suppose $n_{i+1}=n_i^2/d_i-n_i+O(1)$, with $d_i$ in a compact subinterval of $(0,\infty)$. Assume $d_i$ rational with reduced denominator $v_i$ satisfying
\[
 v_i L_{i-1}/n_i=o(n_i^2).                                    \tag{5}
\]
Then the reciprocal sum is rational **if and only if**
\[
 \boxed{n_{i+1}=n_i^2/d_i-n_i+d_{i+1}\quad\text{eventually}.}    \tag{6}
\]
In particular (5) holds for any finite rational alphabet, and even for $v_i\le n_i^{2-\delta}$ with fixed $\delta>0$.

**Proof.** The exact formula for $d_i^*$ gives $d_i^*=d_i+O(n_i^{-2})$; the linear shift cancels in the denominator. For a rational sum, put $Z=qL_{i-1}T_{i-1}\in\mathbb N$. Then $d_i^*=n_i-qL_{i-1}/Z$, $Z\asymp_q L_{i-1}/n_i$. A nonzero difference from $d_i$ is at least $1/(v_i Z)$, impossible by (5). Substituting $d_i^*=d_i$ twice gives (6). Conversely set $U_{i-1}=1/(n_i-d_i)$ eventually. Equation (6) gives $U_{i-1}-1/n_i=U_i$ and $U_i\to0$; one such rational tail suffices. The height assertion uses $L_{i-1}/n_i\le H_{i-1}=\exp(O(i))$.

**Balanced real alphabets.** If $c_i=1/d_i$ is periodic of product one, then rationality forces all letters rational and (6) eventually. Indeed $H_i$ stays bounded, so $Z$ stays bounded and the bounded $d_i^*$ range over a finite rational set. Along each phase $d_i^*\to d_i$. This also works for any recurrent finite real alphabet with bounded $H_i$. For algebraic or irrational phases no unsourced independence conjecture is needed in this case. A product merely close to one on average does not by itself bound $H_i$.

**Why this stops short of #282.** In odd greedy $d_i=e_i/a_i$ already equals $d_i^*$ on an infinite orbit. Formula (6) is then the next exact overshoot, not a contradiction. In (3) one has exactly $L_iT_i=a_{i+1}G_i/(b_1K_i)$; in particular $K_i\mid G_i$ by (2) and $b_{i+1}\mid b_1L_i$. The archived odd STATUS reports a forced ceiling-16 word $(8,11,16,13,16,11,8,13)$ under an infinite-tail hypothesis, not existence. The archived 2026-12-19 Shadows.lean, theorem odd_shadow, gives terminating replacements for finite positive prefixes with controlled congruences and a square multiplier on denominators, **not** a fixed-input infinite orbit. The 2026-12-20 Global.lean, test_transcendental, concerns a passing real **growth parameter** $t$, not the reciprocal sum. Neither theorem changes the rational tail identity.

### 3.4 Counterfamilies [PROVED]

* **Constant $c=1/2$.** Take even $n_1\ge6$ and $n_{i+1}=n_i^2/2-n_i+2$. All terms are even and increasing. Equation (6) with $d_i=2$ gives sum $1/(n_1-2)$. For eventually odd digits this same bounded-error coefficient forces irrationality: (6) would give half-integers. At $c=1$, the odd Sylvester tail starting at $3$ sums to $1/2$.
* **Nonconstant product-one, odd, zero cancellation.** Start $b_1=8+136j$, $j\ge0$, and repeat the numerator word $(1,1,17,1,1)$. Put
\[
 n_i=(b_i+a_{i+1})/a_i,\qquad b_{i+1}=b_i n_i .
\]
At a block start $b\equiv8\bmod17$, hence $b(b+1)\equiv72\bmod289$ by the vanishing linear coefficient $17$. The next state is $72(72+17)\equiv50\bmod289$. Thus the division $(b_i+1)/17$ is integral with quotient $3\bmod17$, and the new state is $14\bmod17$. Two applications of $x\mapsto x(x+1)$ give $6,8\bmod17$, closing the block. Every $b_i$ is divisible by eight and both numerator letters are $1\bmod8$, so every $n_i\equiv1\bmod8$. At the only state with numerator $17$ the denominator is $-1\bmod17$; hence the states are reduced and every $g_i=1$. The first three digits at the smallest seed are $9,89,377$; in general the second exceeds the first, the third exceeds the second since $b_2\ge72>17$, and growth is immediate at the other transitions. The exact subtraction telescopes to $1/b_1$. Coefficients are $(1,1/17,17,1,1)$, and the errors are the next $d$'s. Here $b_1$ is even and $d=17$ exceeds the odd-ceiling gap: neither the initial condition nor the greedy constraint should be dropped. This tests odd digits and fixed residue classes, not the full odd automaton.

## 4. T-C2 — what compression and counting can each prove

### 4.1 Three distinct edges [PROVED]

Fix $R\ge3$. Write $N_*=x_R\in[N,2N)$, and **restart** the tail indexing at $r_i=\sum_{j=i}^R x_j^{-2}=A_i/M_i^2$. Here $M_i$ is the least positive square clearer, $\prod_p p^{\lceil v_p(\operatorname{den}r_i)/2\rceil}$. Thus $p\mid M_i$ implies $p^2\nmid A_i$, not necessarily $p\nmid A_i$. Use note 03's increasing greedy words and dyadic slices $M\le M_1<2M$. Denote by:

* $\beta_R$ the infimum of limiting $\log M_1/\log N$ on actual words as $N\to\infty$;
* $\Theta_R$ the supremum of caps $\theta$ for which every such slice with $M_1\le N^\theta$ has count $\ll_{R,\theta,\epsilon} M N^{-\eta+\epsilon}$ for some $\eta>0$ and every $\epsilon>0$;
* $\theta_{\mathcal F}(R)$ the infimum of $B/n$ on the homogeneous **specified menu** $\mathcal F$ with log count at least $B=\log_2 M_1$, $n=\log_2 N_*>0$.

For finite polyhedral menus with the usual bounded structural and arbitrarily small relative counting errors, a strict cap below the menu edge suffices by compactness after normalization. A feasible no-saving ray is not a lower count. In particular note 05 §§7–8 gives
\[
 \theta_*(3)=1245913/3641466=0.34214599\ldots,\qquad
 \Theta_3\ge\theta_*(3),
\]
with $\eta=53(\theta_*(3)-\theta)/7095$ for **strict** $\theta<\theta_*(3)$, not a saving at equality. The symbol $B$ here is a log, unlike the ordinary denominator in note 02.

### 4.2 Exact structural edge and stability [PROVED]

Write $m_i=\log_2 M_i$, $X_i=\log_2 x_i$. At a fixed length $1\le r_i x_i^2\le R$ by monotonicity. For the usual strict ceiling one also has $x_i^3<6x_{i+1}^2$ from the gap. If the distinctness constraint clips an early digit in an upstream orbit, this gap proof need not hold there. For the two admissible square windows a forced initial run of consecutive roots can be long near the excluded endpoint; the spacing assertions here are for the note 03 cone or a spaced suffix, not arbitrary clipped prefixes. The product bound below only needs monotonicity.

The lcm of any two of $M_i,x_i,M_{i+1}$ clears the third when squared. The top valuation occurs at least twice. With $f=(M_i,M_{i+1})$, let $u_i=M_i/f$, $v_i=M_{i+1}/f$, $d_i=x_i/(u_iv_i)$, $e_i=f/d_i$ (new square notation). The top-valuation rule gives integrality prime by prime and
\[
 M_i=d_ie_iu_i,\quad M_{i+1}=d_ie_iv_i,\quad x_i=d_iu_iv_i,\quad
 A_iv_i^2=e_i^2+A_{i+1}u_i^2 .                                  \tag{7}
\]
Let $p_i=\log_2 d_i$, $q_i=\log_2 u_i$, $s_i=m_i-X_i$, $\alpha_i=\log_2 A_i=2s_i+O_R(1)$. At the end $m_R=X_R=n$, $\alpha_R=s_R=0$. In homogeneous coordinates $s_i\ge0$ since $A_i\ge1$. The precise **loss identity** is
\[
 \delta_i=2m_i-m_{i+1}=s_i+p_i+2q_i,\qquad
 n=2^{R-1}B-\sum_{i=1}^{R-1}2^{R-1-i}\delta_i .                 \tag{8}
\]
Indeed $M_{i+1}=M_i x_i/(d_i u_i^2)$. This tracks repeated factors as well as the size of the numerator. It gives $M_1\gg_R N^{2^{1-R}}$ on actual words. Equivalently $x_i\le\sqrt R M_i$ and $M_{i+1}\le M_i x_i$.

On the homogeneous cone of (7)'s log product relations, nonnegativity, $\alpha_i=2s_i$ and $3X_i\le2X_{i+1}$, the **exact minimum is $2^{1-R}$**. Equality forces each $p_i=q_i=s_i=0$, $X_i=m_i=2^{i-1}B$, $\log_2 e_i=\log_2 v_i=m_i$. Conversely these logs satisfy all these conditions, including spacing. The two terms of the positive sum in (7) have maximum log $2m_i$ on this ray, as required. It is not an integer solution claim. At $R=3$ this is $1/4$. Near equality every individual loss is at most $(2^{R-1}B-n)/2^{R-1-i}$ in the cone. Thus a family approaching that edge must have near-doubling, small incoming numerator logs and small $d_i u_i^2$ simultaneously at all fixed cuts.

### 4.3 A general adjacent-Pell counting theorem [PROVED]

Set $L=R-1$, $w_i=2^{L-i}$, and define
\[
 \lambda_i=\begin{cases}w_{\min(i+1,L)}/2&i\text{ odd},\\0&i\text{ even},\end{cases}
 \qquad D_R=2^L-\sum_{i=1}^L\lambda_i,\qquad \lambda_0=0 .
\]
Then for each fixed $\theta<1/D_R$ the actual dyadic count has the required power saving. Moreover $1/D_R$ is **exact** for the structural cone plus the adjacent-Pell rows below. It is not claimed optimal for the integers.

**Counting from any cut.** Refine dyadically in (7), including the numerators. All are polynomially bounded in $N$ for fixed $R$ since $M_i\mid\operatorname{lcm}_{j\ge i}x_j$. Write $C$ for the log of a nonempty refined count. For any $1\le i\le L$, choose $A_i,A_{i+1},d_i,u_i$. The equation
\[
 e_i^2-A_i v_i^2=-A_{i+1}u_i^2
\]
costs $N^{o(1)}$ further choices: for square $A_i$ factor the difference of squares; otherwise use note 03 §2's uniform ideal proof. Briefly the principal ideal of $e_i+v_i\sqrt{A_i}$ in the full quadratic integer ring has prescribed norm $A_{i+1}u_i^2$, with at most divisor-many choices by prime ideal splitting. Same-ideal generators in this sign pattern differ by a totally positive norm-one unit; its larger embedding if nontrivial is at least $(3+\sqrt5)/2$ by the integral trace. This gives at most logarithmically many in polynomial ranges. No squarefree discriminant assumption is made.

Now $M_i,x_i$ and $r_i$ are known, and the forward suffix after that selected digit is deterministic. To go one step backward, $d_j,e_j,v_j$ split the known $M_{j+1}$ at divisor cost; only $u_j$ must be paid. This proves, up to $O_{R,\epsilon}(1)+\epsilon n$,
\[
 C\le \sum_{j<i}q_j+p_i+q_i+2s_i+2s_{i+1}
       =:F_i .                                                 \tag{9}
\]
All logarithms may be replaced by dyadic lower endpoints with bounded error. In particular the terminal numerator costs zero.

**Dual and extremizers.** Multiply (9) by $\lambda_i$ and add. For each $j$ the coefficients of $s_j,p_j,q_j$ are respectively
\[
 2(\lambda_j+\lambda_{j-1}),\quad \lambda_j,\quad
 \lambda_j+\sum_{i>j}\lambda_i .
\]
These are at most $w_j,w_j,2w_j$: pair the indices $(1,2),(3,4),\ldots$ with a possible last singleton, and use $\sum_{i\ge j}w_i<2w_j$. Thus for $\Lambda=\sum\lambda_i$,
\[
 \Lambda(C-B)\le D_R B-n+O_{R,\epsilon}(1)+\epsilon n .         \tag{10}
\]
Summing the polynomial-in-$\log N$ boxes costs arbitrarily small extra loss. One can take $\eta=(1-D_R\theta)/\Lambda$ with the displayed epsilon convention.

For a matching no-saving point set $B=C=1$, $p_i=q_i=0$, $s_i=1/2$ at every even $i$ and at $i=L$, zero otherwise, $s_R=0$. Iterate $X_i=m_i-s_i$, $m_{i+1}=m_i+X_i$, $\log_2 v_i=X_i$, $\log_2 e_i=m_i$. Then $2(s_i+s_{i+1})\ge1$ at every cut, including the last. Spacing follows from $X_{i+1}=2X_i+s_i-s_{i+1}$ with $X_i\ge1$ for $i<R$ (here $L\ge2$). The dominant log in (7) is $2m_i$ since $s_{i+1}\le m_i$. The weighted loss is exactly $\Lambda$, so $n=D_R$. In fact the projected profile is forced: all $p_i,q_i$ vanish by strict dual slack, as do $s_i$ at odd nonsingleton left endpoints; tight odd rows determine their partners and the singleton. Finally $\Lambda/2^L\to\frac12\sum_{j\ge1}4^{-j}=1/6$.

### 4.4 Adding the whole terminal-triple menu does not change the decay [PROVED]

Define the **lifted menu** precisely: use (8), spacing, the product and numerator log relations, (9), and the homogeneous final note 05 triple menu on the last three roots. If its suffix log count is $C'$, impose $C\le C'+\sum_{j<R-2}q_j$ by the same backward factorization. Its relative count coordinate is $r=C'-m_{R-2}$, not $C-B$. These are valid upper bounds. No terminal equation is imposed on a nonterminal triple.

Taking the equality-ray feasibility of note 05 §7 as input, we obtain
\[
 \boxed{\quad 1/D_R\ \le\ \theta_{\rm lift}(R)\
        \le\ \frac{2\theta_*(3)}{2^{R-3}+1}\quad}.              \tag{11}
\]
For the upper bound, start at $B=C=1$. For the first $k=R-3$ transfers set $p_i=q_i=0$, $s_i=1/2$, $X_i=m_i-1/2$, $m_{i+1}=2m_i-1/2$. Again use $v_i,e_i$ with logs $X_i,m_i$. These cuts pay at least one in (9). They end at $m_{k+1}=h=(2^k+1)/2$. Attach the note 05 ray, in its exact coordinate order,
\[
 (0,1002486,1448398,0,0,0,55331,0,0,1190582,0,0)
\]
scaled by $h/1245913$. Indeed with unscaled nonzero entries $(w,y,c,z)$ we have $B'=c+z=1245913$, $n'=w+y+z=3641466$, $X'_1=w$, $X'_2=c+y$, $3w=2(c+y)$, $3X'_2<2n'$. At the join, $X_k=h/2-1/4$ if $k>0$, while $w/B'>3/4$; the numerator log at the join is $2h(1-w/B')<2m_k$. Both the spacing and the positive-sum maximum are therefore compatible. The unscaled terminal pair costs are at least
\[
 \min\{2(B'-w)+2(w+z-y),\ c+2(w+z-y)\}\ge B'.
\]
The ray permits $C'=h$ since $r=0$, which permits $C=1$. Thus $n=h/\theta_*(3)$, proving (11). This uses the **small-denominator** equality ray, not the full-system exponent ray C of (34).

|$R$|structural minimum|adjacent-Pell edge|upper witness for lifted menu|prefix exponent|
|---:|---:|---:|---:|---:|
|3|1/4|2/7|$\theta_*(3)$|8/9|
|4|1/8|2/13|$2\theta_*(3)/3$|16/27|
|5|1/16|2/27|$2\theta_*(3)/5$|32/81|
|6|1/32|2/53|$2\theta_*(3)/9$|64/243|
|7|1/64|2/107|$2\theta_*(3)/17$|128/729|

For comparison, Departure.lean defines Spaced with $i^3<4j^2$ and proves forcedSuffix for its particular seeds. Iterating spacing gives $x_{R-h}\le4^{1-(2/3)^h}N_*^{(2/3)^h}$ wherever the indices exist, with analogous indexing before a chosen suffix. An initial square clearer $Q$ times the product of the preceding roots clears the new tail. The exponent sum is $\sum_{h\ge R}(2/3)^h=3(2/3)^R$. A prefix of length $l$ contributes at most an additional $4^l$ by this argument; retain it unless absorbed separately. On a spaced trace the backward bound at $h\asymp\log\log N$ is bounded, so strict increase gives $l=O(\log\log N)$ and this cost is $N^{o(1)}$. $Q$ still needs its own accounting. The clean cap is a derived exponent comparison, not a verbatim Lean theorem.

The ratio of the right side of (11) to that prefix exponent is at most $(16\theta_*(3)/3)(3/4)^R<1$ for $R\ge3$, tending to zero. **Lengthening alone fails for these rows**, even with the last triple fully priced. A theorem using shared arithmetic across multiple transfers, or some other information excluding the exhibited profiles, is needed to overcome this particular barrier. This is not a no-go theorem for every conceivable counting method.

### 4.5 Genuine long terminating families [PROVED]

**Cubic ladder with simultaneous ordinary-denominator cancellation.** Let $k=R-3\ge0$. Take positive Pell seeds $(t_0,u_0)$ from $(5,1)$ by repeated multiplication by $51+10\sqrt{26}$, so $t_0^2+1=26u_0^2$. For $0\le i<k$ put
\[
 d_i=4t_i^2+3,\qquad t_{i+1}=t_i d_i,\qquad u_{i+1}=u_i(4t_i^2+1)
\]
(local polynomial notation). Let $z=t_k$, $L'=4z^2+3$, $b=zL'$, $g=2u_k(4z^2+1)$. The roots are
\[
 \boxed{\quad (3^{k-1-i}d_i)_{0\le i<k},\quad 6z,\quad g,\quad gb .\quad} \tag{12}
\]
For $k=1$ this is note 02's twice-cubic family. At every fixed length, **all roots grow** as the seed tends to infinity. The identity $[t(4t^2+3)]^2+1=(t^2+1)(4t^2+1)^2$ gives $2(b^2+1)=13g^2$, so the last pair sums to $13/(2b^2)$. The degrees in $t_0$ are $2\cdot3^i$ for the initial roots, then $3^k,3^{k+1},2\cdot3^{k+1}$. Only the last $d$ to $6z$ transition has degree ratio $3/2$; its scaled tail tends to $1/9$. At every other nonterminal cut the scaled tail tends to zero. Since the scaled ceiling gap tends to two, all sufficiently large seeds are greedy and strictly increasing.

Put $D=\prod_{i<k}d_i=z/t_0$, $C_0=9^k$. Over the common square $36C_0 b^2$ the numerator is
\[
 P=C_0(L'^2+234)+\sum_{i<k}36\,9^{i+1}(b/d_i)^2 .
\]
The extra fixed power of three matters. None of the $t_i,d_i,L'$ is divisible by three: $t_i^2+1=26u_i^2$ forces $t_i^2\equiv1\bmod3$. The $d_i$ are pairwise coprime since later factors are $3\bmod d_i^2$. Modulo $d_i^2$, only its own summand survives besides the first term; $(b/d_i)^2\equiv t_i^2 9^{k-i}$ and $L'\equiv3$. Hence
\[
 P\equiv C_0(243+324t_i^2)=81C_0d_i\pmod{d_i^2},\quad
 (P,D^2)=D .
\]
Also $P\equiv243 C_0\bmod t_0$ and $P\equiv234 C_0\bmod L'$. Since $b=t_0DL'$, the entire gcd with $36C_0b^2$ lies between $D$ and $O_k(D)$, by submultiplicativity of gcd in the second argument. Thus with $B_{\rm ord}$ the ordinary reduced denominator,
\[
 B_{\rm ord}\asymp_R b^2/D\asymp_R N_*^{\,5/6+1/(2\cdot3^{k+1})},
 \qquad \sqrt{B_{\rm ord}}\le M_1\le6\cdot3^k b\asymp_R N_*^{1/2}.       \tag{13}
\]
In particular the ordinary exponent at $R=4$ is $8/9$; this is **not** the square-clearer exponent. No squarefreeness of the $d_i$ is presumed. This proves $2^{1-R}\le\beta_R\le1/2$. It does not put $\Theta_R$ below $1/2$: one point may be far less than the allowed $M N^{-\eta}$.

**A dense upper obstruction for the actual counting threshold.** Fix $R-1$ roots starting at $5$ and repeatedly squaring, ending at $F$. They are greedy: the infinite tail after $x$ is bounded by $x^{-4}/(1-x^{-4})<2x^{-3}$, and the fixed prefix has slack. Append $N_*=Fq$ with $q\equiv7\bmod25$ tending to infinity. Greediness persists. Over $(Fq)^2$ the numerator is $1+q^2 A$, where $A=\sum_{i<R}(F/x_i)^2\equiv1\bmod25$ because earlier ratios are multiples of five. Since $7^2\equiv-1\bmod25$, we have $q\mid M_1$ and $M_1\mid Fq/5$. Thus even for the literal cap $M_1\le N$ there are $\gg_R N$ distinct words in $N\le N_*<2N$ with $M_1\asymp_R N$. One of boundedly many dyadic slices contains $\gg_R M$ words. This proves failure at $\theta=1$ and $\Theta_R\le1$; it is a counting obstruction, unlike (13).

**[OPEN]** There is no inference from these bounds that the genuine support edge equals the cone edge, or that the actual count edge decays like (11). In particular the suffix of an earlier orbit need not be represented proportionally among arbitrary terminating words. A promising **[CANDIDATE]** target is a saving for simultaneous solutions of (7) near the doubling profiles *with the shared intermediate $M_i$ fixed by both sides*, rather than another independent price for the final triple.

## 5. Direction D — what survives clearance?

### 5.1 A cut inequality, not a terminal-location theorem [PROVED]

Take $x=a/P$ reduced, $P>1$ a squarefree product of primes $3\bmod4$. In a terminating trace let $t^*$ be the last index whose root shares a prime with $P$, $X=x_{t^*}$, $s$ the number of roots strictly after it. This is also the last transition from nontrivial to trivial $P$-debt in the reduced remainder: the suffix after it is $P$-integral, and adding back that root creates a denominator at its shared primes. **First** simultaneous clearance need not be final.

The archived InertUpstream.lean (odd_inert_valuation_law and upstream_multi_inert_divisibility) asserts a top-tier collision **for each prime**, not that the same three positions work for all primes. For clarity, if $p^e$ is the maximal root power, multiplying the sum by the squared lcm leaves zero modulo $p$ on the input side since $2e>v_p(P)=1$. Exactly the top-tier terms contribute squares of units; one cannot vanish, and two cannot cancel since $-1$ is a nonsquare. Hence there are at least three, all before or at $t^*$. This also proves the double-erase lcm persistence. The same proof works at a temporary simultaneous clearance by applying it to the prefix sum, whose denominator still has valuation one at every $p\mid P$.

Let $M_+$ clear the remaining tail minimally ($M_+=1$ for zero), and $U=\operatorname{lcm}_{i\le t^*}x_i$. Since $P\mid U$, subtracting the prefix gives $M_+\mid U$. No prime of $P$ remains in $M_+$. Removing their entire primary parts from $U$ and using the three copies in the product gives the **joint** bound
\[
             P^3 M_+\mid\prod_{i\le t^*}x_i .                    \tag{14}
\]
This is stronger than just $P^3$ dividing the product. It holds at any simultaneous clearance. For a spaced prefix $i^3<4j^2$ on successive roots, backward iteration gives $\prod_{i\le t^*}x_i\le4^{t^*}X^3$. Two spacings from the first of three hits also give $p^9<1024 X^4$ for every $p\mid P$. For $s\ge1$ the suffix obeys $N_*\ll_s M_+^{2^{s-1}}$ by (8). Consequently
\[
 X\ \gg_s\ 4^{-t^*/3} P\, N_*^{\,1/(3\cdot2^{s-1})},\qquad
 X>1024^{-1/4}\max_{p\mid P}p^{9/4}.                            \tag{15}
\]
The product and single-prime conclusions are independent. The factor $4^{t^*}$ is at worst polylogarithmic in $2X$ on a spaced prefix as in §4.4. For the unrestricted clipping case retain (14) and $\prod x_i\le X^{t^*}$, or peel the unspaced part explicitly. InertUpstream supplies spacing, for instance, on $(0,1/9)$; its sharper constant $2$ in the single-prime fourth-power inequality has an extra small-input hypothesis, not automatic for $a/P$.

Thus **fixed remaining length rules out** $X=N_*^{o(1)}$ on spaced traces; a polynomially large $P$ also rules it out there. With growing $s$ the exponent in (15) collapses. This is a genuine loss: the doubling profile of (8) allows $n=2^{s-1}m_+$ in the suffix size relaxation. It is not proof that integer words realize it.

### 5.2 Exactly where (34) charges an inert prime [PROVED]

For a terminal triple let $I$ be the product of $p^{e_0}$ over inert primes of **odd** valuation $2e_0-1$ in the incoming reduced denominator. In three roots the collision forces all three root valuations to be the same $e\ge e_0$. The last two terms have no cancellation modulo $p$ at this tier, so the three square-clearer valuations are $(e_0,e,e)$. Taking valuations in (7) gives
\[
 (d_1,u_1,v_1;d_2,u_2,v_2)\ \text{in valuations}
     =(e_0,0,e-e_0;\ e,0,0).
\]
In note 03 §4's splice this puts $e-e_0$ in its factor $R$ (log $k$), and **$e_0$ in $L$** (log $l$): $J,H$ have valuation zero, and the residual common minimum is $e_0$. Therefore $I\mid L$. On the specific binding leaf of note 05 (34) this gives, with the usual small log errors,
\[
 5397r\le377S-1257k-2120a-377b-3067u-310h-310l
       \le377S-310\log_2 I+O_\epsilon(1)+\epsilon n .
\]
Here $a,b$ are splice logs, not input coordinates. The second bound is useful for a negative relative exponent on that leaf if $310\log_2 I$ exceeds $377S$ by a fixed multiple of $n$. It is **not** a certificate for the other leaves. After final clearance before this triple, none of the original $P$ enters $I$. Even before final clearance a previously touched prime can have **even** current valuation, so the odd-valuation hypothesis must be retested. Substituting the original $P$ for $I$ unconditionally is invalid.

### 5.3 Falsification and limits [EXACT COMPUTATION] / [PROVED] / [OPEN]

**[EXACT COMPUTATION]** The strict recursion on the admissible pure input $1/3$ starts with
\[
 2,\ 4,\ 7,\ 49,\ 340,\ 6153,\ 362275,\ 234314697,\ 4303312007019 .
\]
The three multiples of three are at 6, 8, 9. The step-9 remainder is
\[
 \frac{6528073355352461938177}
 {424594887903818740281781489141947299544299873193026842805000}.
\]
Its denominator is prime to three. It stays so through step 15; root 16 is divisible by three and restores debt. This is a finite test, **not** a terminal witness.

**[PROVED]** A control showing why the collision and terminal-leaf information alone cannot force late clearance is the actual greedy family $(3,6,12,2^j)$, $j\ge6$. The first three sum to $7/48$; adding at most $1/4096$ leaves each of the first three strict upper endpoints intact (at the third use $1/144+1/4096<1/121$). The total reduced denominator is $3\cdot2^{2j}$: the numerator $7\cdot2^{2j-4}+3$ is odd and nonzero modulo three. Hence the only odd inert debt is at three, fully paid by root $12$, while $N_*\to\infty$. For clearance **before the entire final triple**, replace $2^j$ by $(2^j,2^{2j},2^{4j})$, still $j\ge6$: the added sum is $<2/4096$, which fits the same gaps, and the new numerator over $3\cdot2^{8j}$ is again odd and a unit modulo three. This triple has no factor three at all. These are mixed-denominator controls, **not** pure-inert inputs. At a purely local level even the nine-root prefix above can be followed by arbitrarily large three-free powers of two preserving its principal part at three; this changes the exact input and is not a continuation of $1/3$.

**Verdict [PROVED]:** fail for an unconditional late-prime charge from collision plus (34); pass for (14), bounded-distance or large-$P$ bounds, and the conditional $I\mid L$ charge. **[OPEN]** Whether terminating *pure* $a/P$ admit $x_{t^*}=N_*^{o(1)}$ as $N_*\to\infty$ remains unsettled. The mixed controls do not satisfy (14) with their extra dyadic debt ignored. Any proof in the pure case must use more than the local inert projection, for example the exact post-clearance rational with its restricted denominator.

## 6. Literature and reproducibility

### 6.1 Scope of comparison [PROVED]

* C. Badea, [The irrationality of certain infinite series](https://doi.org/10.1017/S0017089500006868), Glasgow Math. J. **29** (1987), 221–228, main theorem and Corollary 1. The strict unit-fraction boundary is the specialization; the paper uses Brun's criterion. Equality is excluded from an unconditional irrationality statement by the Sylvester recursion itself.
* P. Erdős, [Some problems and results on the irrationality of the sum of infinite series](https://combinatorica.hu/~p_erdos/1976-44.pdf), J. Math. Sci. (Delhi) **10** (1975), 1–7. Its introduction records an Erdős–Straus lcm criterion with additional limits; Theorem 1 uses unbounded limsup of $n_k^{1/2^k}$ with an auxiliary growth condition. This is not an attribution of Badea's exact inequality to that theorem.
* J. Hančl, [Criterion for Irrational Sequences](https://www.sciencedirect.com/science/article/pii/S0022314X83710103), J. Number Theory (1993), concerns irrational sequences and rapid decay; no Hančl hypothesis is assumed here. K. Soundararajan, [Approximating 1 from below using $n$ Egyptian fractions](https://arxiv.org/abs/math/0502247), treats a finite extremal approximation problem, not automatic irrationality of odd or square greedy sums. The classical Sylvester equality sequence starts $2,3,7,43,\ldots$ and sums to one by §3.1.
* J. Koizumi, [Irrationality of the reciprocal sum of doubly exponential sequences](https://arxiv.org/abs/2504.05933), especially Lemmas 12, 15 and Theorem 16, is a close precedent for the gap recurrence and the product-cleared numerator. With $d_i^*=1-\varepsilon_i$ the exact recurrence is the same algebra. The tests here use the lcm lattice, prescribed moving rational letters and the height separation (5); no priority claim or resolution of the general near-one problem is intended.

Local inputs: the two archived STATUS files, the four named archived Lean modules discussed above, and lab notes [02](../../notes/02-sublinear-families-and-a2-audit.md), [03](../../notes/03-double-transfer-bound.md), [05](../../notes/05-phase3-lattice-inverse.md). The Phase 3 certificate is used as reported, not regenerated.

### 6.2 Verification [EXACT COMPUTATION]

From the lab root run `python3 -B theory-exploration/track-C/verify_track_c.py` with assertions enabled. It uses only fractions and integer arithmetic. It checks 12,305 odd steps over reduced inputs of odd denominator through 101 (at most ten steps per seed with a bit cutoff), including 1,910 strict overrides and 3,892 nonterminal cancellations; the five-phase congruence return, exact lcm carries and two telescopes; 34 cubic-ladder words and 35 dense-family samples; the primal, dual and splice arithmetic for $3\le R\le80$; the $1/3$ debt trace, cut divisibilities and 110 mixed-denominator controls. It neither factors arbitrary large denominators nor treats finite replay as an asymptotic proof.
