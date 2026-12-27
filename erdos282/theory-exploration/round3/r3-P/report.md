<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# R3-P · The signed central band and integer realization

**[OPEN] (a)** I do not obtain the strict liminf inequality or an unbounded deficit. In particular I do not exclude an infinite legal start. See §2 for the signed test, §3 for the Newton obstruction, and §4 for the sparse graph extension.

**Scope key.** (a) index 0 only; (b) all five ceiling-42 words, indices 0–4; (c) index 5, $(26,43;1,3)$; (d) arbitrary periodic words; (e) nonperiodic words. A scope on a proof paragraph includes its displays. For local theorems “(d,e) regular” means **only** schedules satisfying the stated block hypotheses, not a classification of words. No new Lean verification is claimed.

## 1. The diagonal and its scale

**[PROVED — PAPER] (a), inputs from R2-B §§1–2 and the B audit.** Use natural logs and
$$
 A=(8,11,16,13,16,11,8,13),\quad T_i(x)=x(x+A_{i+1})/A_i,\quad
 F=T_7\circ\cdots\circ T_0,\quad D=256
$$
with cyclic indices. At a row put $a=A_i,c=A_{i+1}$. The finite predicate is $(x,2a)=1$, $x+c\equiv a\bmod 2a$, $x'=T_i(x)\in\mathbb Z$, $(x',2c)=1$. Impose it for exactly $8N$ rows, no extra pair or terminal all-prime test. Write $E_N$ for its classes. The data, with $P=2^{10}11^2 13^2$, are
$$
\begin{array}{c|ccc}
p&2&11&13\\ \hline
m_p(N)&4\cdot1024^N&121^N&169^N\\
H_p(N)&16^N/2&8^N/2&4^N\\
r_p&1/64&8/121&4/169
\end{array}
\qquad Q=Q_N=4P^N,\qquad H=H_N=512^N/4.
$$
Here $H_p$ counts occupied classes modulo $m_p$. Above any occupied depth $u$ class, $1\le u<N$, the fraction of lifts occupied at depth $N$ is $r_p^{N-u}$. This is the equal-branch projection law, not an assertion about independence in a real interval.

**[PROVED — PAPER] (a)** Raw integral escaping returns have density $221/104412$ by R2-B §1; they need not have odd choices. The infinite local sets $E_p$ instead require units throughout. The finite $E_N$ project the product of these sets but do not certify a given lift. For a positive integer $b>16$ every finite row above is a genuine fresh step when starting with empty history: $d=(x+c)/a$ is the least eligible odd since $0<c<2a$, and with $y=x/a>2$, $s=c/a$, the next ratio $yd/s$ exceeds $d$ and $y$. At infinite depth a prime acquired at a denominator persists since $x'=xd$, so simultaneous legality forces units. Conversely the local units force integrality (all divisors are supported here) and the odd reduced steps. It is the ordinary integer in this intersection that matters.

**[PROVED — PAPER] (a)** An infinite path with history can be shifted arbitrarily far to fresh phase zero. Otherwise a positive limiting remainder or permanent blocking of the ordinary minimum would force an eventual divergent sum of consecutive odd reciprocals; after a fresh step with $y>2$ the preceding inequalities apply. With $b_m=F^m(b)$, $C=2^{550}11^{68}13^{17}$, summing the row log recurrences as in R2-B (3) gives
$$
 \log b_m=\lambda(b)D^m+\log C/255-\epsilon_m,\qquad
 0\le\epsilon_m\le16/b_m,\quad \lambda(b)>0.
$$
Every such increasing restart passes **every** depth. Thus for fixed $\kappa>0$ its contribution to
$C_N(\kappa)=\#\{16<b\le e^{\kappa N}:b\in\mathbb Z,\ b\bmod Q\in E_N\}$
is $\log_D N+O_{b,\kappa}(1)$. This is per tail, not a uniqueness statement. The two sufficient tests are a liminf of $C_N/\log N$ strictly below $1/\log D$, or $\liminf(C_N-\log_D N)=-\infty$. No bounded-count hypothesis is needed.

## 2. Signed localization with no loss of the one-orbit coefficient

**[PROVED — PAPER] (a) Theorem 1.** Fix $0<\kappa<1/2$, take $I=[17,\lfloor e^{\kappa N}\rfloor]\cap\mathbb Z$, $X=|I|$, and for large $N$ set
$$
 B=\left\lfloor Q/(8X^2)\right\rfloor,\qquad
 u=N-\left\lceil 3\kappa N/\log(121/8)\right\rceil .
$$
Write $e_q(v)=\exp(2\pi i v/q)$, $D_I(h)=\sum_{x\in I}e_Q(hx)$, and $\widehat\mu_p(k)$ for the positive-sign transform of the uniform local law at $m_p=m_p(N)$. Put $h_p=h(Q/m_p)^{-1}\bmod m_p$ and $d_p=m_p/\gcd(h,m_p)$. Define the real packet
$$
 S_N(\kappa)=\frac{H}{BX}
 \sum_{\substack{|h|<B\\d_p>m_p(u)\ \text{for all }p}}
 (1-|h|/B)\ \overline{D_I(h)}
 \prod_{p=2,11,13}\widehat\mu_p(h_p).
 \tag{1}
$$
Then, with constants independent of $N$,
$$
 \boxed{\quad C_N(\kappa)-O_\kappa(X^{-1})
 \ \le\ S_N(\kappa)\ \le\
 C_{N-1}(1281\kappa)+O_\kappa(X^{-1}).\quad}                 \tag{2}
$$
In particular this uses only a subband of the prohibited absolute-value range, discards the zero mode, and requires high conductor simultaneously at all three primes. The scale change in the upper bound is intentional. It does not say the signed packet equals the sharp count at the same $\kappa$.

**[PROVED — PAPER] (a) Proof: keep the phases together.** First omit the conductor restrictions, calling the result $S^*$. CRT and finite orthogonality give exactly
$$
 K(t)=B^{-2}\left|\sum_{j=0}^{B-1}e_Q(jt)\right|^2,\quad
 W(y)=X^{-1}\sum_{x\in I}K(y-x),\qquad
 S^*=\sum_{y\bmod Q}1_{E_N}(y)W(y).
 \tag{3}
$$
Thus $0\le W\le1$ and $\sum_yW(y)=Q/B$. On $I$, $W\ge 1-O((BX/Q)^2)=1-O(X^{-2})$: expand the square in pairs and use $1-\cos v\le v^2/2$. There are at most $X$ targets. This gives the lower estimate for $S^*$ with **additive** error $O(X^{-1})$.

**[PROVED — PAPER] (a) Proof: low local conductors.** In (3), projecting to $d_p\mid m_p(u)$ replaces $1_{E_N}$ by its average over translations fixing the other two coordinates and the depth-$u$ residue at $p$. Indeed exactly those characters survive this subgroup average. The resulting function is between zero and $r_p^{N-u}$ everywhere. For any nonempty subset of primes the corresponding projection is likewise positive and bounded by the product of their ratios. Inclusion–exclusion of these seven **whole projections** therefore gives
$$
 |S_N-S^*|\le 7(Q/B)(8/121)^{N-u}=O(X^{-1}).
$$
Here $u\ge1$ eventually, $Q/B\le16X^2$, and $(8/121)^{N-u}\le e^{-3\kappa N}$. There is no estimate of individual short-band magnitudes.

**[PROVED — PAPER] (a) Proof: real tails and the negative side.** Choose representatives $-Q/2<y\le Q/2$ and $Z=X^5=o(Q)$. For $|y|>Z$ the circular distance of $y-x$ to zero is at least $|y|/2$ for $x\in I$. The geometric sum in (3) and $\sin(\pi t)\ge2t$ on $[0,1/2]$ give $W(y)\ll(Q/B)^2/|y|^2$. Even summing over **all integers** there costs $O(X^4/Z)=O(X^{-1})$. For the remaining representatives one cannot just drop negative $y$ in an upper bound.

**[PROVED — PAPER] (a) Signed folding lemma.** The first dyadic restriction is $y=13\bmod16$, so in $[-18,16]$ only $-3,13$ are possible; the former fails the initial 11-block and the latter the initial 13-block. For $y\le-19$, $T_0(y)\ge19$; for $y>16$, $T_0(y)>16$. Moreover $T_0(y)=T_0(z)$ implies $y=z$ or $y+z=-11$, impossible for two distinct odd inputs. Subsequent rows are strictly increasing functions on the positive half-line and keep inputs above 16. Thus **one** application of $F$ injects the union of both signed sets into positive depth-$(N-1)$ starts. This is not a greedy interpretation of negative fractions. The fixed polynomial bound $F(y)\ll_A Z^{256}$ on this range gives $F(y)\le e^{1281\kappa(N-1)}$ eventually. Since $W\le1$, this proves the upper bound in (2) without a factor two. No forward windows have been multiplied.

**[PROVED — PAPER] (a) Exact deficit transfer.** For either functional
$$
 \mathcal L(V)=\liminf_N V_N/\log N
 \quad\text{or}\quad
 \mathcal L(V)=\liminf_N(V_N-\log_D N),
$$
one has
$$
 \inf_{0<\kappa<1/2}\mathcal L(S(\kappa))
   =\inf_{\kappa>0}\mathcal L(C(\kappa)).
 \tag{4}
$$
Indeed $N\mapsto N-1$ leaves both liminfs unchanged here, and the counts are monotone in the exponent. For the additive test, existence of **one fixed** $\kappa$ with liminf $-\infty$ also transfers in both directions directly by (2), shrinking $\kappa$ by a factor greater than 1281 if necessary. This last assertion would not follow from equality of infima alone. The same holds for a strict ratio deficit. Thus at the existential scale neither side-lobe control, low local conductors nor the negative half of a symmetric kernel costs any of the threshold.

**[OPEN] (a)** The unestimated quantity is precisely the signed high-conductor packet (1) at the prescribed center. Projection positivity estimates its complement, not the packet. R2-B Theorem 4 concerns a different, absolute statistic; Theorem 5 makes a string of forward tests one longer test. Neither supplies the missing sign estimate here.

## 3. Direct arithmetic: rigidity of the Newton annihilator

**[PROVED — PAPER] (b,c,d,e) Theorem 2, an implication about any infinite fresh tail.** Use row indices $i$, positive reduced states $a_i/x_i$, distinct increasing odd choices $n_i$, cancellations $g_i$, and $x_0=b$, $a_0=a$, $b/a>2$. Thus
$$
 a_i n_i=x_i+g_i a_{i+1},\quad x_i n_i=g_i x_{i+1},\quad
 0<g_i a_{i+1}<2a_i .
$$
Write $w=2z+1$, $\rho_i=-(n_i+1)/2$,
$$
 \mathcal F(z)=\prod_{j\ge0}(1+w/n_j),\quad
 T_i^*(z)=\prod_{j<i}(z-\rho_j),\quad
 U_i=a_i\prod_{j<i}g_j,\quad q_i^*=2^{-i}\prod_{j<i}n_j .
$$
The star distinguishes Newton products from row maps. Consider any fixed functional $L(f)=\sum_{k\ge0}c_k[z^k]f$ with rational moments $|c_k|\le M R^k$ for fixed $M,R$, and with a common positive denominator $d_i$ for $c_0,\ldots,c_i$ satisfying $\log d_i=o(2^i)$. Then
$$
 L(\mathcal F)=0\ \Longleftrightarrow\
 L=\alpha L_0+\sum_{j<J}\beta_j\,\mathrm{ev}_{\rho_j},
 \qquad
 L_0(f)=a f(-1/2)-\tfrac b2 f'(-1/2),                         \tag{5}
$$
for rational $\alpha,\beta_j$ and finite $J$. The equality is on all entire functions. In particular $L(w\mathcal F)=-b\alpha$ in this case. If the moments are integral, or have a bounded common denominator, then $\alpha=0$. Even allowing subexponential common denominators in **$i$** cannot give $\alpha\ne0$.

**[PROVED — PAPER] (b,c,d,e) Proof: real size and exact integer scales.** With $y_i=x_i/a_i$, the row identity gives $y_{i+1}>y_i^2/2$, hence $y_i>2\exp(c\,2^i)$ for some $c>0$ (reduce $c$ slightly at the start). For (a) this is also the row form of the positive Böttcher growth in §1; at $i=8m$ the reciprocal error scale is $\exp(-\lambda(b)256^m+O(1))$. Telescoping gives
$$
 s_i=\sum_{j\ge i}1/n_j=1/y_i,\qquad
 q_i^*s_i=U_i/(b2^i),\qquad 1\le U_i\le 2^i a.
 \tag{6}
$$
These retain the cancellation product, e.g. $U_i=3^{\lfloor i/2\rfloor}a_i$ at the indicated phase of (c). The product for $\mathcal F$ converges locally uniformly. On a fixed disk the reciprocal tail product is $1-ws_i+O(s_i^2)$, by expanding the logarithm for large $i$ and using $\sum_{j\ge i}n_j^{-2}\le s_i^2$. Cauchy's coefficient estimate on a disk of radius $>R$ bounds $L$ by a constant times its sup norm there. Therefore
$$
 L(T_i^*)=q_i^*L(\mathcal F)-\frac{U_i}{b2^i}L(w\mathcal F)
           +O_L\left(\frac{U_i}{2^i}s_i\right).               \tag{7}
$$

**[PROVED — PAPER] (b,c,d,e) Proof: discrete stabilization.** If $L(\mathcal F)=0$, the rational numbers
$$
 v_i=2^iL(T_i^*)/U_i
     =-L(w\mathcal F)/b+O_L(s_i)
$$
have denominators dividing $d_i U_i$, since $T_i^*$ is monic integral. Unequal consecutive values would differ by at least $(d_iU_i d_{i+1}U_{i+1})^{-1}=\exp(-o(2^i))$, larger than $O_L(\exp(-c2^i))$ eventually. Hence they stabilize **exactly** at a rational $\alpha$. Direct evaluation gives $L_0(T_i^*)=q_i^*(a-b\sum_{j<i}1/n_j)=U_i/2^i$, $L_0(\mathcal F)=0$, $L_0(w\mathcal F)=-b$. Thus $L-\alpha L_0$ vanishes on $T_i^*$ for all $i\ge J$.

**[PROVED — PAPER] (b,c,d,e) Proof: identify the entire kernel.** The polynomials $T_i^*/T_J^*$, $i\ge J$, are monic of every nonnegative degree, so the remaining functional kills the ideal $(T_J^*)$. Interpolation at its distinct rational roots gives exactly the evaluations in (5) on polynomials, with rational coefficients. Continuity on sufficiently large disks and Taylor truncation give the identity on entire functions. The converse follows by substitution. The $k$th moment of $L_0$ is $(-1/2)^k(a+bk)$. The evaluations at the integral $\rho_j$ have a fixed common denominator after weighting. Since $b$ is odd, $a+bk$ is odd for one parity of $k$. For nonzero $\alpha$ and large $k$ of this parity the moment has 2-adic valuation $v_2(\alpha)-k$, unaffected by adding the bounded-denominator evaluations. In fact $v_2(d_i)\ge i-O_L(1)$ for **every** large $i$ by using $i$ or $i-1$. This proves the dyadic necessity, not merely failure of the original derivative choice.

**[PROVED — PAPER] (b,c,d,e) Rational jet consequence.** For a tail as above, the only finite rational linear relations on the values of $\mathcal F$ and its derivatives of arbitrary finite orders at rational points are generated by the zero evaluations at $\rho_j$ and the one relation $L_0$. Indeed such jets have exponentially bounded moments with $\log d_i=O(i)$ by the monomial derivative formula. Distinct jets as functionals on polynomials are independent by interpolation modulo the pairwise coprime powers of the distinct linear factors. Apply (5), including the additional nodes on its right. In particular at rational nodes other than $-1/2$ and the zeros the jets together with $1=\mathcal F(-1/2)$ are linearly independent over $\mathbb Q$. This implication presumes the tail; it does not assume or establish its existence.

**[PROVED — PAPER] (a,b,c) Moving tests at subcritical cost.** There is also a quantitative restriction on varying $L_i$ with a common disk norm bound (i.e. $|L_i(f)|\le M\sup_{|z|\le R}|f(z)|$) and $|L_i(w\mathcal F)|\ge\eta>0$. Suppose $d_iL_i(T_i^*)$ is integral and $d_iU_i/2^i\to0$. If $|L_i(\mathcal F)|\le(\eta/2)s_i$ on an unbounded sequence, (7) would give both $0<|L_i(T_i^*)|$ and $d_i|L_i(T_i^*)|<1$ there eventually. Thus the approximation cannot beat this scale. For the five cancellation-one cycles $U_i=a_i$ stays bounded; for (c) use (6). This covers normalized moving tests only with the stated integrality, uniformity and cost; unrestricted growing-height auxiliary systems are not ruled out.

**[PROVED — PAPER] (b,c,d,e) Consequence for the post-mortem.** Under its hypothetical infinite-tail assumptions the missing exponentially bounded integer sequence in §1 of the authorized core-wall post-mortem cannot exist: every such annihilator also annihilates $w\mathcal F$. Sampling only every period does not alter the moments of a fixed functional annihilating $\mathcal F$, so it cannot evade (5). This is a limitation of that argument, **not** a contradiction to the tail. The proof uses the real growth against rational denominators; it does not identify a real Böttcher value with any local linearizer.

## 4. Sparse graph rigidity without an endpoint condition

**[PROVED — PAPER] (d,e) regular; applications (a,b,c) below. Theorem 3.** Take exactly the polynomial alphabet of R2-B Theorem 2: at level $i$ a polynomial $f_i\in\mathbb Q_p[x]$ of degree $d_i$ has at least two selected disjoint inverse balls with maps $b_i=c_i+p^{e_i}J_i$, $e_i\ge1$, $J_i$ an integral restricted series reducing to an affine unit. The width $e_i$ is common to the branches of a type. Types, including their branch lists, range over a finite set. The type schedule is deterministic; branch letters are independent uniform within type. Let $X_{i+1}=f_i(X_i)$ on this coded law. Fix $s,M$. Observe at most $s$ times $i_1<\cdots<i_l=m$, with arbitrary gaps. Use characters
$$
 \prod_{\nu=1}^l e_{p^{n_\nu}}\big(G_\nu(X_{i_\nu})\big),\qquad
 t_\nu=\sum_{i=i_\nu}^{m-1}e_i,\qquad R=\max_\nu(n_\nu-t_\nu)>0.
$$
Here $G_\nu\in\mathbb Z_p[x]$ has degree $\le M$, zero constant and a unit coefficient, $n_\nu\ge1$. At nonfinal times allow only positive powers **not divisible by $d_{i_\nu}$**; at the final time there is no restriction on the powers. Then
$$
 \left|\mathbb E\prod_\nu e_{p^{n_\nu}}\big(G_\nu(X_{i_\nu})\big)\right|
 \le C_{s,M}p^{-\epsilon_{s,M} R},\qquad \epsilon_{s,M}>0,       \tag{8}
$$
uniformly in the times, schedule, coefficients and conductors, with alphabet dependence understood. In particular all linear characters qualify since $d_i\ge2$. One may append a later unobserved endpoint using the weaker resulting $R$. Trivial observations can be omitted.

**[PROVED — PAPER] (d,e) regular.** R2-B Theorem 3 permits unboundedly many observations if a bounded reverse index has bounded normalized coefficient valuation; its unconditional gap-uniform exception is for pairs. Here the **number**, not the span, is bounded, and even the last several observations may be arbitrarily weak compared with an earlier resonance. We will normalize the whole phase after each gap and estimate the probability of losing precision. Nondivisibility is a sufficient normal form for polynomial tests, not necessary. Without a restriction, $f_i(X_i)-X_{i+1}=0$ after clearing coefficients is an exact obstruction.

### 4.1 Two analytic inputs and an infinite-history fact

**[PROVED — PAPER] (d,e) regular.** Use the coefficient sup norm on restricted series, and center phases by subtracting the constant. For an inverse word $W$ of precision $t=\sum e_i$, let
$$
 H_W=(W-W(0))/W'(0),\qquad |W'(0)|_p=p^{-t}.
$$
R2-B §4.1 proves compactness of their closure, reduction $H_W\equiv x\bmod p$, and an entire extension $L$ of the compositional inverse of every limit $H$. R2-B §5 gives, for each compact family of integral restricted phases containing no constant, uniformly over continuation schedules,
$$
 \Pr(v_p(\Phi'(Y))\ge h)\ll p^{-\eta h},\qquad
 |\mathbb E e_{p^r}(\Phi(Y))|\ll p^{-\delta r}\quad(r\ge1).
 \tag{9}
$$
Here $Y$ is the continuation point; constants may depend on the family. The first estimate uses bounded-order divided differences on a finite cover and the branch mass bound. The second linearizes halfway down the tree outside the derivative exception and uses the isometric output version of R2-B Theorem 2. These are inputs, not consequences of checking examples.

**[PROVED — PAPER] (d,e) regular. Lemma 3.1.** If word lengths tend to infinity, every limiting inverse $L$ above is **nonpolynomial**. Indeed extract common inner suffixes $J$ of arbitrarily large precision $t$. For each such suffix R2-B §4.1 expresses $L$ on $|z|_p\le p^t$ as
$$
 P_J\left(K^{-1}\left(K(J(0))+K'(J(0))J'(0)z\right)\right),
$$
where $P_J$ is the forward polynomial undoing $J$ and $K$ a limiting older normalized history. The inner map including $K^{-1}$ bijects this disk onto $\mathbb Z_p$ since $K$ is an affine-reduction isometry there. All alternate branch words of these same types give distinct integral preimages of zero under $P_J$, at least $2^{|J|}$ of them. Thus $L$ has unboundedly many zeros but $L'(0)=1$.

**[PROVED — PAPER] (d,e) regular.** Consequently no nonconstant polynomial $V$ has $V(H(z))$ polynomial on a ball in $\mathbb Z_p$. Otherwise $V=U\circ L$ on the unit disk by the identity principle and inversion, hence everywhere by entireness. Here $U$ is a nonconstant polynomial. At each of the infinitely many zeros of $L$, $V$ takes the same value $U(0)$, impossible. This argument concerns inverse limits of normalized histories, not a simultaneous global coordinate.

### 4.2 Projective compactness through arbitrarily long gaps

**[PROVED — PAPER] (d,e) regular.** Write $[g]=g-g(0)$ and normalize any nonzero centered series by dividing by $p^{v(g)}$, $v(g)=\min_k v_p([x^k]g)$. For a gap word $W$ define
$$
 \mathcal T_W\Phi=p^{-t}[\Phi\circ W].
$$
It takes integral phases to integral phases. Start with one observation and recursively transform the old phase across a nonempty gap, then add the next polynomial. Allow independent integral scalar coefficients, not necessarily units, and normalize every nonzero resulting phase. We need two facts for fixed $s,M$:

- **[PROVED — PAPER] (d,e) regular.** These normalized phases have compact closure of norm one.
- **[PROVED — PAPER] (d,e) regular.** Across any nonempty next gap, the normalized transform of a preceding phase stays uniformly separated from cancellation with a new polynomial of degree $\le M$. More precisely, for nonzero summands $A$ (a scaled transform) and $B'$ (a scaled new observation),
$$
 v(A+B')\le \min(v(A),v(B'))+c_{s,M}.                        \tag{10}
$$
Only phases obeying the nonfinal power rule up to the gap are extended.

**[PROVED — PAPER] (d,e) regular. Proof by sequential induction.** The first family is compact after closure by bounded degree. Record this description of any subsequential limit at a terminal coordinate $y$: in the coordinate $z$ at the start of a final cluster of bounded gaps it is, up to constants,
$$
 V(H(z))+\sum_j B_j(P_j(z)),\qquad y=P_{\rm end}(z).           \tag{11}
$$
Here $P_j$ is the forward polynomial from the cluster start to observation $j$, including the identity at its start. The expression is on the chosen inverse ball in $z$. The first term is absent or has nonconstant polynomial $V$ and an infinite history $H$ as in Lemma 3.1. The $B_j$ are scaled limiting observation polynomials, possibly zero, with the indicated allowed powers; coefficients may now be in $\mathbb Q_p$. Not all terms disappear. This holds trivially for one observation. Along subsequences the finitely many endpoint types needed for the power rule are fixed.

**[PROVED — PAPER] (d,e) regular. Bounded gap step.** Pass to an old limit and a fixed word. Composition, centering and division by $p^t$ are continuous for fixed $W$ and the transform of the limit is nonzero by the identity principle. Its valuation thus stabilizes. Extend (11) through the new gap. The old transformed limit cannot equal a polynomial in the new coordinate: pulling back to $z$ would make $V(H(z))$ polynomial if present. Otherwise the nonzero old terms have pairwise distinct leading degrees $\deg B_j\deg P_j$. For an earlier term, after removing $\deg P_j$ its leading degree is not divisible by the immediate next map degree, whereas every later degree, including that of a nonconstant polynomial at the new endpoint, is. A unique highest degree survives. Equality on the selected ball suffices for the polynomial identity. This proves noncancellation for the bounded gap step.

**[PROVED — PAPER] (d,e) regular. Unbounded gap step.** Pass to old normalized phases $\Phi_n\to\Phi$, centers $z_n=W_n(0)\to z_*$ and $H_{W_n}\to H$, with $t_n\to\infty$. Expand
$$
 [\Phi_n\circ W_n]=\sum_{k\ge1} c_{n,k}W_n'(0)^k H_{W_n}^k,
 \qquad c_{n,k}=[x^k]\Phi_n(z_n+x).
$$
All $c_{n,k}$ are integral and some fixed $k_0\ge1$ has $c_{n,k_0}$ tending to a nonzero value by nonconstancy. The norm is the maximum coefficient norm in this expansion, since substitution by $H_{W_n}$ and its inverse both have operator norm at most one. After normalization all terms above $k_0$ together have norm $O(p^{-t_n})$. Extract the remaining finitely many normalized coefficients. The limit is $V(H)$ of norm one, hence nonpolynomial by Lemma 3.1. This starts a new cluster; division by $p^{t_n}$ before normalizing makes no difference.

**[PROVED — PAPER] (d,e) regular. Finish the induction.** Divide both summands by the smaller valuation power before adding. The relative scalars have a convergent subsequence, at least one a unit in the limit. The preceding two steps give a norm-one nonpolynomial limit for the individually normalized old transform; the new normalized summand has polynomial limit of norm one. Thus the scaled sum never tends to zero. This proves the uniform constant in (10) by contradiction. Its valuation stabilizes on the convergent subsequence, so normalizing again preserves convergence and gives (11), including the cases where one scalar vanishes. A sole nonzero summand needs no separation. This simultaneously proves both inductive assertions. The description for a cluster of bounded gaps uses the actual branch restrictions; it does not assert a global inverse polynomial.


### 4.3 The probability cost, not a worst-history assertion

**[PROVED — PAPER] (d,e) regular.** If $\Phi$ is the normalized old phase determined by past letters, the extra content loss $L_W=v(\mathcal T_W\Phi)$ satisfies
$$
 \Pr(L_W\ge h\mid\text{past})\ll_{s,M}p^{-\eta h}.            \tag{12}
$$
In fact all derivative values of this transform would then be in $p^h\mathbb Z_p$. The chain rule and the unit $W'(y)/p^t$ give $v_p(\Phi'(W(Y)))\ge h$ for every continuation $Y$. Averaging over the independent gap and continuation gives exactly the old continuation law in (9). This step neither treats two observations as independent nor needs an estimate uniform over a prescribed gap letter string.

**[PROVED — PAPER] (d,e) regular.** Condition on the letters up to the last observation. For the common character modulus $p^R$ insert observation $\nu$ with coefficient $p^{R+t_\nu-n_\nu}$ and use $\mathcal T_W$ across each successive gap. Up to constants this gives precisely the original phase: the divisions across later gaps telescope to $p^{t_\nu}$. At least one inserted coefficient is a unit. By (10), starting at such an insertion (or at the first term if it is a unit), the final valuation is at most $s c_{s,M}$ plus the sum of at most $s-1$ losses (12). Its probability of exceeding $R/2$ is exponentially small in $R$ by a union bound, enlarging constants for bounded $R$. Otherwise the normalized final phase belongs to the compact family above with residual conductor exponent at least $R/2$. The second estimate of (9) on the independent terminal continuation proves (8).

**[PROVED — PAPER] (d,e) regular, example.** A deterministic content bound for all histories would be false. At $p=3$, $f(z)=z(z-1)/3$, let $b$ be its inverse at $0\bmod3$. Then $b(y)/3+y=b(y)^2/3$. Two unit insertions on this branch give that phase. After $g$ further zero branches and a last coefficient $3^{g+2}$ it becomes
$$
 3^{-g-1} b^{\circ(g+1)}(y)^2+3^{g+2}y.
$$
Its content valuation is exactly $g+1$ since $b^{\circ(g+1)}/3^{g+1}$ reduces to a unit times $y$. For instance take $R=g+3$ to realize the coefficients by nontrivial characters. The all-zero prefix costs $2^{-g-1}$ in probability. This illustrates the need for (12) even with three observations.

### 4.4 Coupling the actual phase-zero returns

**[PROVED — PAPER] (a) Corollary 3.2.** Sample independently at the three primes from the infinite regular codes giving the projections of §1. For fixed $s$ and arbitrary return times $1\le j_1<\cdots<j_s=m$ observe phase-zero denominators $Y_j$ by CRT modulo
$$
 M_j=\prod_{p=2,11,13}p^{\,l+\tau_p(m-j)},\qquad
 (\tau_2,\tau_{11},\tau_{13})=(10,2,2),\quad l\ge1 .
$$
For **any** cyclic intervals $I_j$ at these moduli, uniformly even in all the gaps,
$$
 \Pr(Y_j\in I_j\text{ at all sampled }j)
   =\prod_j |I_j|/M_j+O_s(e^{-c_s l}),\qquad c_s>0.           \tag{13}
$$
This is absolute discrepancy of a local orbit graph. It is not a product law for passing forward legality tests.

**[PROVED — PAPER] (a) Alignment.** At 13 observe the phase-0 block input directly. At 11 observe the phase-6 input $z$ **preceding** the return via $T_7(T_6(z))$, of degree 4 with unit leading coefficient at 11; the next full block from 6 to 2 has degree 16. At 2 observe the preceding phase-7 odd coordinate $z$ via $T_7(1+2z)=(9+20z+4z^2)/13$. After removing the constant and a factor 4 this has unit content and degree 2; the next pair map in odd coordinates has degree 4. The local block hypotheses and removal of the exceptional 11-root are precisely R2-B §1. Starting at $j\ge1$ ensures all preceding blocks exist. The three recodings avoid an unjustified assertion that all splitting boundaries coincide. The total widths between corresponding observations are exactly $\tau_p$ per turn.

**[PROVED — PAPER] (a) Low-index character estimate.** On the product of the sampled cyclic groups, use a frequency vector with $|h_j|<K=\lfloor2^{l/4}\rfloor$, not identically zero. At each prime the CRT twist is a unit. A nonzero $h_j$ has $v_p(h_j)\le l/4$, so the effective exponent after removing gap precision and possible content 2 at the dyadic place is at least $3l/4-2$. Scalar unit multiples preserve the power rule. Apply (8) at each prime and multiply by independence **of primes in this law**. This gives $O_s(e^{-c l})$ uniformly, for large $l$.

**[PROVED — PAPER] (a) From low indices to boxes.** On each group of size $M_j$ convolve with the probability kernel $(KM_j)^{-1}|\sum_{0\le v<K}e_{M_j}(vz)|^2$. Its mass beyond circular distance $M_j/\sqrt K$ is $O(K^{-1/2})$ by the geometric sum and the inverse-square tail. Thicken or erode each interval by $\lceil M_j/\sqrt K\rceil$ residues (saturate at full or empty). The convolutions of the two boxes, plus or minus $O_s(K^{-1/2})$, sandwich the box indicator by the union bound for the kernel displacements. Their constant coefficients differ from the requested volume by $O_s(K^{-1/2})$. The remaining coefficients are supported on the indicated small indices and have total magnitude $O_s((1+\log K)^s)$ by the geometric interval bound $O(1/|h|)$ on each axis. Applying the low-index estimate proves (13) with a possibly smaller exponent. This is a graph discrepancy argument at bounded indices, not an absolute estimate on the short band of (1).

**[PROVED — PAPER] (b,c) Local coverage.** For indices 0–5 respectively, R2-B §5.1 and the B audit supply regular selected covers at $13,29,29,37,37,43$. Thus (8) holds for boundedly many aligned block observations there, using the repeating boundary after any transient. In (c) the 43-block includes the cancellation 3; it does not certify a regular 3-tree. The explicit three-prime phase-zero statement (13) is asserted only for (a). For (d,e) no uniformity is asserted beyond a fixed finite regular alphabet.

**[PROVED — PAPER] (a) What the discrepancy estimate does not give.** Even the uniform discrepancy of **all** intervals for the one-coordinate uniform law on $E_N$ is at least $1/H-1/Q$ by a singleton at an occupied class. More generally, for intervals of length $X$ centered to contain one such point the discrepancy is at least $1/H-X/Q$. After multiplying by $H$, the scale needed here is a count error below $\log_D N$ up to the specified deficit, not merely exponential decay of a probability with unspecified exponent. A singleton lower bound alone does **not** rule out that logarithmic target. Nor does (13) sample ordinary integers preferentially. The linked legality condition itself still reduces to one longer window.

## 5. Exact finite verification

**[EXACT COMPUTATION] (a,c,d,e as itemized below).** Run from the workspace root, with assertions enabled:

~~~sh
python3 -B theory-exploration/round3/r3-P/verify_r3_p.py
~~~

**[EXACT COMPUTATION] (a)** Direct congruence propagation uses the difference factor $m\gcd(m,2x+c)$ for a residue $x\bmod m$ before removing the divisor's prime part. The local size triples at $N=1,2,3$ are $(8,4,4),(128,32,16),(2048,256,64)$, with consecutive projection multiplicities $(16,8,4)$. At the first two depths the least positive and nearest negative representatives are respectively $(121229,-94499)$ and $(24292165005,-37961299235)$. All 65536 centered depth-two representatives have distinct positive first images; the 32 nearest zero also pass the full signed return replay into depth one.

**[EXACT COMPUTATION] (a)** For a small-depth algebra check use $N=1$, $I=[17,40]$, $B=18176$, and the auxiliary conductor cutoffs $(4,1,1)$, **not** the large-$N$ prescription for $u$. In the prime field of order $1088868353$, the verifier checks that $1083142133$ has order $Q_1$. The full and filtered packets are $741282685,93221843$ in this field, both by the CRT frequency sum and by a separate spatial calculation. For a projection $v\mid h$, write $B=av+r$; at $h=vj$ the triangular numerator is $(v-r)(a-|j|)_++r(a+1-|j|)_+$. This gives two geometric kernels per projection and inclusion–exclusion on the spatial side. These residues test an algebraic identity, not a real inequality or a numerical estimate of cancellation.

**[EXACT COMPUTATION] (a,c)** The Newton moment replay checks all prefixes through 12 rows from $24292165005$ on (a) and two rows from $2531$ on (c). The final $2^i L_0(T_i^*)$ are $16,78$ respectively. These checks do not instantiate an infinite tail or check the other four words numerically.

**[EXACT COMPUTATION] (d,e) regular examples only.** For $f_s(z)=z(z-s)/(3s^2)$, $s=1,3$, the two branches $z=st$ solve $t(t-1)=3y$, $t=0,1\bmod3$. With two initial unit insertions and terminal coefficient 9, the alternating-gap derivative valuations at zero capped at 6 have histograms (valuation: multiplicity)
$$
\begin{array}{c|c|l}
\text{gap}&\text{width}&\text{histogram}\\ \hline
2&3&0:4,\ 2:3,\ 3:1\\
5&8&0:32,\ 2:24,\ 3:6,\ 4:2\\
9&14&0:512,\ 2:384,\ 3:80,\ 4:36,\ 5:10,\ 6:2 .
\end{array}
$$
The separate all-zero example checks the predicted valuation at four unit inputs for gaps $1,3,6,9$. These are finite diagnostic checks, not proofs of (8) or (12). The verifier uses only Python standard-library integers and fractions. The run completed with exit status 0.

## 6. Academic value assessment

### (a) Technical results specific to #282

**[PROVED — PAPER] (a)** The signed folding lemma, together with high-conductor projection and an archimedean kernel, preserves the exact ratio and additive deficit tests in (2)–(4). The concrete aligned observables in (13) let one test phase-zero graphs without synchronizing incompatible local boundaries. **[PROVED — PAPER] (b,c,d,e)** The arithmetic identity (6) and stabilization in (5) explain why the integer-moment replacement in the core-wall post-mortem fails even on a periodic word. The rational-jet consequence is a necessary property of a hypothetical infinite tail, not an independently constructed example.

### (b) Possible independent value and comparisons

**[PROVED — PAPER] (d,e) regular.** The main general result here is (8): projective compactness of sparse phases plus probabilistic control of content loss gives uniformity in **all** observation gaps. It trades the anchored-coefficient condition of R2-B for bounded sparsity, not a larger single-prime exponent. The infinite-history zero argument and the finite-cluster degree test are the structural steps. The proof depends on R2-B's underlying Fourier and oscillation estimates.

**[PROVED — PAPER] (d,e) regular; comparison only.** [Fan, Liao, Wang and Zhou](https://doi.org/10.1016/j.crma.2006.12.007) give symbolic coding for transitive weak $p$-adic repellers. Coding is not by itself a character-decay estimate. [Hare and Vávra](https://arxiv.org/abs/2307.07375) study $p$-adic self-similar path sets and local dimensions. [Baker and Banaji](https://arxiv.org/abs/2401.01241) obtain decay for nonlinear pushforwards and real analytic self-conformal systems. The issue here is different: cancellation of several scaled observables on the **same** nonstationary $p$-adic branch history. [Cluckers' analytic van der Corput work](https://www.sciencedirect.com/science/article/pii/S0723086911000429) concerns nonarchimedean oscillatory integrals; the sparse digit law here need not be Haar on a ball, so a derivative sublevel estimate alone does not supply the required exponential-sum bound.

**[PROVED — PAPER] (b,c,d,e); comparison only.** In Mahler/Böttcher transcendence, [Nguyen](https://arxiv.org/abs/2112.14937) treats multiplicative combinations of Böttcher values in polynomial dynamics using auxiliary polynomials. The product $\mathcal F$ in (5) is a different function. Its rational-jet conclusion comes from monic integer interpolation and rational spacing, not a Mahler functional equation or algebraic independence of Böttcher values. No literature priority or publication-readiness claim is made.

### (c) Remaining gaps

**[OPEN] (a)** No estimate here puts (1) below the sharp liminf threshold or forces an unbounded additive deficit at any fixed positive scale. The real growth and the entire local inverses have been used in separate arguments; a rigidity theorem on their **common integer input** is still missing. **[OPEN] (b,c,d,e)** These arguments do not establish general periodic or nonperiodic exclusion, unrestricted dense-chain Fourier decay, or Erdős #282.

