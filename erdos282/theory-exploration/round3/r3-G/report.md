<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# R3-G · When small residue costs force finite dependence

**[PROVED — PAPER] Main result.** A random compatible residue system built from independent inputs, with bounded interaction order and ordinary-integer changes under one-coordinate resampling, obeys a rigidity law. Summable doubly exponential tail costs for the characters $1/n^d$ force the output to be an ordinary integer almost surely. On separated height ranges there is an exact double-logarithmic moment criterion. The inputs may have arbitrarily small atom probabilities; the output summands need not be independent. In particular, no model in this class supplies the discontinuity sought in the square archive. The operative estimate tests a **common signed difference** at a band of moduli selected by its real size.

**[PROVED — PAPER] What this buys.** There is also a finite robust separation theorem for moving seeds of bounded height: a preselected logarithmic-size list of modular measurements detects every nonzero cross-determinant in range, with redundancy increasing with its size. The order of the list length is necessary at fixed resolution. This is a quantitative, height-dependent response to F1, not a way around its unrestricted quantifiers.

**[OPEN] Verdict.** Neither version of #282 is settled. The result eliminates a class of possible *certificates*, not a class of rational greedy trajectories. It also gives an external phase transition for an interacting random factorial series. No new formal verification or priority claim is made.

## 1. What was projected out?

**[PROVED — PAPER] Common datum.** For rational remainders $r_i$, digit denominators $d_i$ and all $i<j$ through the last defined cut, the very same rational $r_i-r_j=\sum_{i\le k<j}1/d_k$ must be used at every place. In particular, a cleared signed difference is one integer, not an independently selectable residue, size or phase at each test. The diagonal here means simultaneous images of one rational; it does not assert independence, or that every compatible profinite integer is an ordinary integer. The following are different ways of losing this constraint, not seven equivalent impossibility theorems.

|Barrier and scope|Information actually lost|
|---|---|
|[LEAN VERIFIED] F1. Archived `Shadows.lean`, `prescribed`, `odd`, `squares`, `odd_shadow` (archive status; no kernel rerun). At a positive cut in the odd (odd starting denominator) and square systems there are smaller terminating replacements with tracked coordinates and a common square multiplier.|[PROVED — PAPER] The *same bounded-height representative* through growing precision. In `Match` the denominator can become $b u^2$; $u\equiv1\bmod m$ does not bound $u$.|
|[PROVED — PAPER] F2. The supplied T-C2 comparison is $\Theta(2^{-R})$ versus $3(2/3)^R$. Separately, the archived polynomial-probe theorem realizes all feasible log profiles in its weighted model even against simultaneous Laurent tests.|[PROVED — PAPER] A cutwise optimum need not come from one common set of $(A_i,M_i)$. Even shared edge **weights** are not shared integer labels satisfying all divisibilities. The weighted theorem is stronger than just optimizing cuts separately; it is not the source of the quoted T-C2 rate.|
|[PROVED — PAPER] F3. R2-B Thms 2–4: individual and linked Fourier decay can coexist with short-band absolute cost at least $\frac1{128}((4/3)^{9N-2}/X)^{1/2}$ in Thm 4's range $0<\kappa<9\log(4/3)$, after all three local conductor cutoffs.|[PROVED — PAPER] The relative phases of different frequencies against the **same center**. An absolute sum is not a lower bound for the signed error.|
|[PROVED — PAPER] F4. R2-B Thm 5: the linked windows are exactly $L_{N+m}$ above the restart cutoff; imposing the last real bound pulls it back by the positive inverse. The supplied single-tree scale $X^{\alpha-\epsilon}$ for $0<\epsilon<\alpha$ is not a sub-log-log count.|[PROVED — PAPER] A box forgets which coordinates are successive polynomial iterates. Multiplying overlapping membership probabilities then counts already paid-for rows twice. A weak upper bound is not a lower bound on the true population.|
|[PROVED — PAPER] F5. R2-T Thms 1–2 force full loss in the negative-sign setting and realize precisely the clean model's vectors containing a 2.|[PROVED — PAPER] A parity projection does not fix cofactor sizes or a greedy realization. Extra top sites can change the local equation itself; repeat visits are not independent rows. No character extension is used here.|
|[PROVED — PAPER] F6. Odd core-wall §1 gives $L(z^k)=(-1/2)^k(a+bk)$.|[PROVED — PAPER] The fixed lattice spacing of the **whole** evaluation. Clearing at degree $k$ may cost $2^k$; rationality alone does not put all moments in one discrete integer lattice. This does not exclude all other functionals.|
|[PROVED — PAPER] F7. R2-O Thms 1–2 and abstract give chronological survival, $m-O_{\rm seed}(\log m)$ nontrivial coprime factors, and density-one isolation through $i(\log i)^\beta$ for fixed $0<\beta<1$.|[PROVED — PAPER] Survival records what later numerators have **avoided** so far. It gives no transition rule turning the stored prime powers into a compulsory future hit.|

**[PROVED — PAPER] Design choice.** Keep only what is needed to compare actual lifts: compatibility, one real height for a difference, and a way of taking that difference before measuring it. In particular the method below is not an estimate of R2-B's signed Fourier sum. Its absolute values occur *after* a common residue has been formed. The square archive's `adelic-residue-postmortem.md` supplies the motivating test, not a theorem asserting that a successful measure exists.

## 2. Definitions independent of greedy expansions

**[PROVED — PAPER] Definitions.** Write $G=\widehat{\mathbb Z}=\varprojlim_m\mathbb Z/m$ with its compact product-subspace topology. Write $\mathbb Z\subset G$ for the diagonal integers, including negative ones. For $t\in G$, $m\ge1$, let $[t]_m\in[-m/2,m/2)$ be its centered lift. Put
$$
 \rho_n(t)=|[t]_{n^d}|/n^d,\qquad
 D_\mu(a/b)=\mathbb E_\mu\|a[T]_b/b\|_{\mathbb R/\mathbb Z}
 \quad(b\in\mathbb Z_{>0},\ a\in\mathbb Z).
$$
Here $d\ge1$ is a fixed integer, $T$ has Borel probability law $\mu$ on $G$, and the norm is distance to the nearest integer. Compatibility makes the second formula representation-independent (pass to a common multiple), and gives subadditivity in the rational argument. The first is subadditive in $t$. In particular $\mathbb E\rho_n(T)=D_\mu(1/n^d)$.

**[PROVED — PAPER] Two costs.** Fix $s>1$, $N_j=2^{s^j}$ for $j\ge0$, $I_j=(N_j,2N_j]\cap\mathbb N$. Define
$$
 B_j(t)=|I_j|^{-1}\sum_{n\in I_j}\rho_n(t),\quad
 E(t)=\sum_{j\ge0}B_j(t),\quad
 U(\mu)=\sum_{j\ge0}\sup_{n\ge N_j}\mathbb E_\mu\rho_n(T).
$$
Thus $\mathbb E E(T)\le U(\mu)$ by nonnegativity. The latter is **not** the expectation of a supremum. Replacing $N_j$ in $U$ by $C\exp(c\,v^j)$ with $C,c>0,\ v>1$ preserves finiteness: on the $\log\log$ axis both grids eventually have gaps bounded above and away from zero; charge each new term to the preceding old one by monotonicity, and conversely. Put $w(h)=\log(2+\log(1+h))$ for $h\ge0$.

**[PROVED — PAPER] Bounded interaction.** Let $X,X'$ be independent copies of a countable sequence of independent random inputs (standard Borel spaces), and $T=F(X)$ a measurable $G$-valued function. For a bit sequence $z$ select $X_i$ at 0 and $X'_i$ at 1, obtaining $P(z)=F(X^z)$. Require for almost every pair:

1. [PROVED — PAPER] $P$ is continuous on the bit cube, and every mixed difference in $r+1$ distinct bits vanishes, for one fixed finite $r\ge0$. A difference is value at 1 minus value at 0; other bits are frozen.
2. [PROVED — PAPER] For each bit, its difference is in $\mathbb Z$ for almost every setting of the other fair independent bits. This is a condition on a *change*, not on $T$. Equivalently for this almost-sure requirement, test ordinary single-site resampling under the input law, by Fubini.

**[PROVED — PAPER] Examples and strictness.** A sum of integer functions on finite sets of at most $r$ inputs, each input in finitely many sets, satisfies these conditions if for each modulus all but finitely many terms vanish modulo it uniformly. This allows overlapping, unbounded-size connected components. An arbitrary fixed profinite translation is allowed. The conditions do not assume the sum is an integer: independent fair bits weighted by $(i!)^2$, $i\ge2$, give distinct sums for distinct bit strings by reduction modulo $((i+1)!)^2$ at the first disagreement, hence a nonatomic law. Conversely a single continuously distributed profinite input returned unchanged need not have integer changes.

## 3. A detector for a whole real height interval

**[PROVED — PAPER] Lemma 1 (band separation).** For any fixed $d<A<B<\infty$ and all sufficiently large real $N$, uniformly for integers $N^A\le |a|\le N^B$,
$$
 \frac1{|I|}\sum_{n\in I}\left\|a/n^d\right\|\ \ge\ 1/16,
 \qquad I=(N,2N]\cap\mathbb N.                                      \tag{1}
$$
At least $|I|/16$ terms have distance at least $1/32$. Neither assertion is uniform in unbounded $B$.

**[PROVED — PAPER] Proof.** Write $e(u)=\exp(2\pi i u)$, $f(x)=a x^{-d}$ and $Z=|a|N^{-d}$. We prove that the normalized exponential sum is $o(1)$ uniformly. Choose an integer $k\ge1$ with $k+1/2>B-d$, and let
$$
 H=\lfloor N Z^{-1/(k+1/2)}\rfloor .
$$
Uniformly $H\to\infty$ and $H=o(N)$. For any function $g$ on an interval of length comparable to $N$, average its modulus-one phase over shifts $1,\ldots,H$, extending by zero off the interval. Cauchy–Schwarz in the outer variable and expansion of the square give
$$
 |N^{-1}\textstyle\sum e(g(n))|^2
 \ll H^{-1}+H^{-1}\sum_{h=1}^H
 |N^{-1}\textstyle\sum e(g(n+h)-g(n))|.
$$
Indeed the shifted totals agree when summed over the enlarged interval, the diagonal costs $O(NH)$ before the outer Cauchy factor, and each positive difference occurs at most $H$ times. The inner interval is the overlap. Iterating $k$ times, squaring averages by Cauchy, bounds the $2^k$-th power by $O_k(1/H)$ plus a constant times the average absolute normalized $k$-fold difference sum.

**[PROVED — PAPER]** Fix $0<\eta<1$. Tuples with some $h_i<\eta H$ cost $O_k(\eta)$ in that average. For the others put $g=\Delta_{h_1}\cdots\Delta_{h_k}f$ (forward differences) and $W=Z(H/N)^k\asymp Z^{1/(2k+1)}$. Integrating $f^{(k+1)}$ over the shift box shows $|g'|\asymp_{d,k,\eta} W/N$, monotone with constant sign on the overlap. Indeed the derivative is an integral of a constant times $(x+\sum u_i)^{-d-k-1}$ over $0\le u_i\le h_i$. The integral of $e(g)$ is $O_{d,k,\eta}(N/W)$ by integration by parts, since $1/g'$ is monotone. Replacing the integral by the sum costs $O_{d,k,\eta}(1+W)$ by integrating the absolute derivative on each unit interval. Now $W\to\infty$ and $W=o(N)$ uniformly. Let $N\to\infty$ and then $\eta\downarrow0$. Finally $1-\Re e(u)\le2\pi\|u\|$ gives (1) once the absolute normalized mean is at most $1/2$. If a fraction $p$ reaches $1/32$, the mean is at most $1/32+p/2$, proving the stated fraction. $\square$

**[PROVED — PAPER] Corollary 2 (escape of coherent lifts).** Put $M_L=\operatorname{lcm}(1,\dots,L)^d$. If $E(t)<\infty$, either $t$ is an ordinary integer or
$$
 \text{for every fixed }K>0,\qquad |[t]_{M_L}|>L^K
 \quad\text{eventually as integer }L\to\infty.                       \tag{2}
$$
This holds almost surely under any law of finite $U$.

**[PROVED — PAPER] Proof.** Bounded lifts along an unbounded subsequence give a repeated integer, which agrees at every fixed modulus by cofinality. Otherwise the absolute lifts tend to infinity. If infinitely often $|a|=|[t]_{M_L}|\le L^K$, choose $A>\max(d,K)$ and $j$ with $N_j^A\le |a|<N_{j+1}^A=N_j^{sA}$. Then $j\to\infty$ and $2N_j\le2L^{K/A}\le L$ eventually. Every test in this band sees precisely the same $a$, so (1) contradicts $B_j(t)\to0$. Apply Tonelli for the probabilistic assertion. $\square$

**[PROVED — PAPER] Limitation.** The conclusion is about compatible lifts, not a free representative per modulus. For any one finite list of probes, a nonzero multiple of the lcm of their moduli gives zero at every probe. This is also a concrete counterexample to dropping the upper scale restriction in (1).

## 4. Finite dependence from summable averaged costs

**[PROVED — PAPER] Theorem 3 (cube rigidity).** Let $P:\{0,1\}^{\mathbb N}\to G$ satisfy the two deterministic cube conditions of §2 with fair product measure $\nu$. If $\int E(P(z))\,d\nu(z)<\infty$, then
$$
 P(z)=c+\sum_{S\in\mathcal F} a_S\prod_{i\in S}z_i
 \quad\text{for every }z,\qquad
 c\in G,\quad \mathcal F\text{ finite},\quad
 1\le |S|\le r,\quad a_S\in\mathbb Z.                                \tag{3}
$$
In particular this uses only band averages, not tail suprema.

**[PROVED — PAPER] Proof.** For nonempty finite $S$ set $a_S=\Delta_S P(0)$, meaning the alternating sum on the face with all outside bits zero. Inclusion–exclusion gives the multilinear expansion on finite-support strings. Modulo any $m$, continuity and compactness make the function depend on just finitely many coordinates: take a finite subcover of constant cylinder neighborhoods. Thus only finitely many $a_S$ can be nonzero modulo $m$. Differences above order $r$ vanish, and for $|S|=r\ge1$ the difference is independent of every outside bit, hence constant by continuity and density of finite changes. It is an ordinary integer: take one difference first, and intersect the finitely many full-measure events for its values at the other $r-1$ prescribed bits. Each such setting has positive probability. The remaining alternating sum is integral.

**[PROVED — PAPER]** For every top face, averaging the triangle inequality over the other bits gives the **same budget** for every coefficient:
$$
 B_j(a_S)\le 2^r\int B_j(P(z))\,d\nu(z).                              \tag{4}
$$
There is no independence assumption on the monomials. The right side tends to zero. If top coefficients were unbounded, choose for each large one the band $N_j^A\le |a_S|<N_j^{sA}$ with any fixed $A>d$. Equation (1) contradicts (4). Bounded, nonzero integer coefficients must be finite in number: choose one modulus greater than their bound and use the cylinder property. Subtract the resulting finite top polynomial. This preserves the hypotheses: it has bounded integer range, so its band costs are summable by $\rho_n(a)\le |a|/n^d$; its changes are integral, and the degree drops by the face identity. Descend to degree zero, where continuity forces constancy. This proves (3) even on null configurations. $\square$

**[PROVED — PAPER] A useful distinction.** For one fixed fair cube the proof actually needs only $\int B_j(P)\,d\nu\to0$, since each subtraction still has vanishing band means. In particular a fair bounded-degree integer-change cube with $\mathbb E\rho_n(P)\to0$ has finite range, and all its values are ordinary integers by the atom argument below. In contrast, for general input laws a vanishing average over random pairs does not imply convergence for almost every *fixed* pair along the whole sequence of bands. Summability is used precisely for that passage in Theorem 4.

**[PROVED — PAPER] Falsifiable finite consequence.** On any finite fair cube of degree at most $r$, a top coefficient $a$ satisfying a measured mean $B_j(a)\ge1/16$ forces $\mathbb E B_j(P)\ge 2^{-r}/16$. For example, a degree-at-most-three integer table on six bits with $\Delta_{\{1,2,3\}}P(0)=-8000$ and mean below $1/128$ for $d=2$, $16<n\le32$, would refute this prediction given the finite band check below. A continuous infinite cube satisfying both conditions, finite integrated cost and infinitely many active coordinates would refute Theorem 3. These specify counterexample tests, not claimed counterexamples.

**[PROVED — PAPER] Theorem 4 (law rigidity and separated heights).** For every bounded-interaction model of §2 and every $d\ge1,\ s>1$, finite $U$ forces $T\in\mathbb Z$ almost surely. If, additionally, for all large $R$ the set of $w(|a|)\in[R,2R]$ for integer atoms $a$ can be covered by a bounded number of intervals of length one (bound independent of $R$), then
$$
 U(\mu)<\infty
 \quad\Longleftrightarrow\quad
 \Pr(T\in\mathbb Z)=1\quad\text{and}\quad \mathbb E\,w(|T|)<\infty .    \tag{5}
$$
Sufficiency needs neither separation nor bounded interaction. Necessity of the moment on the integer part below uses separation but not bounded interaction.

**[PROVED — PAPER] Proof, passage from cubes to atoms.** For each fixed selector $z$, $X^z$ has the input law. Hence Fubini gives finite integrated cube energy for almost every pair when $U<\infty$. By (3), evaluating at the two constant selectors gives $F(X')-F(X)\in\mathbb Z$ almost surely. These are independent draws, so a single coset $c+\mathbb Z$ has full mass (fix a good first draw). It is countable. At every atom $t$ of mass $p>0$, $p\rho_n(t)\le D_\mu(1/n^d)\to0$.

**[PROVED — PAPER]** To see that such a $t$ is integral, set $b_j=[t]_{2^{jd}}$. Successive lifts differ by a multiple of $2^{jd}$ but both are $o(2^{jd})$, so they stabilize to an integer $b$. For each fixed $k\ge1$, $[t]_{(k2^j)^d}$ also equals $b$ eventually by the same comparison with $b_j$. Reducing modulo $k$ proves $t=b$ in $G$. This step needs the full vanishing sequence, not just the averaged bands.

**[PROVED — PAPER] Proof, sharp moment.** For an ordinary integer $a$,
$$
 \sum_j\sup_{n\ge N_j}\rho_n(a)
 \le\sum_j\min(1/2,|a|N_j^{-d})\ll_{s,d}w(|a|).
$$
Indeed there are $O_{s,d}(w(|a|))$ indices through the first $N_j^d>|a|$, after which the ratios of successive bounds are at most $2^{-d(s-1)}$. Integrating proves sufficiency. For necessity fix $A>d$ and the disjoint shells $S_k=\{a\in\mathbb Z:N_k^A\le |a|<N_{k+1}^A\}$. For every sufficiently large $k$ and **every** $j\le k$,
$$
 u_j:=\sup_{n\ge N_j}\mathbb E\rho_n(T)\ \ge\ \mathbb E B_k(T)
 \ \ge\ \mu(S_k)/16 .
$$

**[PROVED — PAPER]** Importantly, this controls a **supremum** of shell masses, not their sum. Under the separated-height hypothesis, $w(|a|)=k\log s+O_{A,s}(1)$ on $S_k$, so there are $O(1)$ occupied shell indices $k$ in each large $[J,2J]$ (cover the corresponding $w$ range by a bounded number of dyadic intervals). Charge $k\mu(S_k)$ to $32\sum_{\lceil k/2\rceil\le j\le k}u_j$. The charges have bounded overlap because $j\le k\le2j$. Summing proves the claimed moment on the integer part. $\square$

**[OPEN]** No necessity of the full moment for unrestricted height support is inferred from this argument. Summing a different maximizing band for every atom at the same $j$ would repeat the cutwise error of F2.

**[PROVED — PAPER] Proposition 5 (what discontinuity sees).** For **any** law on $G$,
$$
 \limsup_{q\to0^+,\,q\in\mathbb Q} D_\mu(q)
 \ \ge\ \Pr(T\notin\mathbb Z)/(2\pi).
$$
The limsup is zero exactly for laws carried by ordinary integers.

**[PROVED — PAPER] Proof.** For fixed $0<\delta<1$ take $b=L!$, $m=\lfloor\delta b\rfloor$ and average over $q=a/b$, $1\le a\le m$. For noninteger $t$, $|[t]_b|\to\infty$ by the repeated-lift argument. The mean of $e(a[t]_b/b)$ has modulus at most $b/(2m|[t]_b|)$ by the geometric sum and $|\sin\pi x|\ge2\|x\|$, hence tends to zero. Apply $2\pi\|x\|\ge1-\Re e(x)$, Fatou and the bound by the supremum over $0<q\le\delta$, then send $\delta$ down to zero. On the integer part pointwise convergence and bounded convergence give zero when it has full mass. $\square$

## 5. External problem: interacting factorial series

**[PROVED — PAPER] Theorem 6 (exact transition).** For $i\ge2$ put $m_i=2^{2^i}$, $a_i=(m_i!)^d$. Let $X_i$ be independent bits with arbitrary $0\le p_i=\Pr(X_i=1)\le1/2$, $Y_i=X_i X_{i+1}$, $q_i=p_i p_{i+1}$, and
$$
 T=\sum_{i\ge2} a_i Y_i\quad\text{in }G .
$$
This is an infinite random series problem with overlapping, generally dependent digits. Its complete cost test is
$$
 \boxed{U(\mu)<\infty\quad\Longleftrightarrow\quad
              \sum_{i\ge2}2^i q_i<\infty.}                            \tag{6}
$$
If $\sum q_i=\infty$ the law is nonatomic; if $\sum q_i<\infty$ it is integer-supported. Thus integer support alone does not imply finite cost.

**[PROVED — PAPER] Proof.** Each residue stabilizes uniformly by factorial divisibility. Each bit affects at most two terms and every selector polynomial has degree at most two. The ratios $a_{i+1}/a_i$ are integers greater than 3, so reduction modulo $a_{i+1}$ detects the first disagreement at $i$ between two digit strings. If $\sum q_i=\infty$, one parity has divergent sum, with independent $Y_i$ there. Any prescribed string has probability at most the product of $1-q_i$ on that parity, zero. Thus no atom exists, and Theorem 4 excludes finite cost. If $\sum q_i<\infty$ only finitely many digits are active almost surely by the union bound on tails. Write $J$ for the last active index, or 0 for none. On $J=i$ one has $a_i\le T<2a_i$. Using $(m/2)^{m/2}\le m!\le m^m$ for even $m$ gives
$$
 w(a_i)=2^i\log 2+i\log 2+O_d(1),\qquad
 w(2a_i)-w(a_i)=o(1).
$$
Thus the separation hypothesis holds and the moment is finite exactly when $\sum_i2^i\Pr(J=i)<\infty$. For all large $i$,
$$
 q_i/4\le q_i(1-p_{i+2})(1-\sum_{k\ge i+3}q_k)
       \le \Pr(J=i)\le q_i.
$$
Indeed force $Y_i=1$, then $X_{i+2}=0$ to kill the next two pairs, and exclude all pairs starting at $i+3$ or later on disjoint inputs from the forced bits. This proves (6). $\square$

**[PROVED — PAPER] Boundary examples.** With $p_i=2^{-i/2}$, the series is integer-valued almost surely yet the weighted series diverges; with $p_i=2^{-i}$ the cost is finite. With $p_i=1/2$ it is nonatomic. Replacing the height schedule by $a_i=(i!)^2$ still gives the nonatomic obstruction for fair bits, but (6)'s specific weights are not asserted for this denser schedule.

**[PROVED — PAPER] Why mere decay is weaker.** Take $b_1=4$ and $b_{i+1}=((b_i^2)!)^d$, and independent Bernoulli digits of probabilities $1/(i+1)$ for $i\ge1$. For divisibility at the very first step $4\mid16!$, and thereafter $b_i\mid b_{i+1}$. The same first-disagreement and infinite-product arguments show that $V=\sum b_i X_i$ is nonatomic. Yet for $b_{i-1}^2<n\le b_i^2$ all later terms vanish modulo $n^d$, earlier terms have total size below $2b_{i-1}$, and
$$
 \mathbb E\rho_n(V)\le 2b_{i-1}/n^d+1/(2(i+1))\longrightarrow0 .
$$
This is an actual counterexample to replacing summability in Theorem 4 by convergence to zero. It also separates pointwise characterization of integers from convergence in probability under a law.

## 6. Returning to the two greedy problems

### 6.1 A robust height-bounded test against F1

**[PROVED — PAPER] Theorem 7 (finite list).** Fix $d\ge1$ and an arbitrary $\epsilon>0$. For all sufficiently large $H$ there is a list, with repetitions allowed, of $O_{d,\epsilon}(\log H)$ roots $n\le H^\epsilon$ such that, simultaneously for all integers $1\le |a|\le H$, at least $c_{d,\epsilon}\log(2+|a|)$ entries satisfy $\rho_n(a)\ge\delta_d>0$. The list is fixed **before** $a$ is known. Even just one hit per $a$ with a fixed positive threshold requires $\Omega_{\delta_d}(\log H)$ entries, regardless of the moduli allowed.

**[PROVED — PAPER] Proof.** Take $s=2$, $A>\max(d,1/\epsilon)$, and cover by the shells $[N_j^A,N_j^{2A})$ beginning below or at $H$. For all large $j$ sample $L_j=\lceil C\log N_j\rceil$ times independently from $I_j$. For each fixed target the number $Z$ of hits at threshold $1/32$ satisfies $\mathbb E 2^{-Z}\le(1-1/32)^{L_j}$ by (1). Thus
$$
 \Pr(Z<L_j/64)\le \exp[-(1/32-(\log2)/64)L_j].
$$
A union bound over at most $2N_j^{2A}$ targets gives a successful list for each shell on choosing $C$ sufficiently large. Concatenate; the geometric sum of $\log N_j$ is $O(\log H)$ and $2N_j\le2H^{1/A}\le H^\epsilon$ eventually. For the finitely many smaller positive targets use $n=\lceil(2a)^{1/d}\rceil$, giving distance at least $2^{-d-1}$ and at most $1/2$; absorb their fixed cost, lower the threshold to $\min(1/32,2^{-d-1})$, and decrease $c_{d,\epsilon}$ as needed. Signs do not matter. For the lower bound take $M$ with $1/M<\delta_d$. Partition the phase cube of a length-$L$ list into $M^L$ equal half-open boxes. If $\lfloor H\rfloor+1>M^L$, two vectors for $0,\ldots,\lfloor H\rfloor$ share a box, and their nonzero difference misses every probe. $\square$

**[PROVED — PAPER] Application.** For reduced $x=a/b,\ y=c/e$ in $(0,1)$ compare the two coordinate pairs modulo each $n^d$ by the phase of the determinant $\Delta=ae-bc$; no modular inversion is required. If $b,e\le Q$, then $|\Delta|\le Q^2$. Under the archive's `Shift` and `Match` at cut zero, $e=bu^2$ and $u^2(x-y)=mj$, so **the very same** $\Delta=b^2mj$ is nonzero for a smaller replacement even though it vanishes modulo $m$. Use Theorem 7 with $H=Q^2$. For fixed $x$ and moving $e$ one may instead take $H=be$ or a specified upper bound for it. A hit persists if the measured phase has circular error below $\delta_d/2$ and the detection threshold is lowered to $\delta_d/2$. This redundancy at fixed resolution is stronger than the elementary exact inequality $|x-y|\ge1/(be)$; it does not claim a computational advantage over direct comparison of known rationals.

**[OPEN]** A bounded seed denominator does **not** bound a competing shadow denominator, or the height of a hypothetical terminal suffix. No theorem here supplies such a bound. With the probe list fixed, the archive can choose its modulus divisible by every probe modulus. This is precisely where F1 survives. A usable next input would be a uniform upper bound on the determinant of competitors forced by an independent dynamical argument, together with small measured phases for those same competitors; neither is obtained here.

### 6.2 The square certificate, with a no-go theorem

**[PROVED — PAPER] Corollary 8.** The two requirements of the archived residue post-mortem are equivalent to finite $U$ at $d=2$ and positive mass off $\mathbb Z$, by §2 and Proposition 5. Such a law cannot come from **any** bounded-interaction presentation in §2, even after a fixed profinite translation. In fact one may restrict the search to nonatomic laws: all atoms of a finite-$U$ law are integers by the atom argument, and restricting to its positive-mass noninteger part and renormalizing increases $U$ by at most the reciprocal mass. On that part (2) holds almost surely. Thus even polynomial-height representatives modulo entire growing lcm prefixes cannot model typical samples of a successful certificate.

**[PROVED — PAPER] Additional constraint: recovery from one remote coordinate.** If merely $D_\mu(1/n^d)\to0$, for every fixed integer $k\ge2$,
$$
 \Pr\{[T]_{n^d}\not\equiv T\bmod k\}
 \le 2k^d D_\mu(1/(kn)^d).
$$
Indeed if the lift at $(kn)^d$ has absolute value strictly below $n^d/2$, it is also the centered lift at $n^d$. This proves the inequality by Markov. Hence a product law of independent prime coordinates cannot work: along primes $n\nmid k$, the predictor and $T\bmod k$ are independent, and success is at most the largest atom of $T\bmod k$. This forces every such residue deterministic, hence one point, then an integer by the atom argument. More generally, along any infinite prescribed sequence of primes one can pass to a subsequence with summable prediction errors for each fixed $k$ by diagonal selection. The union bound on tails then recovers all residues almost surely from that subsequence. This is a necessary coupling of places, **not** a feedback theorem for F7's numerators.

**[CONDITIONAL] Why an unrestricted law would matter.** Suppose a finite-$U$ noninteger law exists. Choose arbitrarily small positive rationals $q$ with $D_\mu(q)$ bounded below by a fixed positive number using Proposition 5. They lie in the small admissible square interval. In a terminating greedy expansion the first root $k_0=\lceil q^{-1/2}\rceil$ tends to infinity. At each nonterminal large root $k$, the next remainder is below
$$
 (k-1)^{-2}-k^{-2}<4/k^3,
$$
so $k_{\rm next}/4>(k/4)^{3/2}$ and the roots are fresh. If $k_0\ge4\exp((3/2)^J)$, subadditivity gives
$$
 D_\mu(q)\le\sum_{\ell\ge J}\sup_{n\ge4\exp((3/2)^\ell)}
 D_\mu(1/n^2)\longrightarrow0.
$$
Thus not all such inputs could terminate. This implication does not choose a particular nonterminating rational or presume a distribution of its digits.

**[OPEN] Square gate.** Construct or rule out a nonatomic law with finite $U$ on $G$ outside the excluded class. A concrete finite formulation is to fix rational bounds $v_j>0$ with $\sum v_j<\infty$, and positive rationals $q_i\downarrow0$ and $\gamma>0$. Demand $D(q_i)\ge\gamma$ and $D(1/n^2)\le v_j$ for $n\ge N_j$ (use $s=2$ for integral cutoffs). At each finite stage use one probability vector on residues modulo the lcm of **all** denominators tested so far. These are linear inequalities with rational entries. For fixed data, feasibility at every nested stage suffices: lift each finite law to $G$ by integer representatives, extract a diagonal subsequence of finite residue marginals, and use their compatible cylinder probabilities to obtain a probability law (equivalently compactness of probability measures on compact metrizable $G$). Every fixed inequality passes to the limit. Conversely any successful law supplies some such data by summable rational majorants and Proposition 5. No such infinite family of feasible stages is proved. Finite survival alone is not that quantifier; a universal no-go would only close this route.

### 6.3 Odd variant

**[PROVED — PAPER]** Work in the inverse limit over odd moduli only, take $d=1$, restrict all probes and rational denominators to odd ones, and use $s=2$. The same proof of (1) applies on $n=2h+1$: the interval length is comparable to $N$, each derivative in $h$ gains a fixed power of 2, and the overlap and integral estimates are unchanged up to constants. In (2) use the lcm of odd numbers; in Theorem 3 use odd moduli larger than the coefficient bound; in the atom step use $3^j$ and $k3^j$ for odd $k$; in Proposition 5 take $b$ the odd part of $L!$. These are cofinal systems. Thus the identical bounded-interaction obstruction holds on this group.

**[CONDITIONAL]** For small positive odd-denominator rationals the first greedy odd digit tends to infinity. At a large fresh odd digit $n$ the next positive remainder is below $1/(n-2)-1/n<4/n^2$, hence $n_{\rm next}/4>(n/4)^2$. The same tail argument with $4\exp(2^j)$ would contradict universal odd termination if the corresponding finite-cost noninteger law existed.

**[OPEN]** No such odd law is constructed either. In particular the theory has not forced an odd numerator to use an inventory prime, produced an integer annihilator for F6, controlled the R2-B signed short band, or proved an exclusion of all feasible square overlap graphs. The shared-information diagnosis is not a deduction of any of those missing arrows.

## 7. Independent value, overlap and next decision

**[PROVED — PAPER] Literature comparison (scope, not priority).** The following distinctions concern the statements and methods used here. The proofs above do not require the linked results as black boxes.

- [PROVED — PAPER] **Characterizing sequences vs laws.** [Beiglböck, Steineder and Winkler](https://arxiv.org/abs/math/0412447) construct sequences of characters with prescribed pointwise behavior on a countable subgroup and nonconvergence outside it. Here the characters are fixed in advance, and the atom calculation is an elementary pointwise characterization for the specific power denominators. [Badea, Grivaux and Matheron](https://arxiv.org/abs/1812.09014) study rigidity, Kazhdan and nullpotent sequences on the integers. Our dual group is instead $\mathbb Q/\mathbb Z$, and the relevant condition is a sum of tail suprema of mean circular distances, not just convergence of Fourier coefficients to 1. In fact $1-\cos(2\pi x)\asymp\|x\|^2$ by the sine bounds, so convergence in mean distance and convergence of the corresponding Fourier coefficients to 1 agree for probability laws by Cauchy–Schwarz and boundedness; summability at the two powers need not follow from that argument. Section 5 exhibits the pointwise/law gap.
- [PROVED — PAPER] **Exponential sums and lists.** Lemma 1 is a use of classical van der Corput differencing, not a claimed improvement in exponential sum estimates. Compare [Arias de Reyna's explicit derivative test](https://arxiv.org/abs/2407.02094): on this band the derivative of order $l$ has size comparable to $|a|N^{-d-l}$, so one can take $l>B-d$ and $l\ge3$ in that approach. The list proof adds ordinary random sampling, a union bound and simultaneous pigeonholing. Its specific content is the restricted reciprocal-power coordinates, their arbitrarily small polynomial root cap and height-dependent redundancy, not a new general coding bound.
- [PROVED — PAPER] **Random polynomial methods.** [De la Peña, Montgomery-Smith and Szulga](https://arxiv.org/abs/math/9406214) compare random multilinear forms by contraction and decoupling. [Meka, Nguyen and Vu](https://arxiv.org/abs/1507.00829) bound anti-concentration of polynomials in independent random variables. Here there is no rank-to-small-ball bound and no replacement of overlapping output digits by independent digits. Two copies only randomize the input selector; the top alternating face then cancels every lower interaction exactly, at all moduli. The result is *finite dependence on almost every selector cube*, not necessarily a deterministic finite set of original inputs. The rare-digit examples show why the latter would be too strong.
- [PROVED — PAPER] **Height methods and dynamics.** [Bost's algebraicity criterion for leaves](https://numdam.org/articles/10.1007/s10240-001-8191-3/) concerns algebraic foliations and local conditions, while [Hsia–Silverman](https://arxiv.org/abs/0910.4498) treat quasi-integral points in orbits of a fixed rational map. Neither geometric jets nor canonical-height estimates are invoked here. The height in (1) is literally that of one integer difference; there is no deduction of algebraicity, no moving-target Subspace or Vojta estimate, and no Bombieri–Pila point count. Likewise the factorial example is a profinite random sum, not a Mahler functional equation or a real reciprocal-series irrationality criterion. No Baker–Rumely equidistribution, adelic Poisson summation or transfer-operator spectral gap is established. The common-place comparison uses ordinary CRT compatibility, not an extension of those theories.

|Object or result|Classification and value|Round 4 / xhigh decision|
|---|---|---|
|[PROVED — PAPER] Residue cost, band energy, mixed differences|General definitions; characters, triangle inequality and Boolean inversion are standard. The archive already proposed the square cost.|Do not deepen notation alone.|
|[PROVED — PAPER] Lemma 1 and Corollary 2|General analytic tool and a lift-escape consequence for arbitrary laws; classical derivative method.|Only if variable exponent windows yield a stronger law theorem.|
|[PROVED — PAPER] Theorems 3–4|Standalone rigidity for continuous bounded-order interactions and a separated-support moment test. The finite-to-infinite selector step is the main independent contribution of this report.|Yes: test removal of finite order, not another isolated local character.|
|[PROVED — PAPER] Proposition 5 and remote recovery|General elementary criteria for discontinuity and dependence, using geometric sums and centered lifts.|Use as constraints, not a separate program.|
|[PROVED — PAPER] Theorem 6 and the decay counterexample|Standalone random-series application; factorial divisibility and independent parity subsampling are classical ingredients.|A control model for extensions, not evidence for a greedy trajectory.|
|[PROVED — PAPER] Theorem 7; determinant specialization|General restricted-measurement bound; only its substitution into tracked shadows is #282-specific.|No further finite-list optimization without a dynamical height source.|
|[PROVED — PAPER] Corollary 8 and odd no-go; [CONDITIONAL] certificate route|The no-go is unconditional for its class; the deductions of nontermination require an unrestricted witness. These are #282 applications, not new greedy recurrences.|Yes only for a genuine construction or a broader obstruction.|

**[OPEN] Specific deepening test.** For continuous fair-cube maps with integer single flips but no order bound, does finite integrated band cost still force integer differences between independent outputs almost surely? The target is *not* dependence on only finitely many coordinates (a finite junta).

**[PROVED — PAPER]** Assigning $j!$ when the first 1 is at position $j$ and zero to the all-zero string gives continuity at the all-zero string by divisibility, finite moment since $\sum 2^{-j}w(j!)<\infty$, and dependence on arbitrarily late bits. Thus the finite-junta strengthening already fails without bounded order. The exact point at risk is the loss of a highest constant face in (4). A positive answer to the weaker question would suffice for the selector step without evaluating null endpoints: for independent fair selectors $z,y$, both $(z,y)$ and $(1-z,y)$ are independent fair pairs. Subtracting their integer differences would give $P(z)-P(1-z)\in\mathbb Z$ almost surely. Unconditionally, the two complementary selections of independent input pairs are independent input copies, since each coordinate merely swaps two identically distributed independent variables. This supplies exactly the coset step of Theorem 4.

## 8. Reproduction and evidence boundary

Run from the workspace root:

~~~sh
python3 -B theory-exploration/round3/r3-G/verify_r3_g.py
~~~

**[EXACT COMPUTATION]** The standard-library verifier uses only integers and rational numbers for decisions. It rejects disabled assertions. The following are finite observations, not cutoffs in (1), estimates of an infinite sum, or Lean results.

|Test|Observed result|
|---|---|
|[EXACT COMPUTATION] All $N^{d+1}\le a<N^{d+2}$, counting distances at least $1/32$|Minimum hits: $(d,N)=(1,32):20/32$; $(2,8):4/8$; $(2,16):11/16$; $(3,8):5/8$. All four minimum means exceed $1/16$. The lcm multiple aliases exactly.|
|[EXACT COMPUTATION] Mixed faces on six fair bits|144 coefficient/modulus inequalities checked through degrees 3, 2, 1; remainder constant.|
|[EXACT COMPUTATION] Dense finite stress variant $a_i=(i!)^2$, $2\le i\le9$, $p_i=1/(i+1)$|512 input strings, 114 integer outputs, total mass 1; last-event bounds and all tested projections agree.|
|[EXACT COMPUTATION] Actual Theorem 6 schedule, $d=2$, first three fair bits|Four masses $5/8,1/8,1/8,1/8$ for the two visible pairs; 441 predictor bounds. Later terms vanish at these tested moduli by divisibility.|
|[EXACT COMPUTATION] Tracked one-digit prefixes, $m=7$|Odd $2/9$ vs $716690/3583449$: $\Delta=716688$, hits $84/89$. Square $34/225$ vs $27615034/248535225$: $\Delta=2236815000$, hits $1228/1307$. Both examples terminate on both sides. They test the distinction, not infinite survival.|

**[EXACT COMPUTATION]** The first square fixture used $u=351$, divisible by 3, and failed the denominator-multiplier assertion after reduction. The corrected choice $u=1051$ preserves the asserted identity; the assertion was not weakened. The corrected full command returned exit status 0.

**[OPEN] Final boundary.** A compatible law outside the proved obstruction, or an independent arithmetic argument on actual greedy orbits, is still missing. There is no inference from the finite verifier to either conjecture.
