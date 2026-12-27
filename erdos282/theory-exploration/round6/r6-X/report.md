<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# R6-X · How many independent prime-exponent patterns does a rational tail need?

**[OPEN]** I found neither a nonterminating rational seed nor a proof that all seeds stop. I do not know how to extract the representation in R5-X B. The unconditional extraction below goes in the other direction: an increasing number of independent multiplicative directions is necessary, even allowing approximation. It holds at the ordinary \(3/2\) spacing, with no assumption of near-quadratic growth.

**[PROVED — PAPER]** Let \(L_i=\log n_i\), and make a column \(X_i=(v_p(n_i)\log p)_p\) for each actual root. In any sufficiently late interval of \(N\) roots of one infinite rational orbit, fit the columns by **any** real linear subspace of dimension \(o(\log N)\), chosen even after seeing the interval. Then
\[
 \liminf_{N\to\infty}\frac1N\sum_i
   \frac{\operatorname{dist}_{\ell^1}(X_i,V)}{L_i}
 \ \ge\ \frac{49}{648}.
\]
In particular there are nonsingular prime-by-time minors of order \(\gg\log N\) in every such interval. The number of primes in a single basis vector is unrestricted. The constant is sharp for a scalar relaxation specified below, not claimed best for the orbits.

**[PROVED — PAPER]** Two other conclusions:

* A high-prime-power construction can meet the exact reduced prefix **denominators**, all ordinary cells and any fixed fraction below \(1/4\) of the denominator exponents in simultaneous prefix congruences. One version has no bounded-degree polynomial relation of subpower height on any fixed-width late root window. Another version has transcendental total, even with adaptive choices. Neither supplies the common small numerator at full precision.
* In an attempted infinite cascade of positive **unit** remainders, odd orders created in the reduced denominators must be paid for by cubes in the integer gaps. There is a quantitative bound including the intervening square gaps, and a sharp single-step cube threshold. This treats arbitrary ratios between successive unit denominators, not just square ratios.

The labels below govern their sections until replaced. The seven statuses used for classification are [LEAN VERIFIED], [PROVED — PAPER], [PROOF CANDIDATE], [EXACT COMPUTATION], [CONDITIONAL], [CONJECTURE], [OPEN]. No new kernel verification is claimed.

## 1. [PROVED — PAPER] Which cuts are being compared

Use \(r_0=x,\ n_{-1}=0,\ n_i=\max(n_{i-1}+1,\lceil r_i^{-1/2}\rceil)\) at positive remainder, \(r_{i+1}=r_i-1/n_i^2\). Zero stays zero. This is the indexing of R5-X §1 and the archive's `lean/GreedyTransfer.lean` with the incoming state made explicit. The domain is \(x\in[0,\pi^2/6-1)\cup[1,\pi^2/6)\). In the upper window subtract 1 first; 0 and 1 are trivial. In the lower window a full run from 2 would overspend. A last skipped \(m\ge2\) would leave less than \(m^{-2}\), insufficient for all subsequent roots since their sum is at least \(1/(m+1)\). A late skip gives ordinary cells thereafter: for \(n\ge4\),
\[
 0<r_{i+1}<\Delta(n_i)=(n_i-1)^{-2}-n_i^{-2}
       <\min(n_i^{-2},4n_i^{-3})
\]
on an infinite orbit. Do not impose this upper cap on an initial forced digit. Thus \(r_i\to0\), and \(x\) is the full sum.

Restart at an ordinary cut, writing \(\alpha\) for its incoming value. In §§2–4 allow any positive real word satisfying the same cells and identities, with algebraic \(\alpha\) of degree \(D\) for the obstruction. Write
\[
 P_t=\sum_{j<t}L_j,\qquad q=2/3,\qquad b=\log4 .
\]
Then \(L_{j+1}-b\ge(3/2)(L_j-b)\), hence \(P_t/L_t\le2+o(1)\), \(P_{t-m}/L_t\le2q^m+o(1)\) at fixed \(m\). For rational input \(A_0/B_0\), every reduced \(A_t/B_t\) satisfies \(B_t\mid B_0\operatorname{lcm}_{j<t}(n_j)^2\) and \(B_t>(n_t-1)^2\). These follow from the common identity
\[
             r_t=\alpha-\sum_{j<t}n_j^{-2}.                 \tag{1}
\]
In particular \(L_{j+1}\le(3+o(1))L_j\) in that case. No upper growth bound is needed for the main packing argument.

## 2. [PROVED — PAPER] A simultaneous approximation obstruction

For an integer \(m\ge1\) define the asymmetric price of a signed real column \(W\) by
\[
 e_m(X,W)=\sum_p\big((X_p-W_p)_++m^{-1}(W_p-X_p)_+\big),\qquad
 a_j=\min_{W\in V}e_m(X_j,W)/L_j .
\]
Here \(V\subset\ell^1(\text{primes})\) has real dimension \(r\). The minimum exists by coercivity in finite dimension. The normalized price is at most 1, and a minimizer has \(\|W\|_1\le(m+1)L_j\). In a finite test project \(V\) to the primes actually used from entry to the last tested column; this can only help the fit. All nets used below thus have finite support.

**Theorem 1 (window form).** Put \(d=m+1\). For every \(0<\eta<1/D\), among sufficiently late cuts \(t\) in any finite test, at most \(C_{m,D,\eta}^{\,r+1}\) violate
\[
 \boxed{\quad P_{t-m}+m\sum_{j<t} a_j L_j \ \ge\
                     (D^{-1}-\eta)L_t .\quad}               \tag{2}
\]
The constant is independent of the primes, the test length, the fitted plane and the input height. Lateness absorbs the fixed input height, as specified in the proof. There is no exceptional-set union over planes: the bound holds for each plane with its own exceptional cuts. On an infinite trace a fixed plane has the same bound by finite restriction.

### Proof: a common choice of weights for many different heights

Use [Evertse–Ferretti, Annals 177 (2013), Theorem 2.1, equations (2.4)–(2.18)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=7). The particular input needed is as follows. With independent local bases of \(d\) forms, at most \(R\) distinct forms in total, determinant products \(\Delta_{\mathcal L}=H_{\mathcal L}=1\), take finitely supported real weights with local sum zero and \(\sum_v\max_i c_{iv}\le1\). For fixed weights and \(0<\delta\le1\), the nonzero vectors satisfying
\[
   \prod_v\max_i\big(\|F_{iv}(z)\|_v Q^{-c_{iv}}\big)
           \le Q^{-\delta},\qquad Q\ge d^{1/\delta}
\]
for **any** such \(Q\) lie in a union of at most \(T(d,R,\delta)\) proper subspaces. Crucially the bound does not count the number of places with nonzero weights. We use the published theorem, not a conjectural height comparison.

Take \(K=\mathbb Q(\alpha)\) in its specified real embedding \(v_*\). Use product-formula absolute values, so the real log at \(v_*\) has factor \(1/D\), and above rational \(p\) the factors \(\lambda_v=[K_v:\mathbb Q_p]/D\) sum to one. At \(s=t-m\) take
\[
 z_t=(r_s,n_s^{-2},\ldots,n_{t-1}^{-2}).
\]
At \(v_*\) replace coordinate zero by coordinate zero minus the sum of the others, giving **exactly** \(r_t\); everywhere else use the coordinates. Thus \(R=d+1\) suffices and every nonzero full minor of the combined list is \(\pm1\). At the other infinite places all values are bounded in terms of \(\alpha\) because the subtracted rational sums are bounded.

Use minimizers \(W_j\) and \(W_*=\sum_{j<s}W_j\). Write the following raw arrays \(U_{iv}\), before subtracting their local means:
\[
 \begin{array}{ll}
 v\mid p:&\displaystyle \frac{\lambda_v}{L_t}
              (W_*(p),W_s(p),\ldots,W_{t-1}(p)),\\
 v=v_*:&\displaystyle -\frac1D(1,L_s/L_t,\ldots,L_{t-1}/L_t),\\
 \text{other infinite}:&\displaystyle -\lambda_v(0,L_s/L_t,\ldots,L_{t-1}/L_t).
 \end{array}                                                  \tag{3}
\]
At infinity use \(\lambda_v=[K_v:\mathbb R]/D\); the infinite factors sum to one. The array norm \(\sum_v\max_i|U_{iv}|\) is at most \(3d+1\) for late \(t\). Put \(H=8(d+1)\), \(Q_t=\exp(2H L_t)\), \(c_{iv}=(U_{iv}-\bar U_v)/H\) with \(\bar U_v\) the coordinate mean. These weights obey the theorem's normalizations.

Here is the calculation *before* replacing the weights by a net. Put \(w_j=\sum_p W_j(p)\) (signed), \(M_j=\sum_p(X_j(p)-W_j(p))_+\). At a finite place the log of coordinate zero is at most
\[
 \log^+\|\alpha\|_v + 2\lambda_v\sum_{j<s}X_j(p)
\]
by (1) and the ultrametric inequality. The other logs are exactly \(2\lambda_v X_j(p)\). After subtracting \(2L_t U\), summing the local maxima costs at most \(2\sum_{j<t}M_j+O_\alpha(1)\) over all finite places. This upper estimate needs no numerator model and even allows the same prime in every digit. At \(v_*\) the uncentered maximum costs \(O(1)\) by the cell for \(r_t\). The centering adds \(2L_t\sum_v\bar U_v\). The other infinite places cost \(O_\alpha(1)\) before centering, with the same digit logs weighted by their local factors. Thus for the resulting twisted height \(\mathcal H_t\)
\[
 \begin{split}
 \tfrac d2\log\mathcal H_t
 &\le \sum_{j<t}w_j+d\sum_{j<t}M_j
        -\sum_{s\le j<t} L_j-L_t/D+O_{m,\alpha}(1)\\
 &=P_s+m\sum_{j<t}a_jL_j-L_t/D+O_{m,\alpha}(1).              \tag{4}
 \end{split}
\]
The last equality uses \(w_j-L_j+dM_j=m e_m(X_j,W_j)\). For rational input the height error here is at most \((d/2)\log B_0+O_m(1)\). This is where changing the seed at every window would break the assertion.

The arrays lie in a real normed space of dimension at most \(dr+d\): the \(d\) finite columns lift from \(V\), and the infinite data are determined by the \(d\) ratios including the constant. Cover the actual arrays by a net of radius \(\eta/(8d)\) with centers among them. Disjoint half-radius balls compared with a ball of radius \(3d+1+\eta/(16d)\) give at most
\((1+16d(3d+1)/\eta)^{dr+d}\) centers. Centering at most doubles distances, so using the nearest center changes the log height by at most \(\eta L_t/(2d)\). At violations of (2), once the error in (4) is at most \(\eta L_t/4\), this leaves log height at most \(-\eta L_t/d\). Apply the theorem with \(\delta=\eta/(2Hd)\) once \(Q_t\ge d^{1/\delta}\). This argument does not apply a fresh subspace theorem separately to each time.

### Proof: bounding visits to one subspace

Change coordinates at the chosen real embedding to the row
\[
            (n_s^{-2},\ldots,n_{t-1}^{-2},r_t).
\]
For consecutive columns the log left/right ratio is \(2(L_{j+1}-L_j)+O(1)\), including the final pair. At a later row separated by \(g\ge3\) this is at least
\[
 L_{j+g}-O(1)\ge(3/2)^{g-1}(L_{j+1}-b)-O(1).
\]
Since \((3/2)^2>2\), each neighboring ratio grows by a factor exceeding \(1\cdot2\cdots d\) between such late rows. On any \(d\) rows spaced this way, a swap of two increasingly assigned columns to decreasing order increases the determinant term in magnitude by more than \(1\cdot2\cdots d\) (multiply adjacent ratios). The reverse permutation dominates the sum of the others. The determinant is nonzero over the real embedding, hence over the field. One proper space holds at most \(3(d-1)\) rows by sorting starts modulo three. Together with the net and the fixed bound \(T\), this proves (2).

The determinant step adapts the archive's `updates/2026-12-19/main-r1-r3/R3_CASCADE.md` §4. That argument already uses a subspace theorem and a last-tail form; it prices primes outside a set with a bound exponential in the **cardinality of the set**. The change here is to approximate the full weighted columns, including a predicted incoming column from all earlier cuts, before applying the parametric theorem. A single generator can have a million prime factors at no extra dimension cost.

## 3. [PROVED — PAPER] Extraction, quantitative exclusions and the price boundary

**Theorem 2.** For any interval \(I\) of \(N\) consecutive indices in the late part, allowing the plane to change between intervals,
\[
 \frac{1}{N}\sum_{j\in I}a_j
 \ \ge\ \frac{D^{-1}-2q^m}{2m}-\epsilon
              -\frac{C_{m,D,\epsilon}^{\,r+1}}N              \tag{5}
\]
for every fixed \(\epsilon>0\), once sufficiently late. To prove this sum (2) divided by \(L_t\) over \(t\in I\), ignoring at most \(C^{r+1}\) exceptions. The past before \(I\) costs \(O_m(1)\) in total: \(P_{\min I}\le3L_{\min I}\) and the inverse logs have a geometric tail. For \(j\in I\) its total coefficient, apart from \(m\), is at most
\(\sum_{t>j}L_j/L_t\le2L_j/(L_j-b)=2+o(1)\). Also \(P_{t-m}/L_t\le 2q^m+o(1)\). Taking \(\eta\) small and absorbing constants gives (5). For a fixed input a bounded initial segment does not affect the limiting assertion.

* For \(D=1,m=4\), (5) gives \(49/648\) even for this asymmetric distance, hence also for ordinary \(\ell^1\). Taking a plane spanned by the actual columns gives rank at least \(c\log N-O(1)\) with absolute \(c>0\). Row scaling by \(\log p\) does not affect rank. This gives the announced prime minors and the same lower bound for the rank of the group generated by those integer roots. It also excludes bounded-order constant-coefficient linear recurrences **of the valuation vectors** on arbitrarily long late blocks, even when the real coefficients are chosen anew per block.
* More generally a list of \(r\) positive rational generators per interval, arbitrary real combinations of their prime exponents, and independent multiplicative rational errors \(u_j/v_j\) in lowest terms cost at most \(\log(u_jv_j)/L_j\) per column in ordinary distance. Thus even subpower errors do not rescue \(r=o(\log N)\). The generators need not be roots, nor obey any recursion. For a coordinate plane the price is exactly the outside fraction of the root log, with multiplicity.
* For every fixed \(D\) choose \(m\) with \(2q^m<1/D\). Therefore on an infinite ordinary greedy word, even **one sequence** of intervals of unbounded lengths having \(r=o(\log N)\) and vanishing mean relative error forces the sum to be transcendental. This includes low-rank intervals separated by unrestricted intervening words. The proof requires neither membership of all roots in a fixed group nor a fixed set of exceptional primes.
* Finite rational shadow version: for each fixed rank \(r\) there are \(K,A\) such that if \(n_0>A\), a positive ordinary trace has roots through \(n_T\), \(T\ge K\), and the first \(T\) root columns have rank at most \(r\), then \(\log B_0>L_{T-K}/10\). Indeed take \(m=4,\eta=1/4\) in the **height calculation** (4). With zero error, \(P_{t-4}/L_t\le 2q^4+o(1)\) uniformly for large entry root (sum the \(O(t)\) errors against \(L_t\)). For \(t\ge T-K\) under the contrary bound the height cost is at most \(L_t/4+O(1)\). Thus (4) has right side at most \((2q^4-1+1/4+o(1))L_t\), enough for the same net and \(\delta\). There cannot be more than \(C^{r+1}\) such cuts with \(t\ge4\); take \(K>C^{r+1}+4\). This also works when \(n_T\) is terminal. No constant uniform in the rank is inferred.

**Sharpness of the indicated relaxation.** Keep only the limiting scalar tests (2) at **every** positive integer width, \(D=1,\eta=0\), on a two-sided geometric profile \(L_j=(3/2)^j\), using sums from \(-\infty\). A constant price \(a\) then needs exactly \(2q^m+2ma\ge1\) for all \(m\). Their maximum lower bound is \(49/648\): check \(m=1,\ldots,6\) directly and use \(1/(2m)\le1/14\) afterwards. Constant \(a=49/648\) meets all these scalar tests simultaneously, even with a price independent of \(m\) as for coordinate deletion. This says nothing about realizing equality by integer orbits. The factor \(m\) for an uncovered prime with a single positive error is exact in the local max-minus-mean calculation, but simultaneous coverage at overlapping primes could improve (4).

**[OPEN]** This is extraction of independent modular data, not a low-complexity formula for the roots. Large multiplicative rank does not rule out small additive circuits or polynomial recursions. Nor does an unbounded sequence of nonsingular minors select a fixed prime that constrains infinitely many future digits.

## 4. [PROVED — PAPER] Two adaptive constructions and an integer countermodel

Try to realize a rational total by cycling through \(h\) prime powers, increasing their orders so that old denominators are absorbed, while choosing the next growth band and the next congruence lift from the history. To avoid the simpler fixed-prime obstruction one can instead take \(h\) **composite** bases with disjoint supports of arbitrarily large size, change all bases on the next long block, and allow small off-base errors. For every such policy with arbitrarily long blocks of bounded rank and vanishing mean error, §3 precludes not only rationality but algebraicity of an infinite greedy sum. Even fresh primes outside the bases at every step are allowed. The following gives explicit controls and tests how much of (1) is left unused.

### 4.1 Two root schedules

Fix \(0<c<1/4\). Choose a transcendental \(\lambda>3/2\) and rational \(a>1\) sufficiently close to \(3/2\) and 1 respectively, and an integer \(h\) sufficiently large, that for \(\rho=a\lambda\)
\[
      (1-c)\sum_{k=1}^h \rho^{-k}>\rho .                    \tag{6}
\]
This is possible since the sum tends to 2 at the limiting parameters. Take \(T_0\) large and \(T_{i+1}/T_i\in\{\lambda,a\lambda\}\) with arbitrary choices. For example use the second ratio exactly at positive square indices. Take \(n_i=p_i^{k_i}\), \(k_i=\lceil T_i/\log p_i\rceil\), with either

1. the first \(h\) odd primes repeated cyclically, or
2. the successive odd primes, never repeated.

Here \(L_i=T_i+o(T_i)\) uniformly as the entry scale grows. In the second case \(\log p_i=O(\log(i+2))\) suffices: as in note 01, \(4^u/(2u+1)\le{2u\choose u}\le(2u)^{\pi(2u)}\) by prime valuations, so a quadratic bound on \(p_i\) eventually suffices. Each used exponent sets a strict new record at that prime. For large entry scale \(n_{i+1}^2\ge n_i^3\). The full tail after \(n\) is at most \(n^{-3}/(1-1/n)<\Delta(n)\) by comparison of successive costs. Both are genuine greedy words for their real totals in the lower window; truncations stop exactly. The first total is transcendental by §3. For the second, distinct binary choices give distinct words and totals (the first differing target bands give distinct prime powers), so at most countably many choices can have algebraic total. This does not decide the total of the specific square-index choice in the second schedule.

**No bounded-degree root relation, in a precise sense.** Fix a window length and total degree. Normalize its log vector by \(L_i\). Up to a vanishing error the entries are \(1,\lambda a^{b_1},\lambda^2a^{b_2},\ldots\), with only finitely many exponent lists \(b_j\). Any two different allowed monomials have distinct limiting log weights for every list by transcendence of \(\lambda\). The smallest gap is positive. Hence for some \(\gamma>0\) every nonzero rational polynomial of those bounds, even changing at each index with individual coefficient heights \(\le n_i^\gamma\), is nonzero on every sufficiently late window: the leading term dominates, since nonzero coefficients are also \(\ge n_i^{-\gamma}\) in absolute value. The second schedule even has independent valuation columns on **every** interval. This refutes extraction of these root relations from the data below. It is not avoidance of every conceivable description: fixed-modulus repetitions are unavoidable, and auxiliary states need not be polynomials of the roots.

### 4.2 Stress test: replacing all primes between blocks

There is a version separating (5) from fixed-set escape even qualitatively. Partition positive indices into \([N,2N)\) for \(N=1,2,4,\ldots\). In each block make \(h\) disjoint packages, each a product of \(N\) consecutive unused odd primes, taking the primes in order, never reusing one between blocks. Cycle through the packages within the block, using the same ceiling rule as in §4.1 with the **whole package** in place of \(p_i\). Give index zero a separate odd prime. Each package log is \(O_h(N\log(2N))=o(T_N)\), so the rounding argument, greediness and monomial separation persist. Its \(N\) primes each contribute \(O_h(1/N)\) of the root log: their logs are \(O_h(\log N)\), and the product of \(N\) distinct primes is at least \(\prod_{j=1}^N j\).

Thus on these intervals even the best set of \(o(N)\) primes misses \(1-o(1)\) of **every** digit log, yet a plane of dimension \(h\) fits with error zero. Every fixed set of primes disappears altogether. The package powers are strict records, so the exact denominator construction below still works: the last \(h\) packages have disjoint supports. Nonetheless the real sum is transcendental by (5). This example explains the difference between the number of prime indices and the dimension needed to predict their orders. There is no recurrence relating the choices in successive blocks.

### 4.3 Full denominator accuracy, partial numerator accuracy

Take \(B_0\) a sufficiently large even power of 2 and \(x=A_0/B_0\) with \(A_0\) odd and
\[
              2/n_1^2 < x-1/n_0^2 < 4/n_1^2 .
\]
This entire interval lies in the first cell for large entry scale. Define
\[
 B_i=B_0\operatorname{lcm}_{j<i}(n_j)^2,\quad
 F_i=B_i\Big(x-\sum_{j<i}n_j^{-2}\Big),\quad
 D_i=\prod_{p\mid B_i}p^{\lfloor c v_p(B_i)\rfloor}.
\]
All \(F_i\) are positive integers by the tail bound and the choice at entry. They are units at every prime of \(B_i\): at 2 only the input has maximal order and at each odd prime a single root does. Thus \(B_i\) is **exactly** the reduced denominator of the formal residual at the same \(x\), not just an upper bound. In particular \(B_{i+1}=\operatorname{lcm}(B_i,n_i^2)\). These \(B_i\) are squares; their square roots are the minimal square clearers.

Choose \(A_i\), \(i\ge1\), in the progression \(F_i\bmod D_i\) inside
\[
 B_i\left[n_i^{-2}+n_{i+1}^{-2},\ n_i^{-2}+2n_{i+1}^{-2}\right).    \tag{7}
\]
Its length is \(B_i/n_{i+1}^2>B_i^c\ge D_i\). Indeed for \(i\ge h\) the last \(h\) primes are distinct and \(\tfrac12\log B_i\ge\sum_{k=1}^h L_{i-k}\); use (6) and uniform rounding slack. Increase \(B_0\) to cover the first \(h\) cuts before choosing \(x\). All exponents can be made large enough that the floor retains at least one layer per prime. Thus every \(A_i/B_i\) is reduced. For \(i\ge1\), (7) lies strictly inside the required cell after division by \(B_i\); moreover \(A_i/B_i<\Delta(n_{i-1})\) by the strict log spacing. All ratios \(g_i\) follow the chosen two bands asymptotically, and \(1-o(1)\le\log B_i/(2L_i)\le2+o(1)\) by these cells and the product bound. The local upper test on the step error holds as well.

What is missing is exact equality \(A_i=F_i\). In fact \(x\) exceeds the true total by a fixed positive amount, whereas (7) tends to zero after division. The integer errors \(A_i-F_i\) are divisible by the specified powers **simultaneously relative to the same input and the entire prefix**, not merely relative to an independently varied previous remainder. Equivalently in ordinary absolute values the error in (1) is on a lattice of mesh \(D_i/B_i\). It is the occupied integer in the shrinking real interval that matters. With all exponents retained, \(A_i\equiv F_i\bmod B_i\) and \(0<A_i,F_i<B_i\) would force equality. The fraction \(1/4\) is the limiting width price in this construction, not an impossibility theorem for larger fractions.

**[OPEN]** The fresh-prime control passes rank extraction without having a low-degree root relation. The cycling control fails extraction despite paying for high powers of every prime in the congruences. The two controls separate three demands: prime directions, numerical height, and the actual common residual. Neither is a nonterminating rational trace.

## 5. [PROVED — PAPER] A square-specific invariant and a second failed construction

Attempt a different adaptive construction: keep remainders \(1/B\), choosing cancellations so that the **ordinary** denominators divide one another, or at least avoid high prime powers in the cancellation. Here the ratio is not required to be a square. For example \(B=14,\ n=4\) has gap 2 and gives \(B'=112\), a nonsquare ratio 8; the next root 11 gives gap 9 which does not divide \(11^4\), so this choice leaves the unit family. The following bounds are not based on the search.

### 5.1 Exact parity accounting for arbitrary positive rational steps

At \(A/B\) reduced, root \(n\), write
\[
 E=An^2-B>0,\quad G=\gcd(E,Bn^2),\quad
 A'=E/G,\quad B'=Bn^2/G.
\]
Write \(U(B)=\{p:v_p(B)\text{ odd}\}\), and \(J=U(B')\setminus U(B)\). For **all** cuts
\[
 \begin{split}
 U(G)&=U(B)\mathbin{\triangle}U(B'),\\
 \sum_{s\le i<t}|U(G_i)|&=|U(B_s)|-|U(B_t)|
                              +2\sum_{s\le i<t}|J_i|,\\
 p\in J&\ \Longrightarrow\
 v_p(B)=2v_p(n)>0,\qquad v_p(G)\ge 2v_p(n)+1\ge3.          \tag{8}
 \end{split}
\]
The first two lines use valuation parity, then telescope the loss and gain of elements. For the third, different positive denominator orders in the subtraction, or just one positive order, leave the larger order unchanged. Equal zero cannot create a denominator. Only a tie at positive even order can leave a smaller odd order. This proves the cubic charge including at 2.

The charge 3 is **best possible at arbitrarily large ordinary roots for every prime**: take \(n=pm,\ B=p^2(m^2-p)\), \(p\nmid m\), \(m\) sufficiently large. Then \(E=G=p^3<2n-1\), \(B'=p m^2(m^2-p)\), and \(p\) enters \(U\). Hence creating an odd order costs a cube, not merely the radical of a shared modulus.

### 5.2 A complementary divisor on an odd square gap

For a transition \(1/B\to1/B'\) let \(d=n^2-B\), locally reusing \(d\). Then
\[
 B'=n^4/d-n^2,\quad d\mid n^4,\quad G=d,\qquad
 \frac{B}{\gcd(B,B')}=\frac d{\gcd(d,n^2)} .                \tag{9}
\]
In particular ordinary nesting means \(d\mid n^2\). Cubefreeness implies nesting here since \(d\mid n^4\). If \(d=t^2\) is nested, \(n=tm\) and \(t^2<2n-1\), so \(m>t/2\). For the following root \(y\) and gap \(D'=y^2-B'\) one gets
\[
 \begin{array}{ll}
 t\text{ even}:& y=tm^2-t/2,\quad D'=t^2/4,\\
 t\text{ odd}: & y=tm^2-(t-1)/2,\quad
 D'=tm^2+(t-1)^2/4,\quad y=D'-(t^2-1)/4 .
 \end{array}                                                 \tag{10}
\]
Indeed \(B'=(tm^2)^2-t^2m^2\); subtract from the indicated squares and check \(0<D'<2y-1\) for large \(n\), using \(m>t/2\) (for odd \(t\) this needs \(tm^2>(t+1)^2/4\)). This rounding is also in the archive's `updates/2026-12-19/main-r1-r3/R3_EXPLICIT.md` §1.

**Lemma.** If \(t>1\) is odd, the next transition cannot be nested, **whether or not its gap is a square**. In fact put \(h=(t^2-1)/4\), \(c'=D'/\gcd(D',y^2)\). Then
\[
      Q=c'h^2/D'\in\mathbb Z_{>0},\qquad
      4Q\equiv c'\pmod t,\qquad 4Q<c't .
\]
This follows from \(y=D'-h\), \(4D'\equiv1\bmod t\), \(16h^2\equiv1\bmod t\), and \(4D'>t^3\). For \(c'=1\) this requires a positive multiple of four strictly below \(t\) congruent to 1 modulo \(t\), impossible. This uses the gap itself, rather than a square root of the next gap as in `updates/2026-12-19/creative-D/proofs/Lattice.lean` (two_cells).

### 5.3 Bounding all the intervening square gaps

For clarity the remaining assertions here concern an **infinite** unit tail, with the few later steps needed below always present. First exclude a sufficiently late gap 1 when the next gap is cubefree. At gap 1 with root \(n\), (10) gives next root \(n^2\), gap \(n^2\), so \(n\) is squarefree under this hypothesis.

* For odd \(n\), the next odd branch has gap \(D'=n^3+(n-1)^2/4\). To continue as units requires \(D'\mid y^4\), hence \(D'\mid h^4\) by (10). But \(4D'=(n+1)(4n^2-3n+1)\). Thus \(4n^2-3n+1\) divides \(4h^4\), hence \((n^2-1)^4\); its gcd with \(n^2-1\) divides \(2\cdot8\) by evaluation at \(1,-1\). Impossible for large \(n\).
* For even squarefree \(n=2u\), \(u\) is odd. The even branch from \(n^2\) gives root \(u(8u^2-1)\) and gap \(u^2\). At the next odd branch,
\[
             4D'=4u(8u^2-1)^2+(u-1)^2 .
\]
Again \(D'\mid((u^2-1)/4)^4\) is necessary. The displayed polynomial takes values \(196,-192\) at \(1,-1\), so its gcd with \(u^2-1\) divides \(196\cdot192\). Its magnitude is unbounded and it must divide \((u^2-1)^4\), again impossible.

In particular on an infinite unit tail two successive cubefree transitions starting with a square gap require the **first** square root to be even: odd \(>1\) fails by the lemma, and 1 fails above. The second gap is then square with odd root since the first gap is cubefree. Thus in **any run of cubefree gaps** all squares are confined to the final two positions. The two-position local phenomenon really occurs: take odd squarefree \(u>1\), \(n=2u(u+1)\), \(B=n^2-4u^2\). The first two gaps \(4u^2,u^2\) are cubefree and both pay for unit successors by (9)–(10). This is a finite control, not an infinite extension.

**Theorem 3 (unit-cascade cost).** In every sufficiently late interval of \(N\) transitions of a hypothetical infinite unit tail, let \(C\) be the number of gaps divisible by some prime cube. Then
\[
 \boxed{\qquad N\le |U(B_s)|-|U(B_{s+N})|+\sum_{s\le i<s+N}|J_i|+3C+2 .\qquad}     \tag{11}
\]
Indeed each nonsquare cubefree gap removes at least one odd order since it cannot create one. The total number of removals is \(|U(B_s)|-|U(B_{s+N})|+\sum |J_i|\) by (8). There are at most \(2(C+1)\) square cubefree gaps and \(C\) remaining gaps. In particular **eventual cubefreeness is impossible**, without any fixed prime set. If each cubic event creates at most \(k\) odd orders, its lower frequency from a fixed late start is at least \(1/(k+3)\).

**Ordinary nesting alone is also impossible.** Under nesting every \(d\mid n^2\), and an odd order in \(B\) cannot be newly created by the nondecreasing denominator valuations: at a positive tie the order cannot go up, and any strict increase off a tie goes to an even order. Thus (8) implies only finitely many nonsquare gaps. In the eventual nested square tail (10) halves the even roots until an odd one appears. An odd root \(>1\) is impossible by the lemma. From root 1 the next gap root is \(n\); if this is odd it fails immediately, and if even repeated halving either encounters an odd \(>1\) or returns to 1. In the latter case the root **at that returned gap 1** is odd, since the last halving is from gap root 2 and gives \(2m^2-1\); the next gap root is that odd integer \(>1\). This closes the case without a square-ratio assumption at entry. The archive also has a stronger but technically different bounded-denominator square-gap result (`updates/2026-12-19/creative-C/DISCOVERY.md` §2); the point here is the explicit parity budget, the single odd-step test with unrestricted following gap, and the cubic frequency consequence.

**[OPEN]** If many orders are created on one cut, (11) prices them with multiplicity of distinct primes, not by time alone. Neither (11) nor the auxiliary odd-step lemma rules out arbitrary nonnested unit tails, much less a trace with unrestricted reduced numerators.

## 6. Scope checks and reproduction

**[PROVED — PAPER]** The objects used here differ from the terminal counts of notes 03–05 and tracks A/C. The minimal square clearer of \(A/B\) is \(\prod p^{\lceil v_p(B)/2\rceil}\); in (8) it is the **ordinary** denominator whose parity matters. Gaussian norm equations in terminal splices cannot simply be imposed on nonterminal roots. The common lift distinction of R3-S §§2–3 and R4-S §§1–3 is why (7) is deliberately compared to the same \(F_i\), not to independently chosen congruence classes. Note 01 prices a probability law on compatible residues; there is no assumed distribution here. The twice-cubic words of note 02, the cubic ladders in track C and the finite approximants discussed in R5-X and R5-redteam §5 do not give unbounded late tests at fixed entry height and low rank. In contrast to track X and R5-X B, no real continuation in a parameter, polynomial marker, or pole identity occurs in (2). The archive's December 22 polynomial-probe countermodel concerns directional degrees on weighted terminal overlap graphs; (4) instead compares many numerical windows with finitely many common systems of weights. None of the present claims relies on a priority assertion.

**[EXACT COMPUTATION]** Run from the lab root with assertions enabled:

~~~sh
python3 -B theory-exploration/round6/r6-X/verify_r6_x.py
~~~

Observed exit 0 and stdout:

~~~text
geometric prices: optimum m=4, 49/648; pseudo-orbit slack positive
packages: 3 blocks, 21 disjoint bases, 40 roots
1/2: 22 positive cuts; five-row determinant: dominant term beats 119 others
centered heights: (4) checked on 140 signed and unsigned fits
parity ledger: 12035 transitions, 1040 births; 8 sharp cube examples
unit cuts: 7465 valid, 558 odd nested obstructions; 4 two-step controls
rotating profile: 15 cells, 14 common-prefix congruences, 14 wrong numerators
fresh profile: 15 cells, 14 common-prefix congruences, 14 wrong numerators
~~~

The package test uses seven bases per block, verifies that the exponent columns span exactly seven directions within each block and checks disjointness between blocks. The two integer controls use \(c=1/5\), a 12-prime cycle or successive primes, and rounded multiples of \(n^{3/2}\) for modest finite sizes; they do not simulate transcendental log ratios. The unit scan uses \(4\le n\le500,\ 1\le d<2n-1,\ d\mid n^4\). The height test evaluates the \(d\)-th power directly for rational templates: after scaling the finite coordinates by the squared fits the product of the finite maxima is the lcm of their denominators divided by the gcd of their numerators. The determinant check uses starts \(5,8,11,14,17\) on \(1/2\). These are finite arithmetic checks, not evidence for the size of an exceptional union, an infinite orbit, or a conjectural asymptotic frequency.

## xhigh Recommendation

**[OPEN] No.** There is no mechanism here forcing an arbitrary rational orbit into low approximate multiplicative rank. In particular the fresh-prime profile evades that test. A concrete missing implication is to turn the common occupied numerator in (1), rather than just the prime orders or partial congruences, into a restriction on such high-rank words.

## Handoff Candidates

1. **[PROVED — PAPER]** Theorems 1–2: independently check the twisted-height centering, degree factor, finite net uniformity and the \(49/648\) average. The algebraic-total criterion can be tested separately from the square-specific assertions.
2. **[PROVED — PAPER]** Theorem 3 and the complementary divisor lemma: audit the cubic charge at ties, gap 1 and the distinction between a terminal run and an infinite unit tail.
3. **[PROVED — PAPER]** The integer profiles (6)–(7), including the changing packages: exact denominator and common truncated numerator tests, with no bounded-degree small-coefficient root relation. These are controls for proposed extraction arguments, not counterexamples to the square conjecture.
