SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude  
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Track T-B — Bad-reduction integral escape and Odd Greedy

## 1. Executive verdict

**[PROVED] T-B1 (paper proof, §4).** Suppose at one denominator prime the reduced numerator has between two and $p-1$ roots in the residue field, all simple. At sufficiently deep logarithmic time the number of surviving integers in **any** interval of length $X$ is $O_f(X^{\alpha-\epsilon_f})$, where $\alpha$ is the local Hausdorff dimension and $\epsilon_f>0$. The result includes prime powers, other denominator factors and branches with vanishing or indistinguishable second derivatives modulo $p$. The new step here is to force slope separation using an entire linearizer and randomly occurring finite words. No transversality hypothesis on the jets is required.

**[PROVED] Explicit versions.** For the two test quadratics, in order, the exponents can be taken to be **0.424980** and **0.614088**, respectively. For the phase-zero **unit** tree of the eight-cycle the exponent can be taken to be **0.2696026**. The last gain over the archived Fourier calculation is small but strict: it uses a joint two-digit moment, not a new claim to the original Fourier saving. These are upper bounds, not asymptotics. No global priority or new Lean check is asserted.

**[PROVED] Correction to the premise.** For the actual rational polynomial $F$ the unrestricted integral sets at **all three** bad primes have interior and dimension one. In fact $I_{\rm esc}(F)$ has natural density **$221/104412$**. The dimension $\log_{13}2$ belongs to the unit-restricted problem. Conflating the two would give a false disproof of Odd Greedy.

**[EXACT COMPUTATION]** In $[-100000,100000]$ there are 422 formal escapes for $F$, none legal, and no escapes for either test quadratic. This is an infinite-time classification **inside this box**, not a projection from a long run.

**[OPEN]** Neither emptiness for the two test quadratics, nor a zero-Haar polynomial counterexample, nor `Erdos282.erdos_282` is established here.

## 2. Maps and the two different local problems

Normalize $f=P/M$ by removing common content with $M>0$. Write $K_p=\{x\in \mathbb Z_p:f^j(x)\in \mathbb Z_p \forall j\ge0\}$, $N_k(I)$ for the number of integers in $I$ integral through iterate $k$, and $I_{\rm esc}$ for all-time integral starts with $|f^j(x)|\to\infty$. Haar mass of $\mathbb Z_p$ is one; $|p|_p=p^{-1}$. Integrality at all denominator primes suffices, by induction. The complex or completed-algebraic-closure filled Julia set is not the definition of $K_p$.

### 2.1 Test maps [PROVED]

Put $q=p^e, e=v_p(M)>0, G=P/(M/q)$. At a simple root modulo $p$, Hensel lifting gives a unique zero $a$ in the class. The branch solving $G(b(y))=qy$ is
$b(y)=a+qH(y)$, with $H$ an integral restricted series reducing to a unit linear map. Indeed $G(a+qt)/q=G'(a)t+qR(t)$ has an inverse by contracting substitution in the coefficient sup norm. A restricted series means coefficients tend to zero; affine reduction of unit slope implies an isometry by divided differences. With exactly $s$ roots, all simple, these are **all** branches. Thus depth $k$ gives exactly $s^k$ classes modulo $q^k$; every class extends. Mass is $\lim(s/q)^k$, dimension $\log_q s$: the cylinders give the upper bound and equal word mass gives the matching ball bound, with a fixed factor for intermediate radii.

| Map | Bad prime(s): allowed first residues | Haar mass; dimension |
|---|---|---|
| $f_1=(x^2+1)/5$ | 5: 2,3 | $0;\log_5 2$ |
| $f_2=x(x+1)/3$ | 3: 0,2 | $0;\log_3 2$ |
| $C=(x^3-x)/5$ | 5: 0,1,4 | $0;\log_5 3$ |
| $D=u(u-1)/7, u=x(x-1)$ | 7: 0,1 (5 is nonsquare) | $0;\log_7 2$ |
| $J=x(x+1)/15$ | 3 and 5: $0,-1$ | each $0;\log_p 2$ |
| $H=x(x-1)/6$ | 3: 0,1; 2: both | at 3: $0;\log_3 2$; at 2: $1;1$ |
| $T=x(x-1)/2$ | 2: both | $1;1$ |

Here $D$'s numerator is $x^4-2x^3+x$: both root second derivatives vanish, so the leading curvature test alone fails. For $f_1$, $f_1(2+5t)=1+4t+5t^2$ takes **every** residue modulo 5; the initial Python lift gave $2^{12}=4096$ classes at depth 12. There is no modular collapse. An all-integral $f_1$ orbit must escape: the small absolute inputs $0,1,2,3,4$ fail immediately or eventually reach 1, and for $x\ge5$ the map strictly increases. For $f_2$, reflection $x\mapsto-1-x$ preserves the image; the only nonescaping all-integral starts are $0,2,-1,-3$. In fact 1 fails and positive integers above 2 increase. For $T$ the six starts $-2,-1,0,1,2,3$ account for all nonescapes; all others enter $x>3$ and increase.

### 2.2 Exact extraction [PROVED] [EXACT COMPUTATION]

Archive paths below are relative to the authorized `sync-erdos282-odd-greedy-notes` tree. Sources: `STATUS.md`, `docs/THEORY_REPORT_R2.md` §1, `docs/R2_ADELIC.md` §§1–2, `updates/2026-12-20/core-transcendence/experiments/diagonal.py`, and `updates/2026-12-21/atg-witt-jets-and-carries/proofs/{Jets,Legality,Wander}.lean`. The lab README separates its square-greedy results from this open odd problem.

Use cyclic $A=(8,11,16,13,16,11,8,13)$, phase zero first. With cancellation one, $A_i d_i-b_i=A_{i+1}$, $b_{i+1}=b_i d_i$. Thus
$$
 B_0=X,\quad B_{i+1}=B_i(B_i+A_{i+1})/A_i,\quad F=B_8.
$$
An exact coefficient representation, without printing 257 coefficients, is
$$
 U_0=X, C_0=1,\quad U_{i+1}=U_i(U_i+A_{i+1}C_i),\quad
 C_{i+1}=A_i C_i^2,\qquad
 F=\frac{U_8}{2^{550}11^{68}13^{17}} .
$$
The verifier multiplies the polynomials, checks monicity and degree 256 and compares independent rational evaluations, including nonintegral outputs. The denominator is not the derivative scale $2^{10}11^2 13^2$. For this monic-row composition a negative valuation propagates as $2v_p(b_i)-v_p(A_i)$, so no intermediate failure can be repaired by a later formal return.

Let $E_p$ require every intermediate $b_i$ to be a unit as well. For integer $b>16$, membership at $2,11,13$ in these three sets is equivalent to legality for this word: each quotient is then integral and odd, the positive gap is below $2A_i$, and the next state is reduced. Conversely any acquired prime in this list persists under multiplication by integer choices and eventually violates reducedness. These statements are about the infinite path, not a claim that every excluded finite prefix is already illegal at its first nonunit.

The archived witness $b=3533$ gives choices $443,142285,13918309808$; the third is even. Yet $b_3=3099509566402565922320$ is divisible by $13\cdot2288$. For $y_i=b_i/A_i$,
$$
 y_{i+1}=y_i+(A_i/A_{i+1})y_i^2 .
$$
Since $2288=\operatorname{lcm}(A_i)$, the lattice $2288\mathbb Z$ is invariant in this coordinate. This explains the escape and also gives the progression $8\cdot2288\,\mathbb Z_{>0}$ immediately. Neither is a zero-mass counterexample.

### 2.3 Exact local masses and dimensions for $F$ [PROVED] [EXACT COMPUTATION]

| $p$ | $\mu(K_p)$ | $\dim K_p$ | $\mu(E_p)$ | $\dim E_p$ |
|---|---:|---:|---:|---:|
| 2 | $11/336$ | 1 | 0 | $4/10$ |
| 11 | $221/1243$ | 1 | 0 | $\log_{11}\sqrt8$ |
| 13 | $4/11$ | 1 | 0 | $\log_{13}2$ |

**Odd primes.** Group rows through the next division by $p$, inclusive. Let $P_s$ be $p$ times this block starting at phase $s$. If the last input is 0 modulo $p$, the preceding row already supplied at least two factors of $p$ since its added constant is $p$; the output stays divisible by $p$ and this persists. If the last input is minus the next symbol, a simple root of $P_s$ maps its full ball uniformly onto $\mathbb Z_p$. Other residues fail, except for the separately listed singular root. Direct enumeration modulo $p^2$ gives:

| $p,s$ | trapped inputs mod $p$ | regular inputs | singular |
|---|---|---|---|
| 11,0 | 0 | 2,9 | — |
| 11,2 | 0,2,7,9 | 4,5 | — |
| 11,6 | 0,4,5,9 | 1,3,6,8 | 10 maps to 7 at phase 2, trapped |
| 13,0 | 0,2,5,10 | 4,11 | — |
| 13,4 | 0,2,5,10 | 6,9 | — |

At 11 the survival masses solve $u_0=(1+2u_2)/11, u_2=(4+2u_6)/11, u_6=(5+4u_2)/11$; at 13 both phases have $u=(4+2u)/13$. The singular digit **counts** in the raw mass but not in the unit tree. Regular branches never pass through zero before the division, since zero would persist until it. For the infinite unit tree retain only regular branches, with later digits imposing the next unit condition. The alternating branch counts give the dimensions by cylinder mass.

**At 2.** The initial row maps each of $0,5\bmod8$ uniformly onto $\mathbb Z_2$, so raw mass is $u_1/4$, where $u_s$ now starts at odd phase $s$. Group the next two rows:
$$
 (a,b,c)=(A_s,A_{s+1},A_{s+2}),\quad b=2^e,\quad
 w=x(x+b)/a,\qquad T_s(x)=w(w+c)/b .
$$
On odd inputs integrality selects $1,-1\bmod 2^{e-1}$ by checking $x^2+ac\bmod 2^e$. Each ball maps uniformly onto $\mathbb Z_2$: the numerator derivative has valuation one, and substitution of the ball parameter after division gives unit linear term and even higher coefficients. Thus the odd contribution is $2^{2-e}u_{s+2}$.

For $m=v_2(x)>0$ the next valuation is $2m-e$ if $m<e$, at least $m+1$ if $m=e$, and $m$ otherwise. Values $m\ge4$ are safe, $m=1$ fails. At phases 5,7, $m=3$ is safe and $m=2$ leads to failure. At phase 3, $m=3$ leads to $m=2$ at 5 and fails. At phase 1, $m=2$ gives a failed phase-3 pair as checked modulo $2^{12}$. The remaining two cases reach phase 7 **even**, hence survive just when divisible by 8. Enumerating the input modulo $2^{14}$ gives the following counts by phase-7 residue $0,\ldots,7$:
$$
 (s,m)=(1,3): (512,0,512,0,0,0,0,0),\quad
 (3,2): (512,0,512,0,512,0,512,0).
$$
This exhausts the lifts: the three divisions lose at most $4+4+3$ bits. Thus $u_s=3/32+u_{s+2}/4$ for $s=1,3$ and $u_s=1/8+u_{s+2}/2$ for $s=5,7$, giving the table. For units start at $13\bmod16$, with odd phase coordinate $(x-1)/2$ after row zero. Each pair has two inverse choices of contraction $2^{-(e-1)}$ in this coordinate (restrict output to odd); four pairs cost $3+3+2+2=10$ bits.

**[PROVED] Density.** Each raw set is closed. Each contains the corresponding local lattice $8\cdot2288\,\mathbb Z_p$, so has dimension one. Outside its permanently trapped open cylinders the surviving paths have zero Haar mass: the regular mass contracts geometrically, and the exceptional transitions above resolve in bounded time. Thus inner and outer finite cylinder approximations have the same limiting mass. CRT gives the ordinary density of the simultaneous integer set as the product $221/104412$. All $b>0$ escape by the increasing reciprocal recurrence (increments bounded below by a positive constant along that orbit), and $b<-11$ becomes positive after one row. Removing finitely many exceptions does not affect density.

## 3. Literature and obstruction audit

The scope statements below concern applications to this problem, not a claim that no stronger theorem exists.

* **[PROVED] Exceptional target.** Silverman's 1993 integral-orbit theorem uses that the second iterate is not a polynomial; see the statement of the earlier result and Theorem 11 in [Hsia–Silverman, Pacific J. Math. 249 (2011)](https://msp.org/pjm/2011/249-2/pjm-v249-n2-p04-p.pdf). The quantitative proximity theorem uses a wandering point and a **nonexceptional** target. Here $\infty$ has just one backward point, of multiplicity $d^n$ at depth $n$. Moving it by conjugacy moves the exceptional point too. A nonexceptional finite mark can give small relative valuations, not nonintegrality at infinity.
* **[PROVED] Capacity.** For an $s$-branch tree above, the logarithmic energy on $\mathbb Q_p$ equals $\log q$ times the expected common-prefix length for two independent draws: distinct first branches have unit distance. At level $j$ the sum of squared masses is at least $s^{-j}$, with equality simultaneously for uniform digits. Hence the capacity is $q^{-1/(s-1)}$, **positive** even at zero Haar mass. In particular it is $1/5,1/3$ for the toys. Compare ${\rm cap}(\mathbb Z_p)=p^{-1/(p-1)}$; the unrestricted adelic factor at an ordinary good prime is the unit disk over the completed algebraic closure, of capacity 1, not a demand that every algebraic conjugate lie in $\mathbb Q_p$ at every prime.
* [Baker–Hsia](https://arxiv.org/abs/math/0305181) give the polynomial filled-set product formula with local capacity $|a_d|_v^{-1/(d-1)}$; [Baker–Rumely](https://arxiv.org/abs/math/0407426) treat homogeneous capacity and small-point equidistribution; [DeMarco–Rumely](https://arxiv.org/abs/math/0601109) give resultant/pullback formulas. Full filled sets have global product one and require boundedness also at infinity. An escaping point has positive canonical height, its forward heights grow, and it is not such a small-point sequence. With real window $[-X,X]$ the archimedean capacity is $X/2$, so any fixed positive finite-place product eventually loses the subunit obstruction. [Rumely's adelic Fekete–Szegő theory](https://arxiv.org/abs/1203.1213) concerns conjugate sets with local hypotheses; subunit finiteness for a fixed compact problem is not emptiness, and superunit existence in appropriate neighborhoods or with additional local conditions does not force degree one or membership in an arbitrary exact thin set.
* **[PROVED] Height accounting.** Put $D_n=M^{(d^n-1)/(d-1)}$, $P_n=D_nf^n$; homogenizing gives integral coefficients, not necessarily lowest terms. On an integral orbit $P_n(x)=D_n x_n$, so the purported large gcd with $D_n$ is precisely $D_n$. For escape, $\log|x_n|=\kappa(x)d^n+O_f(1)$ eventually, by summing the bounded error in the logarithmic recurrence; $\kappa>0$ by restarting sufficiently far out. It is not generally $\log|x|$. The two logarithmic sizes are both of order $d^n$, with a built-in common factor, not two independent exponential sequences. The [Bugeaud–Corvaja–Zannier gcd estimate and S-unit setting](https://math-tsumura.fpark.tmu.ac.jp/corvaja.pdf) need independence or corresponding exceptional-locus control. The numerators are not shown to be S-units; varying iterate degrees and inverse fields do not supply fixed Subspace Theorem data. Siegel on the affine line with a single point removed at infinity gives no finiteness; adding marks imposes new integrality conditions not present here.
* **[OPEN] Mahler and automata.** A Böttcher inverse satisfying a nonlinear composition equation need not be a linear Mahler system evaluated at a regular algebraic input; compare [Adamczewski–Faverjon on special values](https://adamczewski.perso.math.cnrs.fr/Mahler_selecta_new.pdf). An integer evaluation does not imply an algebraic growth parameter. Even a full shift of allowed inverse symbols is not a finite transducer from ordinary input digits to the whole itinerary: no such transducer is supplied by Hensel lifting. If the itinerary of an infinite expanding-tree survivor were eventually periodic, contraction would force an eventually periodic point, ruling out escape. Eventual constancy of an integer's ordinary base-$p$ digits does not prove that premise.
* **[PROVED] Different counting questions.** [Chang–D'Andrea–Ostafe–Shparlinski–Sombra](https://arxiv.org/abs/1702.01976) study orbit lengths on reduction modulo varying primes under preperiodicity hypotheses. [Bérczes–Ostafe–Shparlinski–Silverman](https://arxiv.org/abs/1811.04971) study multiplicative dependence modulo finitely generated groups. Neither gives a bound for starting integers lifting through all powers of a fixed denominator prime. The [Andrews seminar abstract](https://internal.math.oregonstate.edu/events-archive/integer-points-in-wandering-orbits-of-quadratic-polynomials) advertises potentially good reduction, not a theorem used here; the toys have repelling fixed points over the local algebraic closure (their fixed points reduce to simple roots and have multiplier of norm $p$), incompatible with potentially good reduction.

### Archived boundaries

* `updates/2026-12-19/main-r1-r3/INTERSECTION.md` §§1,3 already proves a **paper** Fourier saving, including the exponent reported as 0.26961. It supplies the reflected collision method, binary digit moment and interval transfer used below. Its accompanying Lean scope is narrower than the analytic application. Quoting only the earlier $X^{\log_{13}2}$ bound would misstate the baseline.
* `updates/2026-12-19/creative-D-shadows/proofs/Shadows.lean`, `odd_shadow`, constructs terminating approximants tracking finite data, including a square denominator multiplier. This obstructs finite-prefix nontermination certificates, not exclusions by a first failed digit. `updates/2026-12-20/creative-A-r2/POLYNOMIAL.md`, Theorems A–B, distinguishes fixed polynomial observables over $\mathbb C$ from integral systems requiring a progression certificate. `updates/2026-12-21/periodic-irrationality-and-cycles/proofs/Probe.lean` gives finite congruence covers, not a uniform failure time. I did not identify a separately named `polynomial-probe-obstruction` file in the authorized archive; §4 gives a direct obstruction for polynomial parametrizations rather than attributing an unverified statement.
* `updates/2026-12-20/core-transcendence/proofs/Global.lean`, `test_transcendental`, excludes algebraic real passing parameters for every word, not integer starting denominators. `updates/2026-12-21/atg-witt-jets-and-carries/` (`Reduction.lean`, `Moments.lean`, `Pade.lean`, README) provides a corrected two-jet criterion, a mean-order cancellation removing the half-second-derivative term but leaving the squared first derivative, and finite Padé relations. These are ordinary Taylor/carry calculations, not automatic vanishing of a Witt-vector energy. No uniform failure return follows.
* `updates/2026-12-22/global-prime-inventory-and-attacks/core-wall-postmortems.md` records the dyadic rather than integral Newton functional and the continued-fraction gap; the inventory, carried-fee and p317 README files concern constrained climbs or residence. None supplies the missing diagonal exclusion.

## 4. Main theoretical result

### 4.1 T-B1: automatic Fourier saving for polynomial inverse trees [PROVED]

**Theorem.** Let $f\in\mathbb Q[x]$, degree at least two, and at a prime $p$ write $f=G/q$, $G\in\mathbb Z_p[x]$, $q=p^e$, $e\ge1$. Suppose the roots of $\bar G$ **in** $\mathbb F_p$ are all simple, numbering $2\le s<p$. Put $\alpha=\log_q s$. There are constants $c,\epsilon>0$ depending on this local map such that for every real interval $I$ of length $X\ge2$ and $k\ge c\log X$,
$$
 \#(I_{\rm esc}(f)\cap I)\ \le N_k(I)\ \ll_f X^{\alpha-\epsilon}.
$$
In fact one need only require local integrality at $p$ through time $k$. No assumption on the roots outside the residue field, the size of the leading coefficient at other places, or the second jets is needed. The proof also works for $s=p<q$.

**Proof strategy and provenance.** The three-piece Fourier decomposition and the digit moment are adapted from the archived INTERSECTION argument. Its explicit separation calculation uses reflected branches or particular nonzero jets. The issue is whether *some* separating pattern is forced without inspecting the jets. We prove this for polynomial maps by ruling out an affine symmetry of an entire function; sparse independent choices between guarded words then suffice.

**Step 1: nonlinearity cannot disappear in a linearizing coordinate.** Denote the branches in §2.1 by $b_i$, composed outermost first. Fix $g=b_1$, a different branch $h=b_2$, the unique fixed point $\xi$ of $g$, and $\lambda=g'(\xi)$, $|\lambda|_p=q^{-1}$. In the following coefficient norm, convergence means uniform convergence of the coefficients in the restricted-series algebra over $\mathbb Q_p$. Write
$$
 H_n(x)=\lambda^{-n}(g^n(x)-\xi).
$$
These converge to an isometry $H$ with $H(\xi)=0$, $H'(\xi)=1$, $H(g(x))=\lambda H(x)$. Indeed $g(\xi+z)=\xi+\lambda z+qz^2R(z)$ with $R$ integral and zero modulo $p$ (use affine reduction after dividing by $q$). Hence $\|g^n-\xi\|\le q^{-n}$ and $\|H_{n+1}-H_n\|\le p^{-1}q^{-n}$. Thus $H$ reduces to $x-\xi$ and has an integral restricted inverse $L$ by contracting substitution. Composition and differentiation used here are continuous on these bounded series; the inverse is an isometry on the unit ball.

On that ball $L(\lambda z)=g(L(z))$, so $f(L(\lambda z))=L(z)$. **Polynomiality** makes $L$ entire: on $|z|_p\le q^n$ use $f^n(L(\lambda^n z))$. The formulas agree on nested disks, so their Taylor series at zero are one series of infinite radius. In particular $f(L(w))=L(w/\lambda)$ everywhere.

The analytic unit ratio
$$
 R_*(x)=\frac{(H\circ g)'(x)}{(H\circ h)'(x)}
$$
is nonconstant. Otherwise characteristic zero gives $H(h(x))=a+dH(x)$ with $d\ne0$ and $a\ne0$ (evaluate at $\xi$; branch images are disjoint). Substitute $x=L(z)$ on the unit disk and apply $f$ to $L(a+dz)=h(L(z))$. This gives $L(A+Bz)=L(z)$, $A=a/\lambda\ne0$, $B=d/\lambda\ne0$, on the disk, hence everywhere by the power series identity principle. Applying $f$ and rescaling gives $L(A/\lambda+Bz)=L(z)$ as well. Thus $A/\lambda-A\ne0$ is a period of $L$. Its multiples by $p^j$ tend to zero, contradicting $L'(0)=1$. This is not a transcendence assumption.

**Step 2: force a finite separating pattern.** The derivative $R_*'$ is not identically zero. It cannot vanish on the infinite compact branch attractor: distinct cylinders give infinitely many points and an accumulation point, and a nonzero restricted series has isolated zeros (expand about the accumulation point). Choose an attractor point with nonzero derivative. On a sufficiently small ball about it the divided difference of $R_*$ has fixed valuation $b\ge0$, by continuity on the diagonal. Choose a fixed inner word $T$ of length $t$ whose entire image lies in that ball.

For a word $J$ of length $j$ let $\Lambda_J=J'/q^j$. Here a prime on a function denotes differentiation; below we use $J_1,J_2$ for distinct histories. Every $J$ is constant plus $q^j$ times an integral affine-reduction isometry, by substitution or divided differences. Hence $\Lambda_J$ and its reciprocal have integral coefficients and constant unit reduction. Uniformly for **arbitrary** outer words $J_1,J_2$,
$$
 \frac{\Lambda_{J_1\circ g^D\circ g}(x)}
      {\Lambda_{J_2\circ g^D\circ h}(x)}
 =
 \frac{\Lambda_{J_1}(\xi)}{\Lambda_{J_2}(\xi)}
 \big(R_*(x)+o(1)\big),\qquad D\to\infty
$$
in coefficient norm. Indeed the outer factors at $g^D(g(x)),g^D(h(x))$ differ from their values at $\xi$ by norm at most $q^{-D}$. The inner ratio is $(H_D\circ g)'/(H_D\circ h)'$; divide both derivatives by $q$ before inversion, so the denominators are units of the series algebra. Divided differences do not increase coefficient norm, since $(x^j-y^j)/(x-y)$ has integral coefficients. Fix $D$ large enough for error norm strictly below $p^{-b}$. The same valuation conclusion holds for the reciprocal ratio.

Consequently if two words differ at the choice in
$$
  [\,g^D\,\,\boxed{g\ \text{or}\ h}\,\, T\,]
$$
and agree on the entire suffix of length $\ell$ after the box (including $T$), their normalized derivative ratio $R$ satisfies
$$
 v_p(R(y)-R(z))=b+e\ell+v_p(y-z)\qquad(y\ne z).                 \tag{1}
$$
Indeed the common suffix derivative cancels, and that suffix scales distances exactly by $q^{-\ell}$. Nothing is required of the histories before the displayed guard.

**Step 3: slope collisions despite rare guards.** At depth $n=3m+d$, $0\le d<3$, split independent uniform letters into $U,V,W$ of lengths $m+d,m,m$. For fixed $V$ let $\nu_V$ be the distribution modulo $q^m$ of
$$
 c(U,V)=\Lambda_U(V(0))\Lambda_V(0).
$$
We claim $\mathbb E_V\sum_c\nu_V(c)^2\ll\rho^m$ for some $\rho<1$.

Partition the last $\lfloor m/2\rfloor$ letters of $U$ into disjoint complete slots of length $D+1+t$ and leftover letters. Reveal whether each slot is one of the two displayed words, reveal all other letters, and leave the choice in each successful slot hidden. The squared norm of the original mixture is at most the average conditional squared norm by convexity. Two independent draws **within the same conditioning** agree with probability $2^{-J}$ if $J$ slots succeed. Averaged over the reveals this is
$(1-s^{-(D+1+t)})^{\lfloor\lfloor m/2\rfloor/(D+1+t)\rfloor}$,
since each slot succeeds with probability $2s^{-(D+1+t)}$. Otherwise the last differing slot satisfies (1) with $\ell\le m/2$. A collision means $R(V(0))\equiv1\bmod q^m$. Any two eligible $V(0)$ agree modulo $p^{em-b-e\ell}$ when the exponent is positive. Thus they share at least $\max(0,m-\ell-\lceil b/e\rceil)$ initial letters and the probability is $O_f(s^{-m/2})$. These two exponential bounds prove the claim. The conditioning is independent of $V$.

**Step 4: transfer to Fourier decay.** Let $e_Q(x)=\exp(2\pi i(x\bmod Q)/Q)$. Taylor expansion of $U$ gives
$$
 U(V(W(0)))\equiv U(V(0))+q^{2m+d}c(U,V)Y_V(W)\pmod {q^n},
 \qquad
 Y_V(W)=\frac{V(W(0))-V(0)}{q^m\Lambda_V(0)}.
$$
The discarded terms have a factor $q^{m+d}q^{2m}$. The law $\mu_V$ of $Y_V$ is a uniform $s$-ary base-$q$ tree of depth $m$; siblings differ by a unit in the next digit. For its normalized character average $\widehat\mu_V$ one has, for any positive integer $r$,
$$
 \sum_{a\bmod q^m}|\widehat\mu_V(a)|^{2r}
 \le B_r^m,\qquad B_r=1+(q-1)\theta^{2r},\quad \theta<1 .
$$
Indeed take the maximum absolute normalized character average over nonzero frequencies modulo $q$ and all $s$-digit sets with pairwise unit differences. This finite maximum $\theta$ is below one, even for imprimitive frequencies. By orthogonality the left side is $q^m$ times the probability that two sums of $r$ samples agree. Given all lower digits of the $2r$ samples, the carry is fixed and next choices are independent. Fourier inversion bounds that digit match by $B_r/q$. Iterate. This uses no randomness of the actual integer inputs.

Let $S_n(h)$ be the normalized depth-$n$ character sum. For $p\nmid h$, taking absolute values after the $W$ average, Jensen to power $r$, then Cauchy–Schwarz over $(V,c)$ gives
$$
 |S_n(h)|^{2r}
 \le\left(\mathbb E_V\sum_c\nu_V(c)|\widehat\mu_V(hc)|^r\right)^2
 \ll (\rho B_r)^m .
$$
Choose $r$ so large that $\rho B_r<1$. Hence $|S_n(h)|\ll q^{-\delta n}$ for some $0<\delta<\alpha$ (decrease it if necessary). For conductor $p^L$ with $L$ not divisible by $e$, the same estimate holds with $n$ replaced by $L/e$ up to a constant: truncate to $\lceil L/e\rceil$ digits, absorb $p^j$, $0\le j<e$, in the frequency, and in Cauchy–Schwarz the multiplicity of $c\mapsto p^j h c\bmod q^m$ costs at most $p^j$. The bounded small depths are harmless.

**Step 5: count beyond the integer scale.** For nonzero $|h|\le q^n/2$ the interval transform divided by $q^n$ is $O(1/|h|)$ by a geometric sum. Frequencies of valuation $j$ cost $O((n+1)p^{-j})$ together in this norm. Summing with the reduced-conductor bound (ratio $p^{\delta-1}<1$) gives
$$
 N_n(I)\ll s^n\big((X+1)q^{-n}+(n+1)q^{-\delta n}\big).
$$
Take $n=\lceil\log_q X/(1-\delta)\rceil$ and truncate any deeper test. The exponent before absorbing logarithms is
$\gamma=(\alpha-\delta)/(1-\delta)<\alpha$.
This proves T-B1. For a single denominator prime in the theorem, at fixed $k$ a positive proportion pass; a uniform saving for all $k$ would be false. $\square$

### 4.2 Explicit exponents and a two-digit improvement [PROVED]

Here $q=p$, there are two branches, and each level has a polynomial $P_s$ as above, with $P_s(b(y))=py$. For the toys use the numerator; at 13 use alternating block types 0 and 4. The following data are modulo $p$, with $\kappa=-P_s''/(P_s')^2$:

| type | roots | first derivatives | second derivatives | common $\kappa$ |
|---|---|---|---|---|
| $f_1$ | 2,3 | 4,1 | 2,2 | 3 |
| $f_2$ | 0,2 | 1,2 | 2,2 | 1 |
| 13,0 | 4,11 | 12,1 | 6,6 | 7 |
| 13,4 | 6,9 | 2,11 | 8,8 | 11 |

**Reflected slopes (archived mechanism).** Each pair is exchanged by reflection in the first quadratic, so derivatives are negatives. With $\lambda_b=b'/p=1/P_s'(b)$ the relative divided difference
$$
 \frac{\lambda_b(y)-\lambda_b(z)}{(y-z)\lambda_b(z)}
 \equiv p\kappa\pmod {p^2}
$$
follows by differencing $P_s'$ and using $(b(y)-b(z))/(y-z)\equiv p/P_s'(b(0))\bmod p^2$. This persists for the normalized derivative of a word ending in $b$: the outer normalized derivative is constant modulo $p$ in coefficient norm, and its argument contracts once. Condition on the first letter of $U$. At a last difference with common suffix length $\ell$, the reflected derivatives cancel up to sign. The two preceding words have the same final type, and their relative increments at the two reflected arguments subtract with opposite signs, giving $2p\kappa$ times the first argument difference up to a unit modulo the next digit. Thus (1) holds with $b=2,e=1$ in the valuation formula. The suffix agreement costs $O(2^{-\ell})$ and the middle collision costs $O(2^{-\max(0,m-\ell-2)})$; identical words cost $O(2^{-m})$. The collision bound is therefore $O((m+1)2^{-m})$.

**Refinement: keep two successive digits together.** Given lower digits in $Y_V$, consider two levels with first root difference $\Delta$, next difference $\Delta'$, and first forward derivative $D_0$ at one root. The four base-$p^2$ digits form a translate of
$$
 \{0,pd,a_0,a_0+pd\},\qquad
 p\nmid a_0d,\qquad a_0/d\equiv\pm\Delta D_0/\Delta'\pmod p .
$$
Indeed the normalized outer map after any fixed prefix is an isometry of constant unit slope modulo $p$; call that slope $u$. The first split is $u\Delta\bmod p$. Within the two children the next differences are $\pm pu\Delta'/D_0\bmod p^2$ by reflection. Exchange the order in one pair if necessary. This also applies after the isometry defining $Y_V$; offsets and carries need not be independent.

The conditional $2r$-moment sum for a single such four-point law is
$$
 B(p,r,a)=\sum_{j\bmod p^2}
 \big(\cos(\pi j/p)\cos(\pi a j/p^2)\big)^{2r}
 =\frac{p^2}{16^r}
 \sum_{\substack{|i|,|l|\le r\\ p\cdot i+a\cdot l\equiv0\ (p^2)}}
 {2r\choose r+i}{2r\choose r+l},
 \qquad a\equiv\Delta D_0/\Delta'\pmod p .
$$
Here the congruence reads $p\cdot i+a\cdot l\equiv0$. Scale the frequency by $d$ to get the cosine formula. Replacing $a$ by $a+kp$ permutes frequencies by a unit congruent to 1 modulo $p$; sign does not matter. The binomial formula is orthogonality. On each two-digit match apply Hölder over **all** frequencies to the $2r$ conditional transforms, so the probability is at most $B/p^2$ regardless of offsets. This gives $O(B^{m/2})$ in place of $B_r^m$. At 13 align pairs to start at phase 0, ignoring at most one digit at either end at bounded cost; $a=7\cdot12/3=2\bmod13$.

Combining with the reflected collision estimate yields
$$
 |S_n(h)|\ll(n+1)^{1/(2r)}p^{-\delta n},\qquad
 \delta=\frac{\log(4/B)}{12r\log p},\qquad
 N_n(I)\ll X^\gamma(1+\log X)^2
$$
at the depth in Step 5 (primitive $h$ in the Fourier formula). For the unit tree, $n$ counts four-row blocks, not complete returns; the bound applies to the necessary unit tests through those blocks. At a terminal division one may leave its output unrestricted, giving a cover.

| tree | $(p,r,a)$ | $B$ | $\delta$ approximately | $\gamma$ approximately |
|---|---|---|---:|---:|
| $f_1$ | 5,5,4 | $25175/16384$ | .0099076844 | .4249794358 |
| $f_2$ | 3,1,1 | $9/4$ | .0436432512 | .6140872672 |
| unit 13 | 13,33,2 | $562385637059379684769356452933629117185/2^{128}$ | .0008702028 | .2696025605 |

The verifier checks by rational log enclosures that the three exponents in §1 are strictly larger than $\gamma$, so they absorb the logarithms. It also compares $B$ exactly to the square of the one-digit moment $p4^{-r}\sum_{p\mid i}\binom{2r}{r+i}$: equality at 3, strict improvement at 5 and 13. The archived 13 calculation at $r=33$ gives $\gamma\simeq0.2696033354$ before rounding. The new 13 bound here is for the specified pure word, **not** a new proof through an arbitrary ceiling.

### 4.3 Counterexample search: an obstruction [PROVED]

Suppose $g,h\in\mathbb Q[x]$ map integers to integers, $g$ nonconstant, and $f\circ g=g\circ h$. Then $g(\mathbb Z)\subset K_p$ at every prime, and closedness and density give $g(\mathbb Z_p)\subset K_p$. At an integer with $g'\ne0$, a sufficiently small ball maps onto a ball: after translation and shrinking, divide by the linear scale so all higher terms are strictly smaller, then invert by contraction. Thus every $K_p$ has positive measure. The same argument works for a parametrization on an invariant progression or a dense subset of a ball with a nonconstant analytic extension. In particular a single sequence $g(a^n)$ with all those starts surviving cannot work at a bad prime where $a$ is an integer unit of infinite order: a power $a^m$ is $1\bmod p$ (modulo 4 at 2), and the binomial expansion gives $v_p((a^m)^{p^j}-1)=v_p(a^m-1)+j$. Its nonnegative powers consequently fill the corresponding principal-unit subgroup densely by counting residues. This argument does not treat arbitrary sparse parametrizations.

Zero Haar mass alone is not a diagonal argument: one can choose a full two-child residue tree at $p>2$ containing the ordinary integers $0,p^j$ for every $j\ge0$ by allowing digits 0 and 1. That is a set-theoretic example, not a polynomial escape construction. T-B1 uses more than the mass or dimension, and a sparse forward orbit is still compatible with its bound.

## 5. Exact computational audit [EXACT COMPUTATION]

From the lab root run `python3 -B theory-exploration/track-B/verify_track_b.py`. Standard-library Python, assertions enabled, no network, temporary files or archived code imports. The script prints its elapsed time; the full run here took under one second. All classifications use integers or rational arithmetic. Floating-point values are display aids only. No computation purports to verify an infinite analytic estimate.

### 5.1 Integer windows

Take $X=100000$, both endpoints included. $L$ is the least integer with $p^L>2X$. “Local” means the number of representatives of that one prime's depth-$L$ tree in the box. The next two columns impose the **whole** denominator at the indicated depth. The scale is $X^\alpha$ rounded, not a predicted mean or an upper bound with constant one. The last column lists all starts surviving forever, **not** just escapes.

| map, prime | $L$ | tree size | local | $N_L$ | $N_{L+2}$ | scale | all integral forever |
|---|---:|---:|---:|---:|---:|---:|---|
| $f_1$, 5 | 8 | 256 | 124 | 124 | 20 | 142.36 | none |
| $f_2$, 3 | 12 | 4096 | 1544 | 1544 | 688 | 1427.74 | −3, −1, 0, 2 |
| $C$, 5 | 8 | 6561 | 3409 | 3409 | 1185 | 2588.40 | −1, 0, 1 |
| $D$, 7 | 7 | 128 | 34 | 34 | 4 | 60.40 | 0, 1 |
| $J$, 5 | 8 | 256 | 124 | 10 | 4 | 142.36 | −15, −1, 0, 14 |
| $J$, 3 | 12 | 4096 | 1526 | 4 | 4 | 1427.74 | same |
| $H$, 3 | 12 | 4096 | 1544 | 1544 | 674 | 1427.74 | −6, −2, 0, 1, 3, 7 |

The local tree is obtained by extending **every** digit; each step loses one power of the tested prime and inverts the other factor. Every global survivor through $L$ must occur in the centered representative list. For these inputs the verifier starts with $M^{64}$ and reduces the modulus by $M$ after each exact division. Every residual set at depth 64 is checked for **forward closure by direct evaluation**, hence finite and nonescaping. For example $-2,3$ both map to 1 for $H$; overlooking them would be an incorrect small-orbit classification. The longest finite successes in the box for $f_1,f_2,C,D,J,H$ respectively were 14, 29, 24, 9, 8, 32 steps. Examples attaining them are $-65397,-26641,-70001,-66878,-93736,-94527$. The $J$ maximum uses the 5-tree, since 8 is below the 3-tree cutoff. For $T$ all $2^{10}$ classes pass ten steps, and the elementary classification gives **199995** escapes in the box.

### 5.2 Actual return map

The following local counts use $k$ four-row blocks and modulus $13^k$. The unit projection imposes the current terminal predivision unit, leaving the last output free. The raw column includes balls already trapped. There are $2^k$ continuing cylinders and $4(13^k-2^k)/11$ trapped classes, since each continuing cylinder has four trapped children.

| $k$ | raw classes | unit classes | unit representatives in box |
|---:|---:|---:|---:|
| 1 | 6 | 2 | 30770 |
| 2 | 64 | 4 | 4734 |
| 3 | 804 | 8 | 728 |
| 4 | 10396 | 16 | 112 |
| 5 | 135036 | 32 | 18 |
| 6 | 1755244 | 64 | 0 |
| 7 | 22817724 | 128 | 0 |

The 13-adic scale is $X^{\log_{13}2}\simeq22.45$; its depth-5 count is 18. Independent unit lifting gives 1024 regular classes after seven 11-blocks modulo $11^7$, and 256 after eight dyadic pairs modulo $2^{24}$ including the first four fixed bits.

For the global raw check the script starts each prime with $12v_p(\prod A_i)+8$ digits, divides out only the prime part of each row denominator, and inverts its unit part. A phase-zero return divisible by $128,11,13$ at the corresponding prime certifies all future local steps there: these are exactly the prime powers in $8\cdot2288$, so the invariant lattice argument applies locally. Different primes may enter at different times. A failed row rules out the whole return by the negative-valuation rule. The script rejects any unresolved residual case rather than assuming safety.

| successful complete returns before failure | raw starts | starts under simultaneous unit tests |
|---|---:|---:|
| 0 | 199161 | 200000 |
| 1 | 414 | 1 |
| 2 | 2 | 0 |
| all future returns certified | 424 | 0 |

The sole simultaneous one-return unit start is **−94499**, not a positive greedy denominator. All raw survivors entered all three traps by return two. Of those, $-11,0$ hit zero; the remaining **422** escape, 211 positive and 211 negative. The symmetry $F(-11-x)=F(x)$ is a useful check, though the box itself is not symmetric around $-11/2$.

**Interpretation [PROVED] / [OPEN].** The mismatch is observable: for example the 13-tree doubles from 32 to 64 classes while its ordinary count falls from 18 to zero. For $f_2$ the box still has a nonperiodic prefix lasting 29 steps. The finite data alone neither show an asymptotic exponent nor distinguish random carries from a deterministic obstruction. The analytical gain in §4 comes from scale-dependent slopes and conditional digit matches with the carries retained; it does not exclude a single exceptional integer.

## 6. Implications for Odd Greedy and Barrier O2

**[PROVED]** A fixed uncancelled periodic word supplies a rational polynomial on denominators. With fixed cancellations $g_i$ the corresponding row is $b(b+g_iA_{i+1})/(A_i g_i)$; the prescribed parity, choice and exact reduction tests remain part of the question. They cannot be discarded on passing to a whole-period map. For the classified ceiling-16 through ceiling-33 infinite tail, after a shift the eight-cycle is forced. Section 4.2 bounds possible starting denominators at its specified phase, and §2 shows exactly why solving the raw formal problem in the positive direction does not help. A single exceptional legal escape would still matter: its forward points in a growing box need only number on the order of $\log\log X$.

**[OPEN]** The ceiling-42 archive separates five periodic words from the high-symbol branch. The 13 calculation here is not asserted for all five; a different word needs its own local domains and expansion analysis. Bounded numerators without a classification are not by themselves a proof of eventual periodicity. Even eliminating every known periodic word would not exclude unbounded or nonperiodic paths. In particular, **Barrier O2** requires control of varying symbols and cancellations, not just the dynamics of one fixed polynomial. No exclusion of that branch, universal cutoff, or solution of the conjecture is claimed.
