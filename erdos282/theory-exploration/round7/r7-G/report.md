<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# R7-G · Arithmetic-progression greedy dynamics: returns, local precision and a seven-row family

[PROVED — PAPER] **Main construction (L1–L5, positive direction).** For $A(5,7)$ every
$$
              x=\frac1{9620+23310t},\qquad t=0,1,2,\ldots
$$
has an infinite distinct-unused greedy expansion. The reduced heads are $(1,3,1,1,1,3,7)$, the fees $(1,5,2,1,2,1,37)$. This is a single degree-128 polynomial return, not a long finite prefix. Section 6 gives a small residue proof. Independently, Pauzner's entire family works for $A(1,6)$ as well as $A(1,3)$.

[PROVED — PAPER] **Main distinction (L2–L3).** Pauzner's six-step return interchanges two 5-adic balls. One branch **loses** a digit. The guaranteed two-return balance is zero there. Zero is a critical input, not a fixed point. An exact local criterion needs the positions and widths of the balls as well as derivative orders. Section 3 gives necessary and sufficient tests, distinguishing coefficientwise from pointwise precision.

[OPEN] No universal decision for other pairs is inferred. In particular no isolated infinite odd input is found or ruled out in general.

**Reading key.** The seven labels are [LEAN VERIFIED], [PROVED — PAPER], [PROOF CANDIDATE], [EXACT COMPUTATION], [CONDITIONAL], [CONJECTURE], [OPEN]. A label governs the attached proof and displays until changed. No new Lean verification is claimed. Levels below are scopes, not a chain of interchangeable negations. Tables inherit the indicated scope; unlisted levels carry no conclusion.

- **L1**: one specified periodic gap word, or a stated list of words.
- **L2**: finite certificates, with the class specified (polynomial over the integers, finite phase, or switching by tests). A polynomial with rational coefficients alone need not be a congruence certificate.
- **L3**: open families, distinguishing a ball of surviving starts, a clopen trapping set, and a single self-return ball.
- **L4**: actual ordinary integer starts, including a possible isolated or locally thin path. Exhibiting a whole progression proves existence, not isolation.
- **L5**: universal termination for the specified pair under the input hypotheses. One L4 witness refutes it. Excluding open starts for one word does not even exclude all L4 starts for that word.

## 1. Source audit and the replay lemma

[EXACT COMPUTATION] **Source inspection, L5 statement.** Read [PR 7716](https://github.com/google-deepmind/formal-conjectures/pull/7716) via `gh pr view`, full `gh pr diff` and the reviews API, plus line comments, metadata and [the complete head file](https://github.com/google-deepmind/formal-conjectures/blob/9f462120f7a12b6ebd0286a53bdbde1d7b4e3781/FormalConjectures/ErdosProblems/282.lean). At inspection: open, one file, +120/−3, head `9f462120f7a12b6ebd0286a53bdbde1d7b4e3781`. The [first approval](https://github.com/google-deepmind/formal-conjectures/pull/7716#pullrequestreview-5736832061) was source comparison of the earlier linked version, not an independent rebuild. The [second](https://github.com/google-deepmind/formal-conjectures/pull/7716#pullrequestreview-5945084100) addressed the inline proof, freshness and indexing. No inline review comments were returned. The author's build and axiom report is not a build by this track.

[PROVED — PAPER] **Quantifiers (L5).** The PR negates the whole universal assertion, not each instance. For rational $0<x<1$, $b=x.\mathrm{den}$, naturals $a,d$ with $d>1$, the hypothesis is
$$
 \gcd\left(b/\gcd(b,\gcd(a,d)),\ d/\gcd(a,d)\right)=1.
$$
No restriction to unit $a$ in that statement. In this report $1\le a<d$ and $(a,d)=1$, hence exactly $(b,d)=1$. The conclusion inside the negation is eventual equality of the remainder to zero at infinity. At positive remainder take the least remaining natural $n\ge1/x$ in the residue class and remove it. Index zero already subtracts once; nonpositive input returns zero. In `pos_at_six_mul` the base case proves positivity **after one subtraction**, then six recursive rewrites reduce index $6(K+1)$ to $6K$ at a new start. A threshold $T$ for eventual zero contradicts positivity at index $6T$. The odd and square questions are separate statements.

[PROVED — PAPER] **Replay lemma (L1, L2 → L3–L5 when parametrized).** Use $m/b$ reduced, $Y=b/m$, label $N$, raw gap $r=mN-b$, gap $s=r/m$, cancellation fee $g=(r,bN)$, next head $m'=r/g$. For a fresh positive row:
$$
 0<r<dm,\quad (r,m)=1,\quad
 N=(b+r)/m\equiv a\pmod d,\quad
 b'=f(b)=\frac{b(b+r)}{mg},\qquad
 Y'=Y+Y^2/s .
$$
Indeed $N-d<Y<N$ is exactly the nonterminal greedy cell. Subtraction gives $r/(bN)$; multiplying by $m$ modulo $r$ gives $g=(r,b^2)$. As $b,N$ are units modulo $d$, so are $g,b'$. Conversely the displayed update with $r=gm'$, integral $b'$, and $(b',m')=1$ forces the full gcd, not just divisibility. A gap in lowest terms recovers $m,r$ and the next gap recovers $g$. The label condition for the next row is
$$
 (N'-s')s=N(N-s),\qquad N'=N^2/s-N+s'. \tag{1}
$$
For $Y>d$ we have $Y'=NY/s>N$ and $Y'>Y^2/d$. Thus the previous and all earlier choices are ineligible. This proves minimum, positivity, freshness and convergence of the remainders to zero for an infinite certificate. A polynomial phase with $N=a+dV(T)$, $V\in\mathbb Z[T]$, uses (1) with the next label composed with the integer parameter update. This is precisely the proof pattern of `OddCertificate.replay` and `refute_of_polynomials` with the spacing, label and input tests changed.

[PROVED — PAPER] **Tail scope (L1, L4).** In any infinite run the labels increase: lower unused labels were already below the old threshold. An eventual string of consecutive progression labels would have divergent reciprocal sum. At arbitrarily large skipped jumps $N-d$ was unused, so the cell is fresh and eventually $Y>d$. All subsequent rows are fresh. Assertions about termination at head one below concern this fresh regime ($Y > d$) or step zero on an initial full set $A_0$ (an early non-head-one start on $A_0$, such as $19/20$ in $A(2,3)$, can transiently visit blocked non-fresh head-one states $1/4$ and $1/8$ before reaching the fresh regime). For example $2/3$ in the odd problem first uses 3, so its new head-one denominator 3 is temporarily blocked.

## 2. Reconstructing the positive benchmark

[PROVED — PAPER] **Pauzner certificate (L1–L5 for $(1,3)$ and $(1,6)$).** Put
$$
 u=c^2(36c^2+1),\quad Q=u(9u+1),\quad V=Q/10,\quad
 U=V(40V+1),\quad k=U(45U+2),\quad F(c)=(36k^2+5k+1)/7 .
$$
These are respectively `u2,q3,v3,u4,k5,c'`. Take $c>0$, $c=6\bmod7$, and $c=0\bmod5$ or $18\bmod25$. In the following table $b_i=3m_iq_i-1$, $N_i=3q_i+1$, $D_i=m_i g_i$. The last column is the simplified value of $(b_iN_i/g_i+1)/(3m_{i+1})$.

| L1–L2 row $i$ | $m_i$ | $q_i$ | $r_i$ | $g_i$ | $D_i$ | $s_i$ | $q_{i+1}$ |
|---:|---:|---|---:|---:|---:|---|---|
|0|1|$2c$|2|1|1|2|$6c^2$|
|1|2|$6c^2$|3|1|2|$3/2$|$2u$|
|2|3|$2u$|4|1|3|$4/3$|$Q$|
|3|4|$10V$|5|1|4|$5/4$|$6U$|
|4|5|$6U$|6|1|5|$6/5$|$2k$|
|5|6|$2k$|7|7|42|$7/6$|$2F$|

For the first five rows expand to $(3m q^2+(m-1)q)/(m+1)$; for the last obtain $(54q^2+15q+6)/21$. Hence in all six cases
$$
 (m+1)(3m'q'-1)=m'(3mq-1)(3q+1).
$$
This is `greedy_step`'s rational equality and implies (1) with wrap gap 2. Every denominator is $-1\bmod m$, hence already reduced. All $q_i$ are even since $Q\equiv u(u+1)\equiv0\bmod2$ and the only potentially nonintegral parameters are handled below. Thus **all** $N_i=1\bmod6$, $b_i=-1\bmod6$. In particular the labels are odd, not merely $1\bmod3$. The PR's prior candidate $3q-2$ lies strictly below $3q-1/m$; the chosen $3q+1$ lies above. The first possible $c$ is 20 (the other branch starts at 118), so $Y_0=6c-1>6$. By §1 the next threshold exceeds the label, giving $q'>q$ and preserving `ValidSet`, which retains every class member above $3q$. For spacing six the previous candidate is still smaller. For spacing two the first choice instead is $6c-1$ itself.

[PROVED — PAPER] **Return and coefficient charts (L2–L3).** At 7 the tuple $(u,Q,V,U,k)$ reduces to $(2,3,1,6,1)$. With $k=1+7t$,
$$
                 F=6+7(36t^2+11t).
$$
At 5 write $A=5\mathbb Z_5,\ B=18+25\mathbb Z_5$. On $A$, $Q=0\bmod25$, $V,U,k=0\bmod5$, so $7F=1\bmod25$ and $F\in B$. On $B$, $Q=10\bmod25$, $(V,U,k)=(1,1,2)\bmod5$, giving $F\in A$. In particular $10\mid Q$. The initial integer classes are $20\bmod35$ and $118\bmod175$. The first includes $1/119$, with first label 121 and remainder $2/14399$.

To implement the archive's **coefficientwise** condition split by parity. Write $c=C+HT$; use the six displayed labels, identity updates until row 5, then $(F(C+HT)-R)/K$. The four charts $(C,H)\to(R,K)$ are
$$
 (20,70)\leftrightarrow(293,350),\qquad
 (55,70)\leftrightarrow(118,350). \tag{2}
$$
All modular calculations above hold in the local polynomial rings on these charts (at 2 the parity of $c$ is fixed). Indeed $u\equiv c^2\bmod4$, $Q\equiv2c^2\bmod4$, $V\equiv U\equiv k\equiv c\bmod2$ on a fixed parity chart, so $F\equiv1+c\bmod2$. Thus $q_i/2$ and the updates have integer coefficients by intersection over primes. This gives the exact six-row **switching** machine, or after two laps a single 12-row progression certificate with first label $6C+1$ and modulus $6H$. No single 5-adic ball contained in $A\cup B$ returns to itself after one lap: it must lie on one side. The distinction between integer-valued and integral coefficients matters already for $Q/10$ before splitting at two.

[PROVED — PAPER] **Scope of subsumption (L1–L3).** The rational update and finite certificate of `DISCOVERY.md` §§1–2 and `POLYNOMIAL.md` (3) subsume this example after the indicated generalization. The odd Lean theorem literally does not: $s_0=2$ fails its strict endpoint, and the odd search forbids head one. Periodic rational generation uses phase selectors and (1); (2) supplies the stronger integral realization without invoking any necessity theorem. The archive's hidden-state and sampled-stride arguments use height separation, finite prime support and uniform dilations, not a converse from a surviving critical input. For the growth comparison the bound is now $m_{i+1}<dm_i$, $Y_{i+1}/d>(Y_i/d)^2$ and $\prod_{i<n}s_i=m_n\prod_{i<n}g_i/m_0$ as before. Parity-specific conclusions cannot simply be transferred. What distinguishes the positive construction mathematically is the head-one restart, an exact fee at the last row, and **different** local regeneration phases. Neither the PR nor its reviews establish a particular search algorithm used to find it.

## 3. Local Precision Regeneration Budget Theorem

[PROVED — PAPER] **L1 fixed word; exact criteria for L2 and L3 separately.** Fix a cyclic list $(m_i,r_i,g_i)$ of length $l$ satisfying the positive size, coprimality and successor conditions of §1, including $(g_i,d)=1$. Put $S=\{p:p\mid d\prod D_i\}$. For each $p\in S$, write $v=v_p$, $v(0)=+\infty$, $e_i=v(D_i)$, $\lambda_i=v(m_i d)$. The test at row $i$ is
$$
 U_i:\quad z\in\mathbb Z_p,\quad z\equiv m_i a-r_i\pmod {p^{\lambda_i}},
 \qquad \lambda_i>0\ \Longrightarrow\ z\in\mathbb Z_p^\times .
$$
This includes the **extra** $v(d)$ digits for the chosen label. The next test ensures full reduction by §1. At other primes all maps preserve integrality and there is no test.

Take a putative source disk $z+p^h\mathbb Z_p$, $h\ge0$, and propagate polynomials
$$
 P_0=z+p^h T,\quad P_{i+1}=f_i(P_i),\quad z_i=P_i(0),\quad
 w_i=v(2z_i+r_i),\quad h_0=h.
$$
Use the following **two** precision accounts:
$$
 \begin{aligned}
 h_{i+1}&=h_i+\min(w_i,h_i)-e_i,\\
 R_i(T)&=p^{-h_i}(P_i(T)-z_i),\\
 \kappa_i&=\min_{1\le j\le 2^i}v(\Delta^j R_i(0)),\qquad H_i=h_i+\kappa_i ,
 \end{aligned} \tag{3}
$$
where $\Delta P(T)=P(T+1)-P(T)$. Depth can temporarily be negative in this calculation. Do not restart (3) from a rounded enclosing ball at an intermediate phase.

**Single return test.** For a return length $n$ a multiple of $l$, a disk with $z\in\mathbb Z_p$ maps legally into a specified disk $y+p^k\mathbb Z_p$ if and only if
$$
 \begin{array}{ll}
 z_i\in U_i,\quad H_i\ge\lambda_i & (0\le i<n),\\
 v(z_n-y)\ge k,\quad
 \displaystyle h+\sum_{i<n}(\min(w_i,h_i)-e_i)+\kappa_n\ge k.&
 \end{array} \tag{4}
$$
Assume target disks are themselves tested sources, or test the terminal row separately. A self-return takes $(y,k)=(z,h)$. For **coefficientwise** disk tests and returns the exact same criterion uses $h_i$ instead of $H_i$ and omits $\kappa_n$. In that case a cyclic list of such arrows needs nonnegative total capped budget, and the individual inequalities and center matches are sufficient as well as necessary. The uncapped derivative order is $\sum(w_i-e_i)$ by the chain rule. It is not the finite-depth budget.

**Proof.** The nonconstant part at the next row is
$$
 \frac{p^{h_i}R_i}{D_i}\left(2z_i+r_i+p^{h_i}R_i\right).
$$
The minimum coefficient valuation of a product is additive: divide out the minima and reduce in the domain $\mathbb F_p[T]$. Since $R_i(0)=0$ and $R_i$ has some unit coefficient, the second factor has minimum exactly $\min(w_i,h_i)$ even at equality. Induction proves the first line of (3) is exact for coefficients. For values, Newton expansion in $\binom{T}{j}$ has coefficients $\Delta^j R_i(0)$ by triangular finite differences. The binomials are integral on nonnegative integers and hence on $\mathbb Z_p$ by continuity. Conversely the differences are integral combinations of values at $0,\ldots,j$. Therefore $H_i$ is exactly the minimum valuation of the variation about $z_i$ on the whole disk. This proves (4), including the unit condition since a positive $\lambda_i$ fixes the first digit. For instance $(T^2-T)/2$ is integral-valued at 2 while its coefficients are not. Dropping the correction for pointwise tests is not a general necessity proof.

**Precise quantifiers.**

1. **L3, one progression returning after a power.** Existence is equivalent to having a self-arrow (4) at each $p\in S$ for some positive multiple $n_p$ of $l$. Take a common multiple and use CRT on the centers; choose the integer representative above $dm_0$. Every such large lift works, and the denominator after the common return is in the same class. Conversely project a returning progression to each place, using density of its large lifts and continuity. The prefix tests include $b_i\in\mathbb Z_p$; since all iterates at a rational start are rational, simultaneous integrality at all primes means ordinary integrality. Extra modulus primes can be discarded. This also proves the coefficientwise version for progression certificates: rescaling by the CRT modulus differs locally by a unit, translating to the chosen representative by an integral shift. For first-label progressions convert by $b=m_0N-r_0$; $\lambda_0$ ensures the permitted spacing.
2. **L3, a clopen invariant union, including switches.** At each prime allow finitely many source balls, a common positive multiple of $l$ as return length there, and a finite partition of each source into smaller disks, each with an arrow (4) to one of the original balls. This is necessary and sufficient: sufficiency is iteration; for necessity cover a compact open trap by finitely many disjoint balls and refine by the inverse images of the target balls, again compact open relative to the source. Compact open subsets of $\mathbb Z_p$ are finite unions of residue balls by compactness. For a correlated global clopen trap, its projections are compact open and invariant because the word is fixed. Products of local traps suffice in the other direction. When refinement is needed, a depth increase from **reading** a new digit is not a derivative gain. For unrefined pointwise arrows, summing (4) on a cycle gives nonnegative budget with the endpoint corrections. Arbitrary data-dependent changes of the word are not covered by this product assertion.
3. **L3, just a ball of forever-valid starts.** The exact test is one fixed $(z,h)$ per place with all the prefix inequalities in (4) for every $i$; no center return is required. This is an infinite criterion, not an algorithm promised to halt. The same CRT and density argument proves both directions. A shrinking sequence of successful input disks does not qualify. No equivalence of arbitrary open survival to a finite coefficient certificate is assumed.

**Expansion and attraction (L2–L3).** On a depth $h>w$ ball the row maps *onto* a ball of depth $h+w-e$: after normalization the linear coefficient is a unit and the quadratic coefficient a multiple of $p$. The secant is a unit for every pair, giving permutations at each finite depth. A strict coefficient gain on a self-arrow gives a strict contraction of the normalized map (all nonconstant coefficients divisible by $p$); equality guarantees nonexpansion, not necessarily an isometry. For a pointwise arrow use the actual polynomial or secants, not just its range. At an exact periodic center, positive derivative order gives attraction on a sufficiently small disk, zero gives local isometry, negative gives local expansion, by domination of the first nonzero Taylor terms. Critical centers are included by infinite order. On general branches (3) caps a near-critical gain by the available precision; pointwise corrections need not survive substitution as independent increments.

**Uniform escape corollary (L1 → exclusion only at L2–L3).** At odd $p$, `Critical.lean` tests only integrality and the unit when $p\mid m$, not all of $U_i$. Its `of_steps` uses exactly $b+r=mN,\ gb'=bN$. Set $J_n=\sum_{i<n}(w_i-e_i)$; the archive's drift is $-J_n$ and score $w_i-J_i$. If every phase critical point $-r_i/2$ fails that weaker test by time $H$, no surviving ball exists. Indeed a surviving ball cannot contain a critical point, hence $w<h$ everywhere on it, and its exact full image is another surviving ball. To see why its depths must eventually become negative, put $E=\max e_i$. An order $w_i>HE$ would keep the critical orbit strictly close through time $H$ by losing at most $E$ per step, impossible. If the score at $i$ dominates through $i+H+1$, the critical orbit's difference valuation at $j\ge i$ through $i+H$ is at least $J_j+w_i-J_i\ge w_j$ by the secant formula. The next score bound also makes it at least $e_j-w_j$; when $p\mid m_j$, $w_j=0$ by the label and unit tests, so it is strictly positive. This contradicts failure. Thus the score increases within each adaptive horizon $H+1$. Its maximum up to $n$ is at least $\lfloor n/(H+1)\rfloor$ and within the final $H+1$ positions. Bounded $w$ gives $J_n\le (H+1)HE-\lfloor n/(H+1)\rfloor$. The whole-ball depths $h+J_n$ cannot stay nonnegative.

This is the local-field argument behind `spectral/REPORT.md` §4, not an invocation of a Lean theorem about Haar measure. Its §1 relative precision uses additional digit reads, and §3's positive-measure/empty-interior alternative involves a recurrent rational critical point. Neither is a license to treat dependent integer iterates as independent draws. Conversely, passing a critical test is not sufficient for a trap; (4) checks actual images.

## 4. Exact local ledger for Pauzner

[PROVED — PAPER] **L1–L3.** The six derivative numerators $2b_i+r_i$ and product divisor are
$$
 (12c,\ 72c^2+1,\ 2(18u+1),\ 3(80V+1),\ 4(45U+1),\ 72k+5),\qquad
 \prod D_i=5040.
$$
Thus their product divided by 5040 is $F'(c)$, also obtained by differentiating $u,Q,V,U,k,F$ in order; the factors 6 from the input and output changes of coordinate cancel. The following table uses the untruncated derivative at the actual center and, separately, the coefficient depths from (3) in **$b$** on (2).

| L1–L3 place | row costs $e_0,\ldots,e_5$ | $v_p(F')$ | guaranteed coefficient depths including output |
|---|---|---|---|
|2|0,1,0,2,0,1|$1+v_2(c)+v_2(45U+1)$|2,4,3,4,2,4,3|
|3|0,0,1,0,0,1|$v_3(c)+v_3(80V+1)$|1,2,2,1,2,2,1|
|5, $A$|0,0,0,0,1,0|$v_5(c)$|1,2,2,2,2,1,2|
|5, $B$|0,0,0,0,1,0|$-1$|2,2,2,2,2,1,1|
|7|0,0,0,0,0,1|$v_7(11+72t)$|1,1,1,1,1,1,1|

At each arrow the depth is restarted at the target chart's required precision, not presumed to retain every excess digit. Outside this list $D_i$ are units and integral inputs suffer no loss; there is no hidden prime from clearing the parameter.

**At 5.** For $c\in A$, $j=v_5(c)\ge1$ finite, $v_5(u)=v_5(Q)=2j$, $v_5(V)=v_5(U)=v_5(k)=2j-1$. Also $v_5(72k+5)=1$: for $j=1$, $k/5\equiv(c/5)^2\bmod5$ and $2(c/5)^2+1$ is nonzero, and for larger $j$ the 5 dominates. The six $w$ are $(j,0,0,0,0,1)$. For $c\in B$, $u=10\bmod25$ (equivalently $Q=10\bmod25$ since $5\mid u$), so the orders of $u,Q$ are one and $V,U,k$ are units; all six $w$ vanish. The transition $B\to A$ is onto and expanding by 5. In normalized coordinates, direct expansion gives
$$
 \frac{F(5X)-18}{25}\equiv3(X^2+X^4),\qquad
 \frac{F(18+25X)}5\equiv1+3X\pmod5 .
$$
The second is affine with unit slope modulo 5, proving the onto assertion. The first uses $k\equiv5X^2\bmod25$ and $7\cdot18=126$. Thus $F^2(5X)/5\equiv1+4(X^2+X^4)$, taking residues $0,\pm2$ to 1 and $\pm1$ to 4; 4 stays 4 and has unit derivative. In particular there is no claim of uniform strict attraction. $F(0)=1/7$, $F'(0)=0$; zero is a quadratic critical point, **not** a superattracting fixed point. Even $F^2(0)/5$ is a unit. A requirement of nonnegative gain on every six-row branch would incorrectly reject the benchmark.

**At 7.** Writing $c=6+7X$, expansion gives $(k-1)/7\equiv4+X\bmod7$. The first five derivative numerators are units and $72k+5=7(11+72t)$. The forced digit exactly pays for $1/7$ at generic inputs, with extra gain when $t=5\bmod7$. The normalized return reduces to $X^2+5X+4$; the critical residue 1 goes to $3,0,4,5,5,\ldots$. In the $b$ variable every row stays in $7\mathbb Z_7$, with the last row dividing a product of two multiples of 7 by 42. The cancellation does not require the real orbit to hit a critical point.

**At 2 and 3.** At 2 only rows 0,2,4 contribute orders $2+v_2(c),1,2+v_2(45U+1)$ respectively. Parity flips by (2); the displayed derivative gain is at least two because odd $c$ gives odd $U$. At 3 only rows 0 and 3 contribute $1+v_3(c)$ and $1+v_3(80V+1)$. Here $V\equiv c^2\bmod3$, so the gain is at least one; $F$ takes residue 0 to 1 and both units to 0. Both places have strict local contraction on sufficiently small disks over two laps, not necessarily the same behavior on the coarsest ball. These calculations are separate from the odd-prime capture lemma.

[PROVED — PAPER] **The archive critical test (L1–L3).** Entry is the first failed local time, starting with time zero at the indicated row, for `OddCapture.Legal`. A dash means legal forever, not a timeout.

| L1–L3 prime / phase |0|1|2|3|4|5|
|---|---|---|---|---|---|---|
|5|–|–|3|1|1|–|
|7|6|5|4|3|2|–|
|3|–|1|1|–|1|1|

Start with $z=-r_i/2$ and iterate $z\gets z(z+r_j)/D_j$. At 5 the three surviving starts arrive at phase zero after completing the current lap at $b=7,14,7\bmod25$, respectively, i.e. in $B,A,B$ under $c=(b+1)/6$. At 7 phase 5 starts at $-7/2$ and arrives at $-7/24=14\bmod49$. At 3 phases 0 and 3 reach $b=2\bmod3$. Their suffixes pass the weak tests by substitution; thereafter use the proved traps. For the failures the finite recurrence is checked below. Thus the generalized prime-by-prime rejection filter does **not** reject. At 2 the odd-prime lemma does not apply, but the phase-zero critical input $b=-1$ is itself in the dyadic chart $3\bmod4$. The literal odd word enumerator would not admit this input alphabet in the first place.

## 5. Negative control: odd index 5

[PROVED — PAPER] **L1 word, exclusions at L2–L3 only.** With rows $(26,43,1),(43,78,3)$ use
$$
 u=(b+43)/26,\quad y=bu,\quad v=(y+78)/43,\quad
 T(b)=yv/3,\qquad
 v=\frac{26}{43}(u^2+3)-u,\quad u'=\frac{43}{78}(v^2+3)-v .
$$
Only here $v$ denotes a label. The derivative is $(2b+43)(2y+78)/(26\cdot129)$. For indefinitely returning branches:

| L1–L3 prime | legal condition at turn start | costs $(e_0,e_1)$ | $(w_0,w_1)$ | net gain |
|---|---|---|---|---|
|13|$u=6,7\bmod13$|1,0|0,0|$-1$|
|43|$u=13,30\bmod43$|0,1|0,0|$-1$|
|2|$b=3\bmod4$|1,0|$0,1+v_2(y+39)$|$\ge1$|
|3|$b=0,2\bmod3$|0,1|$0,1+v_3(2z+26)$, $z=y/3$|$\ge0$|

Indeed at 43 the numerator of the divided expression for $v$ requires a root of $u^2+3$; at 13, $v\equiv-u$ and the next $u'$ requires the same equation. At 13 the pairs $(b,y)$ are $(9,2),(9,11)$, and at 43 they are $(37,8),(6,8)$ in the respective fields. This gives the stated units. On each root disk in **$u$**, the normalized return $u=r+pX\mapsto u'$ reduces to an affine polynomial of nonzero slope: one map reduces to negation before or after the other divides a simple root by $p$. Therefore each branch maps onto $\mathbb Z_p$ losing one digit, not onto just the two allowed branches. After $N$ specified consecutive root tests the fractions of surviving label space are $(2/p)^N$. This statement uses a returning-root test, not the last-row convention for a finite block.

The dyadic test makes $u,y,v$ odd and $T(b)=3\bmod4$. At 3 the exact fee needs $3\mid y$, equivalent to the two start classes; $3\mid v$ then gives $3\mid T(b)$. The map on $b=3h$ satisfies $T(b)/3\equiv h(h+1)\bmod3$, so after at most three turns $9\mid b$. Thereafter $T(b)/b$ is a 3-unit and the derivative gain is exactly zero. At 13 the fee also requires $13\nmid y$, automatically true for returning roots. For a **last** turn without the next label, nonzero $u\bmod13$ suffices, not necessarily a root. This is the distinction in the revised [R6-O §1](../../round6/r6-O/report.md).

At both 13 and 43 the two rational critical inputs fail at time one: on the dividing row $-r^2/(4D)$ is nonintegral, and on the other row it is a nonunit before the required unit row. Thus $H=E=1$ works in §3. Even switching the two root signs arbitrarily cannot preserve an open ball for this word. Finite label-polynomial certificates of the archive's integral type are excluded; so too is any deterministic integral polynomial generator of all its labels: states are eventually periodic modulo $p^k$ while equal future phase-residue itineraries force identical starts by expansion, contradicting strict growth. This does not exclude isolated integer starts, rational-coefficient iteration conditional on such a start, or other gap words.

[PROVED — PAPER] **What other lab results do not supply (L4–L5).** The [R4-P §5](../../round4/r4-P/report.md) perturbed eight-cycle retains strong distributional information but not the exact polynomial identity. The [R5-O §§3–6](../../round5/r5-O/report.md) overlapping tests recover an additive row under their hypotheses; one-anchor carry congruences alone admit false transports. Here we impose exact identities on the same variable before iterating. R6-O's minima, bounded templates, disjoint factors and rejected-boundary increments do not give a deadline for failure of every sign string. Note 01 needs mixed factorial anchors not furnished by this orbit. Note 02 concerns terminating square words and losses in coupled counts; notes 03–05 count terminal square triples via a splice, determinants and lattice bounds. Neither their unit hypotheses nor the optima of their counting menus supply independent constraints on an AP integer start. No cross-track Round 7 result is used.

## 6. A distinct seven-row construction

[PROVED — PAPER] **Theorem (L1 realized, L2 polynomial, L3 single return, L4 integer witnesses, L5 false for $A(5,7)$).** Use $b_0=9620+23310T$, $T\ge0$ integral. The following is a complete certificate with no choices of roots left to make. In the local columns $(z,h)$ means the whole ball $b_i\equiv z\bmod p^h$; the last number is $\min(h,w_i)$ at that representative. The depths are in the reduced denominator coordinate.

| L1–L3 row | $(m,r,g)$ | $s$ | $p=3:(z,h;\text{gain before cost})$ | $p=7:(z,h;\text{gain before cost})$ |
|---|---|---|---|---|
|0|$(1,3,1)$|3|$(8,2;0)$|$(2,1;1)$|
|1|$(3,5,5)$|$5/3$|$(7,2;0)$|$(10,2;0)$|
|2|$(1,2,2)$|2|$(2,1;1)$|$(10,2;0)$|
|3|$(1,1,1)$|1|$(4,2;2)$|$(11,2;0)$|
|4|$(1,6,2)$|6|$(20,4;0)$|$(34,2;0)$|
|5|$(3,7,1)$|$7/3$|$(17,4;0)$|$(43,2;0)$|
|6|$(7,37,37)$|$37/7$|$(1,3;1)$|$(47,2;0)$|
|return|head 1|3|$(53,4)$|$(2,1)$|

**Verification by hand.** At 3 the only costs are one on rows 1 and 5; at 7 the only cost is one on row 6. From each entry take the next depth $h'=h+\min(h,v_p(2z+r))-v_p(mg)$ and reduce $z(z+r)/(mg)$ modulo $p^{h'}$, canceling the prime part first. For example $4(4+1)=20$ and $2\cdot4+1=9$ raises depth two to four at 3. The next values are $260\equiv17\bmod81$, $17\cdot24/3\equiv1\bmod27$, then $38/259\equiv53\bmod81$, which is $8\bmod9$. At 7 the first derivative numerator is 7, lifting $2\mapsto10\bmod49$. In the last row $47+37=84\equiv7\cdot5\bmod49$, so the label is 5 modulo 7 even after division; $47\cdot12/37\equiv2\bmod7$. On all other rows the column gives $b_i+r_i\equiv5m_i\bmod7$. At 3 the divided labels are integral since $7+5$ and $17+7$ are divisible by 3, with unit input. All required units at 7 hold. Net guaranteed gains: two at 3, zero at 7.

At $p=2,5,37$ keep $b_i=0\bmod p$. Each $m_i$ is a unit; every fee valuation is zero or one. If the fee has a factor $p$, both $b_i$ and $b_i+r_i$ are divisible by $p$, so the step preserves the ball coefficientwise. The gain before cost equals the cost at depth one. This is why the superficially expensive fee 37 is harmless. These primes impose no head-unit tests. No prime is omitted: the row divisors are $1,15,2,1,2,3,259$. CRT gives precisely
$$
 b_0\equiv0\bmod370,\quad b_0\equiv8\bmod9,\quad b_0\equiv2\bmod7
 \quad\Longleftrightarrow\quad b_0\equiv9620\bmod23310.
$$
The table proves return into that same progression.

**Local behavior (L2–L3).** At 3 the normalized return is strictly contracting (at least two digits), hence has one fixed point on the indicated disk: successive iterates are Cauchy and two distinct fixed points would violate contraction. At 7 substitute $b_0=2+7X$; $(b_7-2)/7$ reduces to $5+4X+4X^2$ modulo 7. Its critical residue follows $3\to4\to1\to6\to5\to6$, with unit slopes on the final two residues. At the odd primes the critical test has explicit permanent survivors: start at $-r_i/2$ for $(p,i)=(3,3),(5,1),(7,0),(37,6)$. Each lies in the corresponding row disk (at 3, $-1/2=4\bmod9$), so the remaining arrows prove survival. Thus the same test accommodates a different word without prescribing a common critical phase.

For explicit polynomials take $B_0=9620+23310T$, $N_i=(B_i+r_i)/m_i$, $B_{i+1}=B_iN_i/g_i$. The proof above is coefficientwise by (3), hence $N_i\in5+7\mathbb Z[T]$, $B_i\in\mathbb Z[T]$, $(B_7-9620)/23310\in\mathbb Z[T]$. These straight-line expressions specify all coefficients without printing their expanded integers. Each $r_i=g_i m_{i+1}$, each $m_i$ is coprime to $B_i$ at integer inputs, and $0<s_i<7$. Consequently $(N_i-7)m_i<B_i<m_iN_i$, and $B_{i+1}/m_{i+1}>N_i$ by §1. The first choice at $T=0$ is 9623. Since the output denominator increases at head-one returns, the next parameter is again nonnegative. Induction proves the assertion for every time, including the unused-label rule.

[PROVED — PAPER] **Discovery rule (L1–L3).** Search short cycles by retaining $b\bmod d$ alongside the head. For a proposed head $m$ enumerate $r=ma-b\bmod d$ in the greedy interval, split $r=gm'$ and transport $b'\equiv ba/g\bmod d$. For adjacent rows one needs
$$
                   mN^2+g r_{\rm next}\equiv2ar\pmod{dr},
                   \qquad N\equiv a\bmod d,
$$
by (1). Use this only as a rejection test, not a coherent lift. I searched small heads (the hit was in the head-one, length-seven, head-at-most-ten search), then propagated local disks. Where a prime occurs only in fees and not in $d$ or heads, depth $\max_i v_p(g_i)$ at zero always suffices by the product argument above. This removes those primes from the difficult search. The proof is the explicit certificate, not a completeness claim for the search.

## 7. Structural classification and obstructions

[PROVED — PAPER] **Residue clock (L1 necessary even at L4).** Reduce the rational remainder $x_i=m_i/b_i$ modulo $d$, which is legitimate since denominators stay units. Then
$$
                 x_i\equiv x_0-i a^{-1}\pmod d .
$$
In a periodic gap word $m_i,r_i$ repeat and $b_i\equiv m_i a-r_i\bmod d$ repeats. Hence **$d\mid l$**, and transport of $b_i$ also forces $\prod_{i<l}g_i\equiv a^l\bmod d$. In particular the seven-row example has minimum possible period. Every $d$ consecutive rows have one head divisible by $d$ and $\varphi(d)$ heads coprime to $d$, not necessarily equal to one.

There is an additional precision identity. For $p^q\parallel d$, $g_i$ is a unit, $2b_i+r_i=b_i+m_iN_i$, so modulo $p^q$ the derivative numerator divided by $b_i$ follows $1+a x_i$, whereas $m_i/b_i=x_i$. Both traverse full residue systems. Thus for every complete period
$$
 \sum\min(q,w_i)=\sum\min(q,e_i)=
 \sum_{j=1}^q l/p^j,\qquad
 \sum(w_i-e_i)=\sum\big((w_i-q)_+-(e_i-q)_+\big).
$$
The forced critical digits pay exactly the truncated costs, but higher costs can still matter, as can intermediate label precision. This identity alone gives neither L2 nor L3.

[PROVED — PAPER] **Head one (L1, L4).** For $d=2$ every eligible denominator is odd, and at head one the fresh equality choice terminates. For $d\ge3$ the distinct unit residues $1,-1$ guarantee at least one alternative to $a$. At a mismatched head-one row the next raw gap is the representative of $a-b$ between 1 and $d-1$. This is permission to continue, not a promise of an infinite path. For $A(2,3)$ the only mismatch has $b=1\bmod3$ and $r=1$; the new head is one and $b'=b(b+1)=2\bmod3$, forcing termination next. Thus **all** infinite fresh paths for that pair must avoid head one. In contrast $119=2\bmod3$ permits $r=2$ for $A(1,3)$.

[PROVED — PAPER] **Odd two-row obstruction (L1 word class, L2–L3 exclusion, not L4).** In a hypothetical odd two-cycle both heads exceed one and have opposite parity, since labels, denominators and fees are odd. The fee product is odd and strictly below four by multiplying the two gap bounds. Take any odd prime $p$ of the odd head. It cannot divide the outgoing fee by coprimality; if it divides the incoming fee, its order in that fee must be even since $g=(r,b^2)$ and $v_p(r)>v_p(g)$. The product bound rules this out. On the outgoing row the critical image has negative order, and on the incoming row it is zero modulo $p$ before the required unit. Uniform escape excludes open balls and integral progression certificates for **all** such words without a head cap. Also for the specific low eight-cycle $(8,11,16,13,16,11,8,13)$ with unit fees the first failures at 13 have times $(4,3,1,1,4,3,1,1)$ by the same finite recurrence. This does not assert nonexistence of an isolated lift.

[EXACT COMPUTATION] **Small AP exclusion (L1 and L4 for these words only, hence no L2–L3 witnesses for them).** For $d=3,4$ no length-$d$ periodic word containing head one can run forever. Rotate to head one; enumerate every unit $b_0\bmod d$, every $0<r<dm$ satisfying the residue and coprimality rules and every divisor $g\mid r$ prime to $d$. Require the starting head and residue again at the end. As a cheap necessary filter on each internal adjacent pair require just $mN^2+g r_{\rm next}=0\bmod r$ for some residue $N\bmod r$, without the label restriction. This finite tree needs no head cap. For each list and prime test two laps on every initial residue to depth
$$
                    1+v_p(d)+2\sum_{i<d}e_i .
$$
After each row discard $e_i$ digits, divide the known prime part and invert the unit part at the remaining depth. This leaves enough digits for every $U_i$ and integrality test. A rejection of every residue at either prime is conclusive. Counts overlap.

| L1, L4 bounded-word audit $(a,d)$ | lists | fail at 2 | fail at 3 | union |
|---|---:|---:|---:|---:|
|$(1,3)$|3|3|2|3|
|$(2,3)$|0|0|0|0|
|$(1,4)$|32|31|12|32|
|$(3,4)$|32|31|12|32|

[PROVED — PAPER] Hence six is the shortest possible head-one period for $(1,3)$. This is not minimality among words without head one.

**Scope ledger.** [PROVED — PAPER] Positive rows refer to the displayed certificates; [EXACT COMPUTATION] finite exclusions refer to the preceding audit; question marks mean [OPEN] here. A dash means no implication claimed.

| pair or restriction | L1 word | L2 certificate | L3 open | L4 ordinary | L5 all terminate |
|---|---|---|---|---|---|
|$(1,3),(1,6)$|six realized|two-lap integral|yes|yes|false|
|$(5,7)$|seven realized|one-lap integral|yes|yes|false|
|$(2,3)$ with fresh head one|impossible infinite|none there|none there|none there|?|
|$d=3,4$ length $d$ with head one|excluded|none there|none there|none there|–|
|odd period two, specified low eight, index 5|tested, realization unknown|no integral progression|none for each|?|?|
|other unrestricted pairs not settled above|?|?|?|?|?|

## 8. Reproduction

[EXACT COMPUTATION] From the lab root, with assertions enabled:

    python3 -B theory-exploration/round7/r7-G/verify_r7_g.py

The standard-library verifier constructs dense rational polynomials, checks all six identities before specialization, then integer coefficients, switch quotients, label identities and reductions for (2) and the seven-row return. It checks local depths, derivative reductions, critical exits and suffix entries, the odd root lifts, and the finite exclusions. Independent least-choice replay using `Fraction` for two complete laps gives the following bit lengths of reduced return denominators.

| L4 finite replay, not the infinite proof | initial $b$ | lap 1 | lap 2 |
|---|---:|---:|---:|
|$(1,3)$ and $(1,6)$|119|396|25255|
|$(1,3)$ and $(1,6)$|707|560|35743|
|$(5,7)$|9620|1538|196644|
|$(5,7)$|32930|1765|225727|

Observed final line `[EXACT COMPUTATION] PASS`, exit 0. The infinite assertions depend on induction and polynomial congruences, not extrapolation.

## `xhigh` / Next-Step Recommendation

[OPEN] **Yes for a focused certificate and classification pass, not for an odd termination claim.** First independently check §6 and formalize the seven arrows. Next target $(2,3)$ without head one and the unit classes modulo four beyond the excluded words. Use the forced residue clock to locate excess prime-power costs before enumerating higher lifts. An unrestricted L4 exclusion for odd index 5 still needs control of nonperiodic signs on the same integer, not a stronger finite survival percentage.

## Mechanism Classification

[PROVED — PAPER] **Developed here relative to the supplied materials:** the $(5,7)$ seven-row certificate, the AP residue clock with truncated valuation balance, and the combined capped-coefficient and finite-difference test (3)–(4) with separate return, switching and survival quantifiers. The elementary Gauss norm, Newton expansion and CRT themselves are standard. [EXACT COMPUTATION] The short head-one exclusions are finite audits, not a general nonexistence theorem. No claim of bibliographic priority.

[PROVED — PAPER] **Inherited:** Pauzner's $R(m,q)$ construction, two local branches and $1/119$; the archive's gap equations, integral phase-machine idea, record capture, secant transport and escape obstruction; the odd root description and terminal caveat of R6-O. **Applications:** the four parity charts, the $(1,6)$ restriction, explicit critical and derivative ledgers, and odd two-row exclusion. The latter is not an extension to all lengths.

## Handoff Candidates

1. [PROVED — PAPER] **First: $A(5,7)$, $1/9620$.** Use a general fresh-step lemma with $0<r<7m$, $b>7m$, $mN=b+r$, $gb'=bN$, $r=gm'$. A seven-step induction needs only $370\mid b$, $b=8\bmod9$, $b=2\bmod7$ at the boundary and the two small residue columns in §6. Verify the whole progression before specializing. This is not yet a Lean result.
2. [PROVED — PAPER] **Second: $A(1,6)$.** Reuse the PR parameters, retain $2\mid Q$, and prove all labels $1\bmod6$. Keep the stronger starting threshold and the correct time-zero convention.
3. [PROVED — PAPER] **Third: reusable local verifier.** Formalize the coefficient recurrence first and provide the fixed-divisor correction separately. The negative-gain 5-adic arrow and the two expanding odd sign branches are useful regression tests for different reasons.


## Post-Audit Revision Log (R7-RT-GOX)

- **G1.** Restricted the initial-full-set exception to step zero: in $A(2,3)$, $19/20\to9/20\to1/4\to1/8$ exhibits two blocked head-one states before freshness.
