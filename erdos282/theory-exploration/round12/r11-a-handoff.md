SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Task 073 · R11-A standalone handoff checklist

**FROZEN · [PROVED — PAPER]** Written argument, not formal certification. Use the post-Task 072 text. No further exploration here. Drafting, external priority review and Lean 4 belong to a separate session. All paths below are workspace-relative; equation numbers refer to R11-A.

## 1. Final Main Theorem & All Hypotheses

- [x] **One stationary system.** Fix an odd prime $p$, integer $e\ge1$, $q=p^e$, $u=qd$, and
  $\theta=(d,(c_{s,i}))\in\Theta_q=\mathbb Z_p^\times\times\prod_{s=\pm1,\,i\ge3}\mathbb Z_p$.
  Use the same branches in every lane at every time, with no reflection requirement:
  $$
  b_s(x)=s+ux+\tfrac{s}{2}u^2x^2+\sum_{i\ge3}c_{s,i}u^ix^i,\qquad s=\pm1. \tag{1}
  $$
- [x] **Objects.** Compose outermost first. The coded compact set $K\subset\mathbb Z_p$ has distance $q^{-n}$ at common prefix length $n$. Use the fair Bernoulli law $\nu$, normalized Haar measure on $\mathbb Z_p$, and the max product metric. For ordered tuples define
  $F_k(y)=\{\mathbf x\in K^k:\sum_i x_i=y\}$, $y\in\mathbb Z_p$, $\beta_k=2^k/q$, $s_k=\log_q\beta_k$, $Q=\log_2 q$.
- [x] **Five minima.** Take the least positive integer $k$ passing each test independently; require $s_k\ge0$ for the last three. Do not assume dimension equality is monotone in $k$.

| Minimum | Test for every target $y$ |
|---|---|
| $k_{\rm cov}$ | $F_k(y)\ne\varnothing$ |
| $k_{\rm pos}$ | $\dim_H F_k(y)>0$ |
| $k_*$ | $\dim_H F_k(y)=s_k$ |
| $k_{\rm reg}$ | $0<c_0\le\mathcal H^{s_k}(F_k(y))\le C_0<\infty$ uniformly |
| $k_{\rm loc}$ | Coverage and $\mathcal H^{s_k}(F_k(y)\cap B(x,r))\asymp r^{s_k}$ uniformly for $x\in F_k(y)$ and closed balls of radius $0<r\le1$ |

**For every such system with $q\ge7$:**
$$
\boxed{(k_{\rm cov},k_{\rm pos},k_*,k_{\rm reg},k_{\rm loc})=(q-1,q,q,q,q+1).}
$$
Every root fiber has the asserted dimension and whole-fiber bounds for $k\ge q$. At $k=q$ the lower local bound fails at arbitrarily small scales in one fixed fiber; for $k\ge q+1$ both local bounds hold. Normalized geometric constants are uniform over $\Theta_q$ at fixed $q,k$; allow dependence on $q$ **without** claiming uniformity as $q$ varies.

**Fourier pressure (all odd prime powers).** For the compact class $\mathcal C$ below let $\phi_{U,m}$ be the Fourier transform of $U_*\nu$ modulo $q^m$, $H_b(m)=\max_{U\in\mathcal C}\sum_{h\bmod q^m}|\phi_{U,m}(h)|^b$. Then for each integer $r\ge1$,
$$
p_{2r}=\lim_{m\to\infty}m^{-1}\log_2 H_{2r}(m)=(Q-r)_+,\qquad z_+=\max(z,0).
$$
Zero rate does not assert boundedness of $H_D$ at $D=2\lceil Q\rceil$.

**Fan–Liao specialization.** For $x\mapsto ax+1/x$, $a=A/q$, $A\in\mathbb Z_p^\times$, $|a|_p=q$, require $\sqrt{1-a}\in\mathbb Q_p$: equivalently $e$ is even and $q-A$ is a square modulo $p$. Set $c=1/\sqrt{1-a}$, $C^2=1-1/a$, $C\equiv1\bmod q$. Under $x=cz=cCw$ the map becomes first $az+(1-a)/z$, then $a(w-1/w)$. Its disk inverses are $ut+s\sqrt{1+u^2t^2}$ (root at one), $d=(2A)^{-1}$. The bounded set in original coordinates is $cCK$. Divide original targets in $cC\mathbb Z_p$ by $cC$ (in the $z$ disk by $C$ only). Original distances scale by $|cC|_p=q^{-1/2}$, and $s$-measure by $q^{-s/2}$. No claim covers all $\mathbb Q_p$.

**Structural boundary only.** At $q=3,5$ the proved bounds are
$$
k_{\rm cov}=q-1,\quad k_{\rm pos}=q,\quad
q\le k_*\le k_{\rm reg}\le k_{\rm loc}\le D+1=q+2,\quad k_{\rm loc}\ge q+1.
$$
**[OPEN]** Exact values of the last three minima at both sizes. Positive $p_{q-1}$ and failure of the core steering test block this route, not the conjectured values. None of $3,5,7$ is rationally admissible; seven is settled structurally.

## 2. Core Lemma / Theorem Dependency Graph

**Self-contained relative to the project: yes.** R11-A derives (1)–(15) internally, including the rational normalization. No earlier equation, finite certificate or audit is a proof premise. §10 cites prior ideas and dynamical context only. Standard mathematical foundations remain necessary.

```text
A → B → C           B + E → F           C + F → G
    B → D → E       D + F + G → S       B + D → H
                    S + H → I           B + H → J
                    S + I + J → K
```

| Node | Checkpoint and output |
|---|---|
| A | §2: (1) and parameter-independent $\mathcal C$ of centered series with slope in $1+q\mathbb Z_p$ and degree-$i$ coefficient in $q^{i-1}\mathbb Z_p$ for $i\ge2$. Compact, isometric, update-invariant. |
| B | (2) fixes shape up to slope after a suffix; (3) carries one residual $(t-\sum_i\epsilon_iU_i(s_i))/u$. Inversion and balanced signs attain the even $H_k$ maximum at identical maps and zero target. Composition gives submultiplicativity. |
| C | Lemma 1 (4): average padded maximizing paths, then select an extreme stationary law. For maximal path rate $b$, conditional block entropy is at least $mb$ and expected log normalized count at least $m(b-\log_2\beta_k)$. No extendibility assumption. |
| D | §4.1: odd-prime log isometry and cyclic principal units. For derivative ratio $R$ at a split before $a$ common inner letters, (6) gives $v_p(\log R(x)-\log R(y))=e(a+1)+v_p(x-y)$. |
| E | §4.2: reversible angle transport gives non-anticipation (7); (8) budgets backward and transported dependence against the entire future block. §4.3: subtract reference before dividing; rectangle subgroup order $q^{w-r-1-s}$ forces Lemma 2 (5), $H(c_m\mid P_m)=mQ-o(m)$ for an ergodic stationary pair of rate $h>1$. Law by law, not uniform mixing. |
| F | Lemma 3 (9)–(10): for $q\nmid h$ at level $l$, stabilizer size $p^{\min(v_p(h),e(l-1))}\le q/p$, including $l=1$. Orbit averaging and entropy change of law bound the pair’s expected log rate by $(2p_b-Q)_+$ for $b>0$. **Only B and E are needed for this lemma**; C supplies the application witness. |
| G | Theorem 4: C selects a pair of rate $>1$ under excess. Hölder and F give (11): $p_k>Q-k/2\Rightarrow p_k\le(2p_{k/2}-Q)_+$ for even $k\ge4$. Diagonal matches and zero frequency give the lower bound. Double from $p_2=Q-1$; least dyadic $L>2Q$ satisfies $L\le q-1$ for $q\ge9$. For odd $r=2t+1\ge3$, use $2p_r\le p_{2t}+p_{2t+2}$ in the all-even induction. At seven $L=8$ fails but $D=6=q-1$ and $p_6=0$. |
| S | **S · Smoothing bridge (§6, between G and I).** Use D, (10) and an even zero-rate order $B$ from G. For $n=3m+i$, $0\le i<3$, $q\nmid h$, the two-block collision estimate (12) bounds $\sup_U\vert \phi_{U,n}(h)\vert ^B$ by $(q/p)(m+1)2^{-m}H_B(m)$. Tychonoff compactness of $\Theta_q$ and local constancy of finite $H_B$ give a finite block cover: repeat **each parameter’s own** good block, bounding the remainder uniformly. Thus $H_B(m)\le C_{q,B,\varepsilon}2^{\varepsilon m}$ for each $\varepsilon>0$. One spare factor makes shells summable for $k\ge B+1$; the jointly continuous density satisfies (13), $g(Z)=\beta_k^{-1}\sum_{\rm compatible}g(Z_{\mathbf s})$. |
| H | §7.1 (14): at $k=q\ge7$ reach a mixed column from an actual root prefix, program bank and spare, and obtain a core ball with two free tails. At $k\ge q+1$ reserve two lanes immediately. §7.2: by D, $\Delta/\ell^2\equiv1-4u\bmod q^2$ generates order $q^{a-1}$ at precision $a$ with common terminal shape. |
| I | §7.3 (15): $n_i+r_i=N+j_i$. Delayed suffix exchanges preserve compatibility through $N$ and terminal maps modulo $q^m$ up to permutation; residual increments $2u^{j_i}\bmod q^{j_i+1}$ exhaust the digits. With smoothing, (13) propagates positivity to roots at $q$ and all states above $q$. |
| J | §8 sharpness: digit, diagonal and tuned-subtree tests below. Only the generator part of H is needed for the fifth test, including at $3,5$. |
| K | §8: the consistent cylinder law $\beta_k^{-n}g(Z_P)/g(Z)$ and level covers give whole-fiber bounds. All-state bounds on scaled descendants give local regularity; relative counts also give Assouad dimension $s_k$ at the proved root arities. Combine with J for minimality. |

**Five sharpness checks (§8).**

1. Below $q-1$, $2r-k$ misses a residue; at $q-1$ every digit lifts.
2. For $k\le q-1$, $y=kx$ with $x\in K$ forces a singleton. At $q$ at least two choices per node give dimension $\ge\log_q2$.
3. Each eligible $k<q$ has $s_k>0$, contradicting dimension equality on that singleton.
4. Its critical measure is zero, excluding both whole and local lower bounds.
5. At $k=q$ program slopes $(1^{q-1},-(q-1))$ with common shape, **not** a negative lane. Repeat tuning and common plus blocks for unbounded $m$ in one infinite tuple, fixing one target. Exactly $2^m$ pure descendants are occupied. Two-sided local bounds would force $1\le C_0'(2/\beta_q)^m\to0$. In the smoothed range the upper bound holds, so the lower bound fails.

## 3. Audit Coverage · R10-A-V2 + R11-RT-A

**Evidence boundary.** Both are internal independent checks, not external peer review, Lean 4 formalization or a literature priority search. The two audit exits below are **as reported**, not fresh runs. The R11-A source verifier was rerun for this handoff. Finite checks do not certify limits.

- [x] **R10-A-V2 · Task 065 — `STAND`, 19/19 `PASS`, no required fixes.** Isolated falsification audit of the stationary single-system class **at nine**, not of the generalization. Covers dead ends, entropy witness, transport and rigidity, shell and pressure arguments, controller, smoothing, alternate trimming route, geometry and symmetry limits. Sustains $(p_2,p_4,p_6,p_8)=(Q-1,Q-2,Q-3,0)$, $\Theta_8=\Theta_9=\Theta_{10}=1$ (recurrent growth factors), and $(9,9,10)$ for the last three minima. No uniform $H_8$ bound. Source verifier inspected, not imported; archive comparisons limited to R7-A (4) and R9-A (7), (13). The report describes isolation, not a fully blind reconstruction.
  - `verify_r10_a_v2.py`: exit **0**, `PASS: finite checks only`. Recomputed the $A=5$ signal through depth seven ($C_7=332353897048$); 127-phase ledger, 16,896 rectangles, orbit/collision and controller checks, four adjacent-digit schedules at relative $N=1473$ after first tuning, trimming 3,018/4,096 retained.
- [x] **R11-RT-A · Task 069 — `STAND`, 15/15 claim rows; 0 `BROKEN`, 0 `DOWNGRADE`, 0 `FIXABLE` mathematical flaws.** Hostile review of the **pre-Task 072** R11-A report and source verifier, from normalization through all five minima, small sizes and positioning. Independent verifier; only those two inputs are listed. Neither an explicit blind-isolation protocol nor a fresh post-edit hostile audit is documented.
  - `verify_r11_rt_a.py`: exit **0**, `[EXACT COMPUTATION] R11-RT-A HOSTILE VERIFIER PASS: all 7 probes verified with zero failures.` Probes: (1) 1,080 derivative checks plus rational cases $9,25,49$; (2) 10 prime powers through 125, levels 1–5, orbits and collisions; (3) 60 rectangles and period-127 ledgers; (4) 1,267 odd prime powers through 10,000; (5) parameter perturbations and exact $H_2$; (6) controllers at $7,9,11,13,25,27$, 323 slope/formula checks, live steering and padded switches at $7,9$, fixed-core exhaustion at $3$; (7) obstructions 1–4 through 257, exact pure subtrees at $3,5,7,9$ and small-boundary checks.
- [x] **R11-A · post-revision replay.** `python3 -B theory-exploration/round11/r11-A/verify_r11_a.py` from the workspace root: exit **0**, `[EXACT COMPUTATION] PASS: finite checks only`. Odd integers 3–4095 for cutoffs/induction; 14 prime powers, 1,694 rectangle checks, 562 tuned slopes; cyclic ledgers and adjacent switches at $7,9,11$ with relative $N=109,173,253$. The cyclic tests do not witness positive entropy rate; sampled switches do not exhaust the general schedule.

**Task 072 · four non-blocking clarifications confirmed in the current text**

- [x] §1 includes seven via order six; the dyadic shortcut starts at nine.
- [x] §7.1 equalizes spare while bank stays parked: majority count $\ge(q+1)/2\ge4$, or use the pure sign at zero.
- [x] §7.3 specifies one padding letter after step $N-1$ to reach $N$.
- [x] §§2, 9 use closed balls, so radius one gives the whole fiber; open balls cost at most $2^k$ first-level pieces.

**Post-revision SHA-256 · exact file bytes** (audit reports retain their original review scope)

```text
5ac20140f9391c823be4edaf3c5b9a539273d7480d549c79387b057237f0ab15  theory-exploration/round11/r11-A/report.md
1dc79072f2333462712f0be1a530439fc5664e3d55cb75ebab9a08c4613959f6  theory-exploration/round11/r11-A/verify_r11_a.py
208be1cf03feed3a5b73c01d7a729ae6a012bd274379ce2ddfe475ba0f31a8f4  theory-exploration/round11/r10-a-specialist-audit/report.md
d825fee7a43065f1097118702f1f13009f6b171c4fd04aa1def087a30ee18924  theory-exploration/round11/r11-redteam/report_A.md
```

## 4. Unchecked External Priority & Mandatory Academic Positioning

> Fan–Liao ([arXiv:1612.01881](https://arxiv.org/abs/1612.01881), Theorem 3(2) as cited in R11-A) study the $p$-adic rational map $ax+1/x$ itself. The ordered additive-fiber critical thresholds are a **project-formulated problem** on that system. The structural theorem extends beyond the rational specialization.

**Never describe this as “solving the Fan–Liao conjecture.”** Do not claim a solution of Erdős #282, external novelty or publication acceptance. No external search was performed here. For each item below, check equivalent formulations and record the closest theorem, hypotheses, priority date and exact difference before asserting novelty.

- [ ] Rational conjugacy, two-symbol bounded repeller and escape; asymmetric analytic branches with prescribed jets, normalized history space and suffix estimates.
- [ ] Ordered sums on $p$-adic repellers: coverage, all-target dimension, critical Hausdorff measure, Assouad dimension and local Ahlfors thresholds, including small-size bounds.
- [ ] Signed path counts, balanced Fourier extrema, submultiplicativity and stationary ergodic entropy maximizers with dead ends.
- [ ] Log-derivative separation and conditional slope rigidity for dependent stationary pairs: non-anticipation, transport budget, reverse concentration and finite-table subgroup method.
- [ ] Nonprimitive shell stabilizers and orbit costs over prime powers; entropy change of law and pair log-rate bound.
- [ ] Pressure self-improvement, dyadic cutoff, all-even spectrum, odd interpolation bounds and order-six endpoint at seven.
- [ ] Two-block collision decay, spare-factor smoothing, density recursion, Tychonoff block-cover uniformity and coefficient-uniform geometric estimates.
- [ ] Carry steering, bank/spare and core construction, cyclic slope generation, delayed exchanges and root versus all-state positivity.
- [ ] Cylinder mass and count arguments, digit and singleton obstructions, and especially Obstruction 5: one fixed fiber failing lower Ahlfors regularity at $k=q$ despite whole-fiber bounds.

## 5. Minimal Self-Contained File Set for Separate Drafting / Lean Session

| Keep | Role |
|---|---|
| `theory-exploration/round11/r11-A/report.md` | **Sole mathematical input.** Definitions, normalization, proofs, boundary and limitations. |
| `theory-exploration/round11/r11-A/verify_r11_a.py` | Standalone Python standard-library finite replay; assertions must be enabled. |
| `theory-exploration/round12/r11-a-handoff.md` | Frozen scope, checksums, dependencies and pending priority checks. |
| `theory-exploration/round11/r10-a-specialist-audit/report.md` | Retain for audit provenance only: nine-specific stress tests. |
| `theory-exploration/round11/r11-redteam/report_A.md` | Retain for audit provenance only: generalization and revision requests. |

**Optional audit replay only:** `theory-exploration/round11/r10-a-specialist-audit/verify_r10_a_v2.py` and `theory-exploration/round11/r11-redteam/verify_r11_rt_a.py`. Neither is needed for the final proof or its source verifier. No R7–R10 report, historical verifier, shell table, run log or earlier red-team file is required. No Lean project or build is represented by this set.

## 6. Exact Supersession Map · R7-A → R8-A → R9-A → R10-A → R11-A

Historical paths below are relative to `theory-exploration/`. Supersession concerns the final theorem, not reproduction of every auxiliary calculation.

| Round / report | Earlier result | Disposition in R11-A |
|---|---|---|
| R7-A · `round7/r7-A/report.md` | Five minima for admissible $q\ge2^{20000}$; local failure at $q$ for each admissible parameter; structural class, carry bounds and sufficient pressure indices (at nine: 52, arity 61). | Thresholds, structural setup and obstruction fully replaced. §10 credits steering; weighted bounds, higher-jet tests and small-size tables are historical only. |
| R8-A · `round8/r8-A/report.md` | Structural $q\ge9$, $k\ge q$: no dimension deficit, equality almost everywhere, root lower counts and all-history lower counts above $q$; at nine upper arity 24 for both measure tests. | Replaced by all-target equality and sharp whole/local results. §10 credits steering. Trimming, enlarged gauges and the 24-factor certificate are not inputs. |
| R9-A · `round9/r9-A/report.md` | Symmetric rational nine: upper arity 15 generally, 12 for $A\equiv5\bmod 9^5$; excess bounds and recurrent-fiber criteria. | Exact $(9,9,10)$ replaces these bounds without the symmetry restriction. Finite-shell certificates and recurrent diagnostics are separate; no R11-A citation dependency. |
| R10-A · `round10/r10-A/report.md` | Full asymmetric nine: pressures through order eight, recurrent rates one at 8–10, exact $(9,9,10)$. | §10 credits conditional angles; proof and thresholds replaced by all-even, prime-power results in their stated ranges. Recurrent notation, $A=5$ depth barriers (113/112) and the alternate dimension route remain historical. |
| R11-A · `round11/r11-A/report.md` | Final five minima for $q\ge7$, even pressures for every odd prime power, explicit partial boundary at $3,5$. | **FROZEN.** No earlier auxiliary result is still required. Do not promote endpoint moment boundedness, the odd kink, or the last three small-size minima to proved results. |
