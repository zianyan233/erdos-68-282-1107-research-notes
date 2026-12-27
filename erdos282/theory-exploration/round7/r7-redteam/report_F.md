<!--
SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
-->

# Adversarial Red-Team Audit Report — Round 7 Track `R7-F`

**Audit Target**: [report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round7/r7-F/report.md) and [verify_r7_f.py](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round7/r7-F/verify_r7_f.py)  
**Cross-Reference**: [round6/r6-F/report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round6/r6-F/report.md)  
**Independent Adversarial Suite**: [verify_r7_rt_f.py](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round7/r7-redteam/verify_r7_rt_f.py)

---

## Executive Summary

All three main breakthroughs claimed in `R7-F` **survive adversarial audit intact** with no mathematical gaps, broken quantifiers, or hidden counterexamples:

1. **Direction A — Count-scale dispersion $B_n(U(X_0)) \le C e^{-c M(n)}$ (eqs. (1)–(6)) & Sharpness**: **PASS**. The second disintegration of the coupled bridge law $Q$ (unfreezing non-neighbor exterior letters while keeping the width-group reveal fixed for (4)) is algebraically exact, introduces zero conditioning bias on $P \ne P'$ or the last differing slot $v$, and handles unequal-width stopping times $v' = n - s - u - w + j \ge w$ cleanly via pointwise congruence $\Lambda_P(V(0)) \equiv \Lambda_{P'}(V(0)) \iff R(Y) \equiv 1 \pmod{p^w}$.
2. **Direction B — Tree propagation (7)–(9), carry-matching test $T_{n,k}$ (10)–(12), long affine-run rule (13)–(14), 17-adic full classification (15)–(17) & Markov survival records**: **PASS**. All two-sided Parseval/$\ell^1$ bounds (including the $s_p$ normalization and unrestricted R6-F (M) moment at $k = 2 r_n$), the long-run ratio bounds (13)–(14), and the backward-record identity (17) (in both fair and inhomogeneous Markov forms) hold rigorously.
3. **Direction C1 — Positive characteristic $\mathbb F_q((t))$ single-T power decay (eqs. (18)–(23)) & All-W obstruction**: **PASS**. Both the short-W-gap proof (translation-kernel descent $F_b = h_b(B)$, lifting $Y \in K_1[[t]]$ with pole order $\le 1$ at $\infty$ under $\deg G = \deg \bar G$, and separable simple-pole exclusion in char $p$) and the long-W-gap proof (mixed translation witness $E_F(Z, Y)$, half-run pinning, and $\le D^2$ bad tie-valuation elimination) hold unconditionally without assuming $\bar G'' \not\equiv 0$. Both boundary hypotheses (full reduction degree $\deg G = \deg \bar G$ and affine $\mathbb F_p$-span of selected roots) are genuinely necessary, as confirmed by explicit counterexamples in `verify_r7_rt_f.py`.

Only **five minor expositional clarifications** (boundary/small-parameter edge cases that are trivially absorbed into existing constants or follow immediately from stated hypotheses) were noted; none requires altering any theorem statement or proof structure.

---

## Verdict Ledger

| # | Claim / Result | Location in `R7-F/report.md` | Rigor Label | Verdict | Key Finding |
|---|---|---|---|---|---|
| A1 | Admissible norm/forgetting (2), compactness, defect differential obstruction, divided-difference ball bound (3) | L23–53, eqs. (2)–(3) | `[PROVED — PAPER]` | `PASS` | Exact in char $0$ and char $p$; (3) holds even with $R' \equiv 0$; guard perturbation $\le p^{-g}$ survives differing older pasts. |
| A2 | Coupled collision moment inequality (4) & subexponential $\mathcal M_r(w)$ | L55–77, eq. (4) | `[PROVED — PAPER]` | `PASS` | Triangle inequality handles $P$-dependent phase $e_{p^n}(h P_{\rm full}(V(0)))$; sublaw Jensen + Cauchy–Schwarz + $p^E$ multiplicity are exact. |
| A3 | Second disintegration, unfreezing exterior bridges, eqs. (5)–(6) & main bound (1) | L6–11, L79–112, eqs. (1),(5),(6) | `[PROVED — PAPER]` | `PASS-WITH-MINOR-FIX` | Core disintegration, $1-\beta^2$ bridge step bound, $V(0)\to Y$ congruence, and free-letter density are exact. Minor expositional notes: explicit $N=0$ small-$m$ absorption (L81/104) and $i_0=0$ initial factor in $w_{\rm ext}$ (L89–94). |
| A4 | Sharpness of (1) via 17-adic star schedule | L114 | `[PROVED — PAPER]` | `PASS` | $i_j = 2^{j+j_0}$ at $n=i_{j+1}$ puts $j-2$ isolated exceptions inside $\lfloor n/8\rfloor$, giving $M(n) \asymp j$ and $B_n^{(*)} \gg 2^{-j}$. |
| B1 | Tree chart propagation (7)–(8), overlap uniqueness, split-test pullback (9) & deletion rule | L118–148, eqs. (7)–(9) | `[PROVED — PAPER]` | `PASS` | Formulas (7)–(8) exact; overlap uniqueness handles odd $p$ and $p=2$; stopped centers at $v'\ge w \ge \text{depth}$ satisfy $(1-\beta)^{\lfloor \text{depth}/E\rfloor}$. |
| B2 | Two-sided carry-matching test $T_{n,k}$, eqs. (10)–(12) & rate-class equivalence | L150–186, eqs. (10)–(12) | `[PROVED — PAPER]` | `PASS` | Exact $2T_{n,k} = \|D\|_1$, shift factor $\in [2s_p,2]$, sublaw moment monotonicity $\le$ unrestricted R6-F (M) with $C_0 = (p^L e)^{1/2}$; $k=2r_n$ `iff` holds in both directions. |
| B3 | Long affine-run ratio bound (13) & greedy packing (14) | L187–210, eqs. (13)–(14) | `[PROVED — PAPER]` | `PASS` | Both equal- and opposite-orientation cases of (13) exact (Hasse derivatives avoid $m!$); greedy packing factor $\le 12$ and (14) margins ($N-a\ge 2w$, depth $\ge a$) hold with wide slack. |
| B4 | 17-adic three-type uniform reset estimate ($D_* = 2$) | L211–233 | `[PROVED — PAPER]` | `PASS` | Exact $\mathbb Q[[Z]]$ jets verified; adversarial Hensel-lifted past proves $d=2$ is genuinely realized and necessary. |
| B5 | 17-adic star survivor (15)–(16), backward records, doubling-clock & exact lower exponent (17) (fair & Markov) | L234–276, eqs. (15)–(17) | `[PROVED — PAPER]` | `PASS-WITH-MINOR-FIX` | No-hit bound $\kappa = \cos(3\pi/8)$, Markov survival recursion, record tail $\le \kappa/2$, and (17) hold cleanly. Minor expositional note: $a \le 1$ in Markov $a-1$ packing (L271) is absorbed in $C$. |
| B6 | Aperiodic legal switching at 17 (Thue–Morse) | L277–282 | `[PROVED — PAPER]` | `PASS` | Reflection symmetry $L_a(-a/17 - u) = L_a(u)$ verified; version 1 gives collision $\le 2^{1-a}$ (power decay), version 2 gives $B_n \ge \cos(\pi/4)$. |
| C1.1 | Positive-char digit-by-digit moment $\mathcal M_r(w) \le (1+(q-1)\theta^{2r})^w$ & primitive character bijection | L287–306 | `[PROVED — PAPER]` | `PASS` | Carry-free $\mathbb F_q^w$ orthogonality + affine $\mathbb F_p$-span gives exact bound; deficient span counterexample ($B_n = 1$) confirms necessity. |
| C1.2 | Short W-gap differential separation: translation-kernel descent $F_b = h_b(B)$, eq. (19), pole order $\le 1$ at $\infty$, eq. (20) & char-$p$ simple-pole exclusion | L308–369, eqs. (19)–(20) | `[PROVED — PAPER]` | `PASS-WITH-MINOR-FIX` | $B_g(Z) = t^{S_g+Q_g} A^{\circ g}(Z/t)$ recurrence, $y_l$ pole order $\le 1$ (using $\deg G_1 = \deg \bar G_1$), and char-$p$ simple-pole exclusion ($P'(y)=P'(x)$ in $k(x,y)$) are exact; degree-drop counterexample confirms necessity of $\deg G = \deg \bar G$. Minor expositional note: making $P'(y)=P'(x)$ explicit at L362 clarifies conjugate derivative invariance. |
| C1.3 | Long W-gap witness $E_F(Z,Y)$ (21), half-run pinning, $\le D^2$ bad tie valuations (22), and ratio bound (23) | L370–401, eqs. (21)–(23) | `[PROVED — PAPER]` | `PASS` | Nonvanishing of $\bar E_F$, $v(B_0) \ge 1+\lfloor g/2\rfloor > g/2$, strict tie count $\le \binom{D}{2} < D^2$ (convex hull $\le D-1$), and $(4D+1)(g+1) > Dg+3D(g+1)$ all hold cleanly. |
| C1.4 | Completion of single-T power decay (18) & All-W obstruction | L295–300, L403–415, eq. (18) | `[PROVED — PAPER]` | `PASS-WITH-MINOR-FIX` | Case 1 (long runs) & Case 2 (short-gap T-pairs) exhaust all schedules cleanly, including single-T + all-W; all-W obstruction gives exact modulus $\delta$ (or nonzero uniform mean on proper subsets). Minor expositional note: in Case 2 (L409), discarding the single boundary pair $(i, t_1)$ leaves $\ge \frac{a-1}{2G_*}-2$ pairs strictly inside $[i+1, i+a-1]$. |
| V1 | Author verification script `verify_r7_f.py` | L417–424 | `[EXACT COMPUTATION]` | `PASS` | Exits 0 with assertions enabled; all printed numbers match L421–424 verbatim. |

---

## Detailed Adversarial Audit

### 1. Direction A — Count-Scale Dispersion (L19–114, eqs. (1)–(6))

#### 1.1 Second Disintegration & Conditioning Bias (L79–96, eq. (5))
- **Algebraic check**: With slot spacing $\ge 4$ exterior letters between consecutive slots and $\ge 4$ at both ends of the interval $I = [i_0, i_1]$, no transition touches two slots, and the pinned exterior set $\{i_0, i_1\} \cup \{l_j, r_j\}_{j=1}^N$ consists of pairwise distinct positions leaving $\ge 2$ free letters in every stretch. Under the Markov law $\Pr(x_{\rm ext}, (x_j)) = w_{\rm ext}(x_{\rm ext}) \prod_j K_j(x_j; l_j, r_j)$ and reveal $\mathcal O = (x_{\rm ext}, (C_j))$, the coupled law is
  $$Q(P, P') = \frac{\Pr(P)\Pr(P')}{\Pr(\mathcal O)} = w_{\rm ext}(x_{\rm ext}) \prod_j \frac{K_j(x_j) K_j(y_j)\mathbf 1_{\{C_j(x_j)=C_j(y_j)\}}}{\sum_{z \in C_j(x_j)} K_j(z)}.$$
  Every slot ratio depends solely on pinned variables $\Pi = (x_{i_0}, x_{i_1}, (l_j, r_j, x_j, y_j)_j)$, while $w_{\rm ext}$ factors into the pinned initial/entry factor times independent path weights over the free stretches.
- **No conditioning bias**: Both $\{P \ne P'\}$ and the identity of the last differing slot $v$ (as well as $\{u = u'\}$ since $u - u' = \sum_j (t(x_j) - t(y_j))$) are deterministic functions of $\Pi$. Fixing $\Pi$ and all free stretches before $v$ therefore leaves every free stretch after $v$ with its exact independent Markov bridge law and leaves the future beyond $i_1$ as an independent Markov chain from pinned $x_{i_1}$.
- **Sequential bridge dispersion (L95)**: For any free position $i$ with current left state $u$ and fixed right endpoint $v$ at $i + t$ ($t \ge 1$), any alternative $a' \ne a$ has conditional probability $\frac{P(u\to a')\Pr(X_{i+t}=v \mid X_i=a')}{\Pr(X_{i+t}=v \mid X_{i-1}=u)} \ge \frac{\beta \cdot \beta}{1} = \beta^2$ (using the last transition to $v$ when $t \ge 2$). Thus every next letter in a free stretch has conditional probability $\le 1 - \beta^2$.
- **Verified computationally**: `[T1]` in `verify_r7_rt_f.py` brute-force enumerates all $36{,}864$ paths of a 14-letter time-inhomogeneous Markov chain with exact spacing $= 4$ everywhere and 3-letter slots (exercising both success and failure classes), confirming the exact joint formula, eq. (5) conditionally on every exterior configuration, exact independence of all 3 bridges across all $1{,}600$ pin classes ($1{,}024$ off-diagonal), and max bridge step probability $0.8909 \le 1 - \beta^2 = 0.99$.

#### 1.2 Unequal-Width Stopping Time & Replacing $V(0)$ by $Y$ (L57–75, L97–103)
- **Precision budget**: Inside $[0, \lfloor n/(8E) \rfloor - 1]$, $s + u \le E \lfloor n/(8E) \rfloor \le n/8$ and $w = m \le n/(8E) \le n/8$, so $n - s - u \ge \frac{7}{8} n \ge \frac{1}{4} n \ge 2w$ and $v' = n - s - u - w + j \ge w$ uniformly over every realization of $u$. Thus the Taylor remainder order satisfies $s + u + 2v' = n + (n - s - u - 2w) + 2j \ge n$.
- **Pointwise congruence**: Even though $u$ (and hence $v'$) depends on the free letters after slot $v$ in unequal-width alphabets, $v' \ge w$ holds deterministically for all realizations, so $X_{\rm fut} \equiv V(0) \pmod{p^w}$ and $Y := W_{\rm common}(X_{\rm fut}) \equiv W_{\rm common}(V(0)) \pmod{p^w}$. Cancelling the unit $\Lambda_{W_{\rm common}}(V(0))$ reduces $\Lambda_P(V(0)) \equiv \Lambda_{P'}(V(0)) \pmod{p^w}$ pointwise to $R(Y) \equiv 1 \pmod{p^w}$, where $R = \Lambda_{P_{\le v}}/\Lambda_{P'_{\le v}}$ depends only on $\Pi$ and free letters before $v$. Verified in `[T1c]` across $512$ unequal-width stopping configurations.
- **Ball-to-letter count (L32, L102)**: Two branches with disjoint image balls differ at valuation $\le E - 1$, so diverging at letter $k$ gives $v_p \le (k+1)E - 1$; hence a depth-$D$ ball forces exactly the first $\lfloor D/E \rfloor$ letters.
- **Minor expositional notes**:
  - At L81/104: if $m \ge 1$ is small enough that $N = 0$ ($m \le C_0/c_0$), (5) is not applied and (6) holds trivially by taking $C \ge e^{c C_0/c_0}$.
  - At L89–94: when $i_0 = 0$, $w_{\rm ext}$ starts with the pinned initial law $\pi_0(x_0)$ instead of a transition from the past; the disintegration is unchanged.
  - At L102: after slot $v$, only $r_v$ and the right endpoint $x_{i_1}$ (not the left endpoint $x_{i_0}$) appear, so the stated bound losing at most two endpoint pins is conservative.

#### 1.3 Sharpness (L114)
- In the 17-adic star system ($E=1$), placing isolated exceptions at $i_j = 2^{j+j_0}$ ($2^{j_0} > 4b$) and evaluating at $n = i_{j+1}$ puts $i_0, \dots, i_{j-3}$ (all but $3$ exceptions) together with their $b$-windows inside $[0, \lfloor n/8 \rfloor]$, giving $M(n) \asymp j$ while (15) gives $B_n^{(*)} \gg 2^{-(j+1)} \gg 2^{-M(n)}$.

---

### 2. Direction B — Chart Propagation, Carry-Matching & 17-adic Classification (L116–284, eqs. (7)–(17))

#### 2.1 Tree Propagation (7)–(9) & Carry-Matching Test (10)–(12)
- Formulas (7)–(8) follow directly from chain-rule expansion of $UP(x) = z + p^s\lambda H(x)$ and $D = HC_i^{-1}$.
- In (10)–(12), $2 T_{n,k} = \|\nu^{*k} - \tau_{p^{n-1}}\nu^{*k}\|_1$, whose Fourier transform is $\widehat\nu(h)^k(1 - e_p(h))$: this kills $p \mid h$ and multiplies primitive modes by a factor in $[2 s_p, 2]$. Thus $s_p b_*^k \le T_{n,k} \le (\sum_{p\nmid h} |\widehat\nu(h)|^{2k})^{1/2}$.
- Monotonicity $\sum_h |\widehat\nu(h)|^{2r} \le \sum_h |\widehat\mu(h)|^{2r}$ follows from $0 \le \nu \le \mu$ pointwise in the $r$-fold equal-sum count. Plugging R6-F (M) at $r_n = L\lceil \log((n+1)p^L)/(-\log\theta)\rceil$ gives $\sum_h |\widehat\mu(h)|^{2r_n} \le p^L(1 + \frac{1}{n+1})^n \le p^L e = C_0^2$, proving (12).
- Both directions of the $k = 2 r_n$ rate-class equivalence (L175) under $e \le C e^{-\delta n}$ check out: $(T_{n,2r_n}/C_0)^{1/r_n} \le B_n + e$ gives $I_{n,2r_n} \ge \frac{1}{2}\min(c,\delta)f(n) - O(1)$, and $B_n \le e + (T_{n,2r_n}/s_p)^{1/(2r_n)}$ gives the converse.
- Verified in `[T2a]` across $60$ resonant/Markov/pruned checks for $p=2,3,5$ plus a direct verification of R6-F (M) on an unequal-width ($E=2$) 3-branch Markov law at $p=2$.

#### 2.2 Long Affine-Run Rule (13)–(14) & 17-adic Full Classification (15)–(17)
- **Eq. (13)**: In the equal-orientation case ($1 \le v(\Delta) \le g$), dividing $F_1(Z)/F_2(Z+\Delta) - 1$ by $\Delta$ reduces mod $\pi$ to $-f'/f$ via integral Hasse derivatives (no $m!$ division), and every index $m > D_*$ has valuation $\ge v(\Delta) + (D_*+1)(g+1) > v(\Delta) + D_*(g+1) \ge q$, forcing $d \le D_*$. In the opposite-orientation case, $q \le D_*(g+1)$ and $d \le D_*$.
- **17-adic jet sharpness**: Exact $\mathbb Q[[Z]]$ computation confirms $\Phi(Z) = 1 - 3Z + 10Z^2 - 60Z^3 + 460Z^4 + O(Z^5)$ and $\Phi''/\Phi' = -20/3 + (680/9)Z - (25280/27)Z^2 + O(Z^3)$ with $17 \mid 680$, $17 \nmid 25280$. Although all $651$ test pairs in `verify_r7_f.py` had observed $d = 1$, `[T2b]` in `verify_r7_rt_f.py` constructs a Hensel-lifted admissible past $A(x) = x + (17c/2)x^2$ killing the $x^1$ ratio term mod $17^{10}$ and genuinely realizing $d = 2$ ($q = 7 \le 8$), confirming that $D_* = 2$ is sharp.
- **Markov survival & backward records (15)–(17)**:
  - For any separated schedule and positive time-varying Markov law, $A_{j+1} - A_j \in [-\log(1-\beta), -\log\beta]$ at exceptions and $0$ elsewhere. At a minimizing record $n$ of $A_l - \eta l$, every earlier exception $j < n$ satisfies $n - j \ge -\log(1-\beta)/\eta$, forcing $R_n/S_n \le C e^c \sum_{h \ge -\log(1-\beta)/\eta} e^{-(c-\eta)h} \le \kappa/2$ for fixed small $\eta$ independent of the schedule and law.
  - Every $n$ has a minimizing record $l \le n$ with $n - l \le A_n/\eta$, yielding Rajchman, power, doubling-clock equivalence, and the exact lower logarithmic exponent (17) ($\liminf A_n/f(n)$ in general).
  - Verified in `[T3]` against brute-force enumeration, exact trigonometric no-hit projection $\ge \kappa S_n$ at $n=6$, and $81$ minimizing records up to $N = 2500$ under wildly oscillating Markov transitions and bursty separated schedules.
  - **Minor expositional note (L271)**: In the Markov version of the reset estimate, runs are packed in the first $a-1$ letters with the $a$-th letter fixed as buffer; $a \le 1$ (bounded $N$) is absorbed into the constant $C$.

---

### 3. Direction C1 — Positive Characteristic $\mathbb F_q((t))$ (L285–415, eqs. (18)–(23))

#### 3.1 Short W-Gaps: Descent & Pole Comparison (L308–369, eqs. (19)–(20))
- **Translation-kernel descent**: $B_g(Z) = t^{S_g + q^g} A^{\circ g}(Z/t)$ satisfies the monic integral recurrence $B_{g+1}(Z) = B_g(Z)^q - t^{(q-1)e_g} B_g(Z)$ with $e_g = 1 + q + \dots + q^g$, reduces to $Z^{q^g}$, and satisfies $B_g(Z + t\lambda) = B_g(Z)$ for all $\lambda \in \Lambda = \ker(A^{\circ g})$. The affine $\mathbb F_p$-span condition guarantees W-differences generate all $q^g$ elements of $\Lambda$, forcing $F_b(Z) = h_b(B_g(Z))$ by degree $< q^g$ polynomial vanishing over $\operatorname{Frac}(\mathcal O[[Z]])$.
- **Pole order $\le 1$ at $\infty$ & full-degree necessity**: Under $\deg G_1 = \deg \bar G_1 = d_1$ and $p \nmid d_1$, every coefficient $y_l \in K_1$ of the lift $Y = \sum_{l\ge 0} t^l y_l$ solving $G_1(Y) = G_1(x)$ has pole order $\le 1$ at the chosen embedding $y_0 = \zeta x + O(1)$ ($\zeta \ne 1$), because all error terms at order $t^l$ have pole order $\le d_1$ while $\bar G_1'(y_0)$ has exact pole order $d_1 - 1$. In `[T4b]` we confirmed that dropping $\deg G_1 = \deg \bar G_1$ (e.g., $G_1(x) = (x^2 - x) + t x^3$ over $\mathbb F_3[[t]]$) causes the pole order of $y_1$ to jump to $2$, proving the full-degree hypothesis is essential.
- **Simple-pole exclusion in char $p$ (L362–366)**: Since $b$ is a simple root of $P = \bar G_0$, $P'(y) \ne 0$ in $k(x, y)$, so $k(x, y)/k(x)$ is separable. Differentiating $P(y) = \xi P(x)$ with $dy/dx = \xi$ (from (20)) yields the algebraic identity $P'(y) = P'(x)$ in $k(x, y)$. Every $k(x)$-conjugate $\tilde y \in k((1/x))$ therefore satisfies $P'(\tilde y) = P'(x)$ and $P(\tilde y) = \xi P(x)$, hence $d(\tilde y - \xi x)/dx = 0$; since $d(x^1)/dx = 1 \ne 0$ in char $p$, the simple-pole term $(\omega - \xi)x$ vanishes, leaving all conjugates bounded at $\infty$ and forcing $y - \xi x \in k$. (Minor expositional note: writing $P'(y) = P'(x)$ explicitly at L362 makes the conjugate-derivative step immediate.)
- **Verified in char $2$ with $G'' \equiv 0$**: `[T4a]` tests $G(x) = x^3 + 1$ (and $t$-perturbations) over $\mathbb F_4((t))$ with proper spanning subset $\{0,1,2\}$ for T-T and T-W-T, plus $G(x) = x + t x^2 + x^3 + x^4 + (1+t)x^5$ over $\mathbb F_2((t))$ for gaps $g = 0, 1, 2$; all exhibit explicit differential witnesses.

#### 3.2 Long W-Gaps & Completion of (18) (L370–415, eqs. (21)–(23))
- **Witness $E_F(Z,Y)$ & tie elimination**: $(f(Z)/f(0))^p = 1$ forces $f$ constant in the domain $\mathbb F_q[[Z]]$, so a mixed witness $[Z^j Y^h]\bar E_F \ne 0$ ($1 \le j, h \le D$) always exists and persists under $t\mathcal O$-translations. Pinning the first $\lfloor g/2 \rfloor$ W letters fixes $z_0$ and the translated template $F$ BEFORE identifying the at most $\binom{D}{2} < D^2$ bad tie valuations $d$, so pinning positions $d - 1$ introduces zero lookahead bias.
- **Valuation & degree-drop check in (23)**: Every surviving center satisfies $v(B_0) \ge 1 + \lfloor g/2 \rfloor > g/2$, so $(2D+1)v(B_0) > Dg$, forcing a witness of order $\le Dg$ at some index $m_0 \le 3D$ after translating by $B_0$. After dilation by $t^{g+1}$, every index $m \ge 4D+1$ has valuation $\ge (4D+1)(g+1) = Dg + 3D(g+1) + (D + g + 1) > q$, proving $q \le Dg + 3D(g+1)$ and $d(R_{\rm run}) \le 4D$. Verified in `[T4c]` on a char-2 template engineered with two simultaneous tie cancellations ($d = 6, 8$).
- **Completion of (18) & All-W obstruction**:
  - Case 1 (long runs $g \ge G_* = 4D^2+4$ cover $\ge (a-1)/4$): greedy packing leaves $\ge g/4$ hidden letters per selected run, and (23) + (14) + (4) yields power decay (including for a single T followed by all W's).
  - Case 2 (otherwise): the ordered list $(i, t_1, \dots, t_r)$ has $r \ge \frac{3(a-1)}{4G_*} - 1$ T's in $[i+1, i+a-1]$ and at most $\frac{a-1}{4G_*}$ long runs. Discarding the single boundary pair $(i, t_1)$ leaves $\ge \frac{a-1}{2G_*} - 2$ short-gap T-pairs strictly inside $[i+1, i+a-1]$, so pigeonholing one gap length $g_0 < G_*$ and applying (6) in the residual interval yields (18). (Minor expositional note: explicitly discarding $(i, t_1)$ keeps all defect slots strictly inside the residual interval.)
  - `[T4c]` independently verifies both the all-W obstruction over $\mathbb F_4((t))$ (exact modulus $1/3$ on the proper spanning subset $\{0,1,2\}$) and a deficient-span counterexample ($G(x) = x^5 + x^4 + x^3 + x$ over $\mathbb F_4((t))$ with roots $\{0,1\}$, where $B_n = 1$ for all $n$).

---

## Independent Verification Runs

- **Author script**: `python3 -B theory-exploration/round7/r7-F/verify_r7_f.py` — **exit 0** (all assertions passed; outputs match `report.md` L421–424).
- **Red-team adversarial script**: `python3 -B theory-exploration/round7/r7-redteam/verify_r7_rt_f.py` — **exit 0**:
  - `[T1]` Exact 14-letter spacing-4 coupled disintegration (1,600 pins, 1,024 off-diag, max bridge step $0.8909 \le 0.99$).
  - `[T1b]` Eq. (3) divided-difference ball bound ($\mathbb Z_3$ critical & $\mathbb F_3[[t]]$ $R' \equiv 0$).
  - `[T1c]` Unequal-width $V(0) \to Y$ stopping congruence across 512 configurations.
  - `[T2a]` Carry-matching (10)–(12) across 60 resonant/Markov/pruned tests ($p=2,3,5$) + unequal-width R6-F (M).
  - `[T2b]` Exact $\mathbb Q[[Z]]$ 17-adic jets + Hensel-lifted adversarial past realizing $d=2$ ($q=7$) + degenerate opposite-orientation $\Delta=0$.
  - `[T3]` Wildly oscillating 17-adic Markov survival recursion vs brute force, exact trigonometric projection at $n=6$, and 81 backward records up to $N=2500$.
  - `[T4a]` Char 2 ($G'' \equiv 0$) over $\mathbb F_4((t))$ ($d=3$, T-T & T-W-T, descent $B_1$) and $\mathbb F_2((t))$ ($d=5$, gaps $0..2$).
  - `[T4b]` Pole order at $\infty$: full-degree tame $\le 1$ vs degree-drop counterexample ($y_1$ pole $= 2$).
  - `[T4c]` Char-2 multi-tie template ($d \in \{6, 8\}$, 10 good checks), all-W $\mathbb F_4((t))$ exact modulus $1/3$, and deficient-span counterexample ($B_n = 1$).
