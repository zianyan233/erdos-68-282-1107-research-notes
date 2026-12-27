SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R12-RT-O · Hostile Mathematical Red-Team Audit of R12-O

**Target audited (read-only):**
- `theory-exploration/round12/r12-O/report.md` (367 lines)
- `theory-exploration/round12/r12-O/verify_r12_o.py` (312 lines)

**Independent verifier:** `theory-exploration/round12/r12-redteam/verify_r12_rt_o.py` (standard library only, exact integer/`Fraction` arithmetic, exit code `0` under `python3 -B`).

## Overall Verdict: **DOWNGRADE** (Conditional-Status Downgrade Required; Minor `FIXABLE` Items; Zero `BROKEN` Proofs)

1. **Mandatory Downgrade (`ES` External Dependency — Probe 0):** Every claim in `r12-O/report.md` relying on external input `ES` (`EffectiveSubspace.lean`, Alpöge Dec 2026) — namely Executive Summary item B (L9), the final sentence of Executive Summary item D (L11, which omits even mentioning `ES`), B1 eq. (8) (L139–L144), B2 eq. (9) and controlled growing menus (L148–L168), B3 eq. (10) and multivariate/cluster extensions (L174–L182), D1 base-mass / radical / $\omega$-count bounds (L234–L238, L252), D2 changing-support eq. (15) radical bound (L275), and the `ES` clauses of Section E Tiers 3–4 (L350–L351) — **MUST be downgraded from `[PROVED — PAPER] (using ES)` (or bare `[PROVED — PAPER]`) to `[CONDITIONAL — ES]`**.
2. **Internal Conditional Soundness:** Assuming eq. (7) as an external black box, every algebraic and analytic deduction inside B1–B3 and D1–D2 **STANDS** without fatal error.
3. **Unconditional Core Soundness:** All `ES`-free mathematical arguments — Section 0 recurrence/asymptotics eqs. (1)–(2), Section A1–A3 (finite selector, vanishing carry eq. (5), missing-prime unit test, joint integer ledger eq. (6), exterior lap displacement for $p \notin \{3, 271\}$, probabilistic 6-window spike & small-target union bound), Section C (3-phase eventual anomaly `{1, 2, 3}`, dyadic no-return eq. (12) including the "two at four" reset, A1 coupling), Section D1 defect inventory eq. (13), Section D2 fee budget eq. (14) and Bilu fixed-support eq. (15), Section D3 5-prime high-head arbitrary-power lifting & real placement eq. (16), and Section D4 exterior comparison eq. (17) & common cube lag `121968310254178093655040` — **STAND** mathematically.
4. **Minor `FIXABLE` Discrepancies Found:**
   - **§0 L37 (`verify_r12_o.py` L89):** Claims "At 11 the initial two rows have **the** simple entrance $9 \mapsto 6 \bmod 11$", omitting the second simple entrance $2 \mapsto 6 \bmod 11$ ($D_0 \equiv 4, D_1 \equiv 6 \not\equiv 0 \pmod{11}$, bijective onto $\mathbb{Z}/11\mathbb{Z}$).
   - **`verify_r12_o.py` L117–L135 (Eq. (3) 2D-square shortcut bug):** Tests only the 1D dyadic slice $t = 0, s = 10$ (`w >> 10`) on `cuts[:7]` at $C = 14$. Under the literal 2D square $0 \le s, t \le 10$ of eq. (3), cut $i = 0$ ($L_0 = 14$) is **not quiet**: it has **38 violations at $q = 11$** and **35 violations at $q = 13$** because $u_0 \approx 2.43 \times 10^{10} > (2q)^{14-10}$. Cuts $i = 1, \dots, 6$ pass the full 2D square (and $i = 0$ passes once $C \ge 20$).
   - **Verifier coverage gaps:** `verify_r12_o.py` omits testing failure of $2f + v_p(s)$ at excluded primes $p \in \{3, 271\}$ and unit multipliers $u \ne 2$, does not trace the full post-reset dyadic chain ($3 \to 5 \to 7 \to 1 \to 3$) exhaustively mod 64/128/256, does not verify arbitrary-power Hensel lifting at $p^h$ for $S_*$ or recurrence (17), and relies on 3-jet truncation for pilot primes rather than direct modular orbit iteration.

---

## Probe 0 · Critical Audit of External Input `ES` & Internal Steps of B1–B3, D1–D2

### 0.1 Status Violation: Mandatory Downgrade to `[CONDITIONAL — ES]`

- **Provenance & Unverified Status:** `ES` (`EffectiveSubspace.lean`, Alpöge Dec 2026, cited L126) originates from a December 2026 AI-assisted Lean release. The cited `EffectiveSubspace.lean` file is a `statements_only` challenge containing a `sorry` placeholder; the externally hosted MIT kernel-check logs have **not** been refereed by the mathematical community and have **not** been independently re-checked or kernel-verified inside this repository (as `report.md` itself concedes at L126 and L357).
- **Extraordinary Strength of Eq. (7):** As stated in L128–L137, eq. (7) in dimension 2 over $\mathbb{Q}$ directly implies an **effective $abc$ conjecture** (invoked verbatim in D2 L275), and over Galois splitting fields $E/\mathbb{Q}$ implies an **effective Roth / Ridout theorem** (invoked in B1 eq. (8)). Claiming `[PROVED — PAPER] (using ES)` for deductions from an unrefereed, locally unverified claim settling effective Roth and effective $abc$ violates mathematical proof-status honesty.
- **Internal Tag Contradiction:** L170 explicitly acknowledges `**[CONDITIONAL] Dependency boundary.** If ES is not admitted, the moving-field/prime conclusions using it are conditional on the precise implication (7).` Despite L170, L9, L139, L148, L174, L234, L275, and L350–L351 retain `[PROVED — PAPER]`, and **L11 (Executive Summary D)** states `"A separate radical test excludes power-fast saturation on thin supports"` under a bare `[PROVED — PAPER]` header without even noting `ES`.
- **Required Action:** Re-tag L9, L11 (split the radical test), L139, L148, L174, L234 (split base-mass/radical/$\omega$ from unconditional eq. (13)), L275, and the `ES` clauses in Section E Tiers 3–4 (L350–L351) as **`[CONDITIONAL — ES]`**.

### 0.2 Internal Algebraic & Analytic Audit Assuming Eq. (7)

Assuming eq. (7) holds as stated, every internal step was checked adversarially:

1. **B1 eq. (8) — Multiplicity, Norm Normalization, and Galois Stability (L139–L144): `STAND` (conditional on ES).**
   - For $x = (X, 1)$ with $X \in \mathbb{Z}_{>1}$, $h(x) = \log X$. For $L = (1, -\beta)$, prepending $1$ gives projective height $h(1, 1, -\beta) = h(\beta)$. All chosen frames $(X_1 - \beta X_2, X_2)$ and $(X_1, X_2)$ have determinant $1$.
   - At $v \mid \infty$ with multiplicity $n_v$ ($\sum_{v \mid \infty} n_v = e$), $\prod_{v \mid \infty} (|X|_v |1|_v / \|x\|_v^2)^{n_v} = X^{-e} = \exp(-e \log X)$.
   - At finite places $\mathfrak{p} \mid p$ with ramification $e_{\mathfrak{p}}$, inertia $f_{\mathfrak{p}}$, Mathlib norm $|y|_{\mathfrak{p}} = (N\mathfrak{p})^{-\operatorname{ord}_{\mathfrak{p}}(y)} = p^{-f_{\mathfrak{p}} \operatorname{ord}_{\mathfrak{p}}(y)}$, and normalized valuation $v_{\mathfrak{p}}'(y) = \operatorname{ord}_{\mathfrak{p}}(y)/e_{\mathfrak{p}}$ ($v_{\mathfrak{p}}'(p) = 1$), we have $|X - \beta|_{\mathfrak{p}} = \exp(-e_{\mathfrak{p}} f_{\mathfrak{p}} v_{\mathfrak{p}}'(X - \beta) \log p)$.
   - Because $\mathcal{R}$ is Galois-stable over $\mathbb{Q}$, $E = \mathbb{Q}(\mathcal{R})$ is Galois over $\mathbb{Q}$, $\operatorname{Gal}(E/\mathbb{Q})$ acts transitively on $\{\mathfrak{p} \mid p\}$, and $\sigma(X) = X$, so $M_p = \max_{\beta \in \mathcal{R}} v_{\mathfrak{p}}'^+(X - \beta)$ is identical across all $\mathfrak{p} \mid p$. Summing $\sum_{\mathfrak{p} \mid p} e_{\mathfrak{p}} f_{\mathfrak{p}} = e$ yields total finite product $\le \exp(-e \sum_{p \in P} M_p \log p)$ (choosing $(X_1, X_2)$ when $M_p = 0$ gives $|X|_{\mathfrak{p}} \le 1$).
   - Place cost satisfies $\sum_{v \in T} \log N\mathfrak{p}_v = \sum_{p \in P} (\sum_{\mathfrak{p} \mid p} f_{\mathfrak{p}}) \log p \le e \sum_{p \in P} \log p$.
   - Any orthogonal vector to $(X, 1)$ is proportional to $(1, -X)$ of height $\log X$. Even at minimal $(R=0, e=1, t=0)$, $\log_2 \mathcal{B} = 48^{76} \cdot 2^{14} > 10^{130}$, so the height hypothesis of (7) forces $\log X > 144(1 + h_L)$ (and automatically excludes $X \in \mathcal{R}$). Contradiction if (8) fails.
2. **B2 eq. (9) — Critical Escape, Discriminant Bound, and All-Pairs Error (L148–L166): `STAND` (conditional on ES).**
   - **Critical escape & multiplicity $\le 2$ (L158):** At $X_c = -r_t/2$, $y_1 = -r_t^2 / (4 a_t g_t)$. Since $a_t \ge 2$ on an infinite orbit and $(a_t, r_t) = (a_t, g_t) = 1$, picking $p \mid a_t$ gives $v_p(y_1) \le -1$ (for odd $p$) or $v_2(y_1) \le -3$ (for $p = 2$). Under $F_u(Y) = Y(Y+r_u)/(a_u g_u)$ with $r_u \in \mathbb{Z}_{>0}$, negative valuation evolves via $w \mapsto 2w - v_p(a_u g_u) \le 2w$, precluding $-r_u/2$ ($v_p \ge 0$ or $v_2 \ge -1$) and $-r_u$ ($v_p \ge 0$). Thus $P'(x_0)$ has at most a simple zero, so every finite root of $P - \alpha$ has multiplicity $\le 2$, and every root of cleared $Q(X) = D_k^d A_i(P(X))$ has multiplicity $\le 2d$. Verified on 40 multi-step exact `Fraction` orbits in `verify_r12_rt_o.py`.
   - **Root height & discriminant bound (L160, L168):** For degree-$m$ integer polynomial $Q$ with leading coeff $l$ and log coeff size $L \ge 0$, $l\beta \in \mathcal{O}_E$ has conjugates $\le |l| + e^L \le 2 e^L \le 2 e^{2L}$ and $h(\beta) \le L + \log 2$. On $\{0, \dots, e^2\}^r$, each of the $\binom{e}{2} < e^2 < e^2 + 1$ embedding-collision hyperplanes covers at most $(e^2+1)^{r-1}$ points, yielding an integral primitive element $\theta = \sum c_j l\beta_j$ with $|\sigma_a(\theta) - \sigma_b(\theta)| \le 4 m e^2 e^{2L}$. By the index formula, $\log |\operatorname{disc} E| \le e(e-1) \log(4 m e^2 e^{2L}) = O(e^2(1 + L + \log(m e^2)))$.
   - **All-pairs ultrametric error & Gauss lemma (L162–L166):** For distinct roots $\beta, \gamma \in \mathcal{R}$ and any choice of $\mathfrak{p} \mid p$, $v_{\mathfrak{p}}'^+(\beta - \gamma) \log p = \frac{1}{e_{\mathfrak{p}}} \operatorname{ord}_{\mathfrak{p}}^+(\beta - \gamma) \log p \le f_{\mathfrak{p}} \operatorname{ord}_{\mathfrak{p}}^+(\beta - \gamma) \log p$; summing over all finite places gives $\le e \cdot h(\beta - \gamma) = O(e(1+L))$, and over $\le m^2$ pairs gives $O(m^2 e(1+L))$. Using eq. (8) with $t = 0$ gives $\le 4d H_{i-k} + o_{k,d}(H_i)$; taking $\limsup_{i \to \infty}$ at fixed $k$ then $k \to \infty$ avoids any moving-depth qualitative fallacy. For the second conclusion of (9), by Gauss's lemma $\sum_j v_p^+(b_i - \alpha_j) \le v_p(A_i(b_i))$ directly (the height bound in L166 is also valid).
3. **B2 Controlled Growing Menus (L168): `STAND` (conditional on ES).**
   - With $d_i \le \sqrt{\log(i+2)}$, fixed $k$, $m \le 2^k d_i$, $R \le m + 2$, $e \le m!$, we have $\log(m!) \le m \log m = O_k(\sqrt{\log i} \log\log i) = o(\log i)$, so $e = i^{o(1)}$ and $\log_2 \mathcal{B}(R, e, 0) = (16(R+3))^{76} (e+1)^7 (1+\lfloor\log_2(e+1)\rfloor)^7 = i^{o(1)}$. Thus $\mathcal{B} = 2^{i^{o(1)}}$, and the full RHS of (7) is $2^{(1-\sigma)i + i^{o(1)}} = o_k(H_{i-k})$. (Verified in `verify_r12_rt_o.py`: the exact rational upper bound on $\log_2(\log_2 \mathcal{B}) / \log_2 i$ decreases strictly and drops to $10835/65536$ for $k=1$ and $374147/1048576$ for $k=2$ by $\log_2 i = 2^{20}$.)
   - Crucially, the growing menu is stated only for the **second** sum of (9), where factoring $P - \alpha$ keeps multiplicity $\le 2$ independent of $d_i$. (Minor harmless conservatism at L168: $N_k(X)$ is monic, so $P$'s leading coeff $1/D_k$ has valuation $-v_p(D_k) \le 0$ and zero positive-order cost.)
4. **B3 eq. (10) & Multivariate Cluster Extensions (L174–L182): `STAND` (conditional on ES).**
   - Subsequence dichotomy in eq. (10) (L178): growing lag $i - j \to \infty$ gives $H_j = o(H_i)$ so $A_i(T) = T - b_j$ applies at $i$; bounded lag passes to fixed $m = i - j$ and applies (9) at $j$ to cleared $N_m(T) - D_m T$ (degree $2^m$, log coeff $O_m(i+1) = o(H_j)$, $H_j \asymp_m H_i$, clearing positive integer $D_m$ only increases $v_p$).
   - Multivariate cluster polynomial (L180): splitting off the latest bounded-lag cluster leaves either identically zero value (excluded), a nonzero constant of log size $o(H_i)$ (size bound), or a nonconstant univariate polynomial at the cluster start (apply (9)). The induction for nonvanishing under pairwise gaps $\to \infty$ with coeff height $o(H_{j_1})$ is exact via Cauchy's root bound.
   - Consequence for eq. (6) (L182): $P_i = S \cup \{p : p \mid B\}$ has $\sum_{P_i} \log p \le \log 286 + H_j = o(H_i)$ when $i - j \to \infty$.
5. **D1 Radical Positive-Proportion Contradiction & Base Mass (L234–L252): `DOWNGRADE` to `[CONDITIONAL — ES]` (internal steps `STAND`).**
   - Defect recurrence $V_{j+1} b_{j+1} - U_{j+1} = D_j^2$, propagation $V_{t+1} b_{t+1} - U_{t+1} = (V_t b_t - U_t)(V_t b_t + U_t + r_t V_t)$, nonvanishing of $2U_t + r_t V_t$ and $U_t + r_t V_t$, and inventory log bound eq. (13) (L248) $\ll (i+1) 2^{i/2} + (T_i+1)^2 2^L = O(2^{(5/6)i}) = o(H_i)$ are **unconditionally valid** (verified on 55 exact pairs on the 11-step `SEED` orbit).
   - Full-power $P_i$-discard via (9) and the radical contradiction (L252) — if $\log \operatorname{rad}(n_{i_r}^{\mathrm{ret}}) = o(H_{i_r})$ on a subsequence, append its primes to $P_{i_r}$ (allowed since (9) requires no independence of $P_i$ from $b_i$) and reapply (9) to contradict $\log n_i = H_i + O(i+1)$ — is logically valid **assuming (9)**, yielding $\log \operatorname{rad} \gg H_i$ (with orbit-dependent constant) and $\omega(\prod_{i<N} n_i D_i) \ge 2N - O(1)$.
6. **D2 Changing-Support Eq. (15) Radical Bound (L275): `DOWNGRADE` to `[CONDITIONAL — ES]` (internal steps `STAND`).**
   - Exact frame calculation: $c = (2a_i, r_i) \le 2$, $x = 2a_i/c$, $y = r_i/c$, $0 < y < x$, $(x,y) = 1$, $T = \{p \mid xy\} \subseteq \{2\} \cup \{p \mid a_i g_i a_{i+1}\}$. Product at $\infty$ and $T$ is $\frac{(x-y)y}{x^2} \cdot \frac{1}{xy} = \frac{x-y}{x^3} \le x^{-(2+\epsilon)}$. Taking $1/(t+1) < \epsilon$ in eq. (7) forces the height test to fail for $x > e^{144}$, giving $\log \operatorname{rad}(a_i g_i a_{i+1}) \gg_\epsilon \log a_i$ (and $\sum_{i \le N} \log \operatorname{rad}(a_i) \gg_\epsilon N^2$ under $\liminf a_i / 2^i > 0$ and positive lower density of power-close deficits).

---

## Probe 1 · Audit of Section 0 & Section A (`A1–A3`)

1. **Section 0 Local Data (L32–L39) — `FIXABLE` minor omission:**
   - All four 4-row odd blocks `(11,2): 4,5`, `(11,6): 1,3,6,8` (singular `10 -> 7`), `(13,0): 4,11`, `(13,4): 6,9`, and dyadic pairs (`1,7 mod 8` for $R=8$; `7,9 mod 16` for $R=16$) and secant losses (`1` digit per odd 4-block, `v_2(R)-1` per dyadic pair, `3+3+2+2 = 10` bits per dyadic lap) were independently verified.
   - **Omission at L37 (`verify_r12_o.py` L89):** L37 writes `"At 11 the initial two rows have the simple entrance 9 -> 6 mod 11"`. Exact enumeration finds **two** simple entrances: $b_0 \equiv 2 \pmod{11}$ ($D_0 \equiv 4, D_1 \equiv 6 \not\equiv 0 \pmod{11}$) and $b_0 \equiv 9 \pmod{11}$ ($D_0 \equiv 7, D_1 \equiv 6$). Both map bijectively onto $\mathbb{Z}/11\mathbb{Z}$. Fixable wording change ("a simple entrance" / "simple entrances $2, 9 \mapsto 6$").
2. **A1 Finite Scan, Vanishing Carry (5), Integrality, and Missing-Prime Test (L45–L83) — `STAND` (paper) / `FIXABLE` (verifier):**
   - Exact circle identity: for $x = [u_i]_{(2q)^n}/(2q)^n$ and $m = (2q)^n / (2^s q^t)$, $\{2^s q^t x\} = [u_i]_m / m$ identically, so $\rho_m(u_i) \le K \iff \{2^s q^t x\} \notin (1-1/K, 1)$.
   - Constructive selection of $(D_*, W)$ terminates via Furstenberg's $\times 2, \times q$ theorem (closed proper invariant set $X_\infty$ is finite rational) + compactness + exact rational endpoint inclusion tests. Exact interval pullback confirms $K=4/3, D_*=1, W=10$ contracts to $X_{10} = [0, 1/4096] \subset [0, 1/1000)$.
   - Eq. (4) & (5) (L65–L75): $(1 + 2q)\delta \in \{23/1000, 27/1000\} < 1$ forces $Y_{L_i} = \dots = Y_{2L_i}$, and the exact carry bound is $|a_i D_* Z_{i+1} - Z_i(Z_i + r_i D_*)| < (0.16 + 0.0001 + 0.16) M_i^2 = 0.3201 M_i^2 < M_i^2$, forcing exact vanishing (5).
   - Integrality of $z_i = Z_i / D_*$ (negative $v_p$ at least doubles), precision-loss uniqueness ($2$ digits/lap at $11, 13$ and $10$ bits/lap at $2$, verified exactly over `Fraction`), and strict increase of $z_i/a_i$ even from negative $z_i$ ($\Delta(z_i/a_i) = z_i^2/(a_i r_i) \ge 1/208 > 1/(2\cdot 16^2)$, since $z_i \ne 0$ by unitness) all hold (L77).
   - Missing-prime unit test (Consequence 2, L82): First positivity at missing odd $p$ cannot occur on the incoming row to a $p$-head (since $p \mid r$ there); once positive at a non-$p$-head, $v_p$ persists, gains $\ge 1$ entering a $p$-head, and loses $1$ departing, so it never returns to $0$. Infinitely many $p \nmid z_i$ therefore force eventual units and an ordinary tail.
   - **Verifier bug (`verify_r12_o.py` L117–L135, `FIXABLE`):** `scanner_and_transport()` checks only `t = 0, s = 10` (`w >> 10`) on `cuts[:7]` with `C = 14`. Under the literal 2D square $0 \le s, t \le 10$ of eq. (3), cut $i = 0$ fails **38 times for $q = 11$** (e.g., $s=0, t=8 \implies \rho_m \approx 6.13 > 4/3$) and **35 times for $q = 13$** (e.g., $s=0, t=9 \implies \rho_m \approx 148.8 > 4/3$). Cuts $i = 1, \dots, 6$ satisfy the full 2D square (and $C = 20$ satisfies $i = 0$ as well).
3. **A2 Joint Integer Ledger (6) & Exterior Lap Displacement (L87–L106) — `STAND`:**
   - Eq. (6) (L89–L95) holds cleanly with $m$ the lcm active modulus (no 2-overlap), $(m, G) = 1$, and $w = a_i N_i - a_j N_j - d$.
   - Exact `Fraction` Taylor expansion confirms $P_{\text{start}}(X) = X + c_2 X^2 + c_3 X^3 + \cdots$ with $c_2 = \frac{2439}{286 a_{\text{start}}}$, $2439 = 3^2 \cdot 271$, $v_3(c_2) = 2$, $v_{271}(c_2) = 1$, and $v_3(c_3) = v_{271}(c_3) = 0$ at all 8 phases (L97–L106).
   - Verified $v_p(b_{j+8s} - B) = 2f + v_p(s)$ across 60,144 checks ($p \in \{5,7,17,19,23\}$, $u \in \{1,2,3\}$, $f \in \{1,2\}$, all 8 phases, $s \le p^2$). Notice the proof uses $p \mid \sum_{t=0}^{p-1} t$, valid because $p \mid B$ is odd.
   - **Explicit failure at excluded primes $p = 3$ and $p = 271$ (proving exclusion is sharp):**
     - At $p = 3$: $f=1$ gives $v_3 = 3 \ne 2$ (cubic term dominates); $f=2$ hits $v_3(c_2 B^2) = v_3(c_3 B^3) = 6$ with phase-dependent cancellation ($B = 9$ gives $v_3 = 7$ at phase 0 and $v_3 = 8$ at phase 1, vs $2f = 4$); $f=3$ gives $v_3 = 8 = 2f+2 \ne 6$.
     - At $p = 271$: $f=1$ gives $v_{271}(c_2 B^2) = v_{271}(c_3 B^3) = 3$ (generic $v_{271} = 3 \ne 2$, and exact cancelling residue $u_* = 31 \bmod 271$ at phase 0 gives $v_{271} = 4$); $f=2$ gives $v_{271} = 5 = 2f+1 \ne 4$.
4. **A3 Probabilistic 6-Window Spike & Small-Target Union Bound (L110–L118) — `STAND`:**
   - Disk probabilities $c \cdot 2^{-l/4}$ (at $q$) and $c \cdot 2^{-l/8}$ (at $2$) are valid (indeed conservative: a 4-row odd block loses only 1 digit total, giving $c \cdot 2^{-l}$, and a 2-row dyadic pair loses $\le 3$ bits, giving $c \cdot 2^{-l/3}$). Ultrametric pairing handles algebraic centers in $\overline{\mathbb{Q}}_p$.
   - Across 6 consecutive quiet windows $i, \dots, i+5$, $M_{i+5}^2 = (2q)^{64 L_i}$, giving probability $O_{q,K}((2q)^{L_i} 2^{-16 L_i})$ with $2q \le 26 < 65536 = 2^{16}$, doubly-exponentially summable (in fact 5 windows already suffice since $2^8 = 256 > 26$).
   - Root count $d(2\exp(\eta 2^i) + 1)^{d+1}$ and growing-degree log count $O(\sqrt{\log(i+2)} \cdot 2^{(1-\sigma)i}) = o(2^i)$ both yield summable Borel–Cantelli union bounds.

---

## Probe 2 · Audit of Section C (3-Phase Eventual Anomaly & Dyadic No-Return)

- **Eq. (11) & Regime Table (L188–L203): `STAND`.** Prime-to-$S$ denominator stays $1$; $R_i = (1 + r_i/z_i) \prod_{p \in S} p^{2 h_p - h'_p}$ holds identically (verified on 140 exact `Fraction` rows over 14 seeds $> 24$). Odd-prime classification U/N/P is exhaustive and exact.
- **Dyadic No-Return Eq. (12) & Exhaustive "Two at Four" Reset Audit (L205–L218): `STAND`.**
  - Independently verified eq. (12) across all $4 \times 6 \times 64 = 1536$ exact cases (phases $\{1,3,5,7\}$, $w \in \{1,\dots,6\}$, all odd $u \bmod 128$): **every** positive $w$ resolves to either N ($< 0$) or frozen P ($\ge 5$) within at most 6 pairs.
  - Exhaustive audit of **"two at four"** ($z = 4u$ at phases 1 and 3) across all 128 odd residues $u \in \{1, 3, \dots, 255\} \bmod 256$ (covering mod 16, 32, 64, 128, 256):
    - Every odd $u$ produces $z'' \equiv 5c/a \equiv 3 \pmod 8$ at both phases 1 and 3 (since $u(u+4) \equiv 5 \pmod 8$).
    - Phase 1 $\to$ phase 3 ($x \equiv 3 \bmod 8$): $x(x+16) + 13\cdot 11 \equiv 8 \pmod{16}$, so **100% escape** to $v_2 = -1$ at phase 5.
    - Phase 3 $\to$ phase 5 ($x \equiv 3 \bmod 8$): $x(x+8) + 11\cdot 13 \equiv 0 \pmod{16}$, so **100% enter positive order** $w_7 \ge 1$ at phase 7 (realizing $w_7 \in \{1, 2, 3, 4, 5, 6, 7, 11\}$ across odd $u \bmod 256$). At phase 7 ($e=3$) followed by phase 1 ($e=4$): $w_7 = 1 \implies w_1 = -1$ (escape); $w_7 = 2 \implies w_1 = 1 \implies w_3 = -2$ (escape); $w_7 = 3 \implies w_1 \ge 4 \implies w_3 \ge 5$ (frozen P); $w_7 = 4 \implies w_1 = 4 \implies w_3 \ge 5$ (frozen P); $w_7 \ge 5 \implies$ frozen P.
  - Exhaustive check of initial even-phase 0 ($w_0 \in [-2, 5]$, odd $u \bmod 64$) confirms no missed entry channel.
- **3-Phase Eventual Anomaly `{1, 2, 3}` & A1 Coupling (L220–L228): `STAND`.**
  - Exhaustive check across 512 formal regime combinations confirms $E_{p,i} \ge 0$ everywhere; outside UUU, $\max_{j \in \{1,2,3\}} \prod p^{E_{p,j}} \ge 11$ (specifically $\ge 16$ at phase 2 if 2 is N/P; $\ge 11$ at phase 1 if 11 is N/P; $\ge 13$ at phase 3 if 13 is N/P), and $1 + r_i/z_i > 1$ gives strict $R_i > 11$.
  - A1 coupling (L226): Since the reconstructed orbit $z_i$ is integral, missing odd $p$ is in U or P; in P, every late $p$-head has $E_{p,i} = w_p + 2 \ge 3$, forcing $R_i > p^3 \ge 1331 > 11$. Infinitely many $R_i \le 11$ on the missing head phase (computed with that reconstruction) force UUU and L4.

---

## Probe 3 · Audit of Section D (`D2–D4`)

1. **D2 Fee Budget Eq. (14) & Unit-Hit Identity (L256–L267) — `STAND`:**
   - Unequal orders $(E, f)$ yield $E' = \max(E, f)$; drops $E' < E$ require $f = E$ and cost $v_p(g_t) = 2E - E' \ge 2(E - E')$ at cuts where $v_p(r_t) > E$ (so $v_p(D_t) = E$ for odd $p$); relative critical hits $v_p(D_t) > E > 0$ at odd $p$ force $v_p(r_t) = E$, $E' = E$, and cost $v_p(g_t) = E$ at disjoint cuts. Thus $J^2 \prod_{p \text{ odd}} p^{T_p^*} \mid \prod_{u \le t < v} g_t < 2^{v-u} a_u / a_v$ (strict inequality for $v > u$).
   - Unit-hit identity $D_i^2 + 4 a_i g_i r_{i+1} - r_i^2 = 4 a_i g_i (b_{i+1} + r_{i+1})$ holds identically, and $p \nmid a_i$ is automatic (since $D_i = b_i + a_i n_i$ and $(a_i, b_i) = 1$). Verified across 55 fee-bearing odd-greedy segments (15 fee events, 20 unit hits).
2. **D2 Bilu Fixed-Support Eq. (15) (L269–L273) — `STAND` (Unconditional):**
   - For fixed finite prime support $S_0$ ($S' = S_0 \cup \{2\}$), $x = 2a_i/c$, $y = r_i/c$, the unnormalized product $(x-y)y/(xy) = (x-y)/x = \frac{2a_i - r_i}{2a_i} \le 2^{\epsilon - 1} x^{-\epsilon} < x^{-\epsilon}$ triggers Bilu Theorem 2.3 (Schmidt's Subspace Theorem in $\mathbb{Q}^2$), yielding finitely many lines and at most one positive primitive $(x, y)$ per line. Completely independent of `ES`.
3. **D3 5-Prime High-Head Construction Eq. (16) (L279–L310) — `STAND`:**
   - Support disjointness ($\{2,3\} \cap \{11,13,17\} = \emptyset$) and mod-$11, 13, 8, 3$ congruences follow from $60 = \operatorname{lcm}(2,4,10,12) \mid T$; mod-17 quadratic-residue property follows from $\left(\frac{2}{17}\right) = \left(\frac{-1}{17}\right) = 1$ and $2 \mid T$.
   - **Arbitrary-power Hensel lifting & bijectivity:** Independently verified across 44 exact high-power tests covering all 5 primes ($p = 2: h \in \{3,4,7,10\}$; $p = 3: h \in \{2,5,8\}$; $p = 11, 13: h \in \{1,3,5\}$; $p = 17: h \in \{2,4\}$), including the exact equivalence $x(x+B) \equiv a(B-c) \pmod{2^{h+1}} \iff x^2 \equiv -ac \pmod{2^{h+1}}$ (difference $(x-a)B$ divisible by $2^{h+1}$ since $x, a$ are odd).
   - **Real placement ($a_{i+1}/a_i \to 2^-$):** One-sided Kronecker net argument for the four multiplicatively independent pairs $(P, Q)$ is rigorous; independently constructed concrete exact-$T=60$ eq. (16) periodic (100,000-bit) and rising (200,000-bit, $1.6 \le a_{i+1}/a_i < 1.99$) words using exact integer arithmetic only.
4. **D4 Exterior Comparison Eq. (17) & Common Cube Lag (L314–L342) — `STAND`:**
   - With $T = \operatorname{lcm}(60, \{p^3(p-1) : p \in P_*\})$, $a_i \equiv O_{i \bmod 8} \pmod{p^4}$ holds identically for every nonperiodic growing $(m_i, n_i)$ profile.
   - Recurrence (17) with $4 \cdot 3 \cdot 11 \cdot 13 \cdot 17 \mid V_0$ preserves $\gcd(U_i, V_i) = 1$, $S_*$-unitness of $U_i, N_i$, pairwise coprimality of $N_i$, and exact exterior derivative valuation $v_2(2U_i + r_i V_i) = 1$ (explaining the derivative content $(2U_i + r_i V_i)/2$ on even heads vs $2U_i + r_i V_i$ on odd heads).
   - **Direct-orbit verification of pilot primes (no 3-jet truncation):**
     - $p = 197$: full 88,256-step mod-$197^4$ orbit confirms `hits=[7], mu=14, ell=16, d=28`, $v_{197}(\Delta_\ell) = 1$, $v_{197}(\Delta_{\ell d}) = 2$, $v_{197}(\Delta_{\ell d p}) = 3$, and no earlier phase-preserving cube return.
     - $p = 8941$: direct 2,288,640-step mod-$8941^3$ orbit confirms `hits=[0], mu=17, ell=256, d=8940`, $v_{8941}(\Delta_\ell) = 1$, $v_{8941}(\Delta_{\ell d}) = 2$.
     - $p = 36469$: direct 5,689,008-step mod-$36469^3$ orbit confirms `hits=[0], mu=257, ell=624, d=9117`, $v_{36469}(\Delta_\ell) = 1$, $v_{36469}(\Delta_{\ell d}) = 2$.
     - Exact $\operatorname{lcm}(16\cdot 28\cdot 197,\ 256\cdot 8940\cdot 8941,\ 624\cdot 9117\cdot 36469) = 121968310254178093655040$, transferring cleanly to the nonperiodic growing profile because only mod-$p^3$ (certified via mod-$p^4$) residues are used.

---

## Per-Claim Verdict Table

| Claim / Component | Location in `report.md` (and `verify_r12_o.py`) | Reported Tag | Audit Verdict | Audit Summary / Required Action |
|---|---|---|---|---|
| Open status of L4 and HighExclusion | L6 | `[OPEN]` | **STAND** | Honest framing; neither problem is claimed closed. |
| Exec Summary A (finite scan, 6-window spike) | L8 | `[PROVED — PAPER]` | **STAND** | Unconditional; proofs in A1–A3 are sound. |
| Exec Summary B (moving-target, 2 new bases, radical) | L9 | `[PROVED — PAPER] (using ES)` | **DOWNGRADE** | Must be `[CONDITIONAL — ES]` (unrefereed, unverified external Lean release with `sorry` in statement file). |
| Exec Summary C (3-phase eventual anomaly) | L10 | `[PROVED — PAPER]` | **STAND** | Unconditional; dyadic no-return & 3-phase table verified. |
| Exec Summary D (5-prime high words + radical test) | L11 | `[PROVED — PAPER]` | **DOWNGRADE** | Split required: D3–D4 & fixed-support Bilu **STAND** unconditionally; final sentence ("radical test excludes power-fast saturation on thin supports") uses `ES` without saying so and must be `[CONDITIONAL — ES]`. |
| §0 Fresh suffix, eqs. (1)–(2) | L15–L28 | `[PROVED — PAPER]` | **STAND** | Exact growth $G_t a_t < 2^t a_0$, $H_i = \lambda 2^i + O(i+1)$, $\lambda > 0$. |
| §0 Local charts & initial entrances | L32–L39 (`verify` L55–L99) | `[EXACT COMPUTATION]` / `[PROVED — PAPER]` | **FIXABLE** | Four odd blocks, `10 -> 7`, dyadic pairs, and secants stand; L37 omits the second simple 11-entrance $2 \mapsto 6 \bmod 11$. |
| A1 Refutation of fixed-offset $\Gamma_q$ | L45–L49 | `[REFUTED]` | **STAND** | $\sum 6^{j^2}$ gives $[u]_{6^n}/6^n < 1/5$, $\rho_{6^n} < 5/4$. |
| A1 Finite selector, eqs. (3)–(5), integrality, uniqueness, missing-prime test | L51–L83 (`verify` L102–L135) | `[PROVED — PAPER]` | **STAND** (paper) / **FIXABLE** (verifier) | Paper proof is airtight. `verify_r12_o.py` checks only 1D slice `t=0` and misses 38 ($q=11$) / 35 ($q=13$) 2D-square violations at $i=0, C=14$. |
| A2 Shift net & joint integer ledger eq. (6) | L87–L95 | `[PROVED — PAPER]` | **STAND** | Exact lcm active modulus without 2-overlap; $(m,G)=1$. |
| A2 Exterior lap displacement $2f + v_p(s)$ ($p \notin \{3,271\}$) | L97–L106 (`verify` L36–L52) | `[PROVED — PAPER]` | **STAND** (paper) / **FIXABLE** (verifier) | Exact; $2439 = 9\cdot 271$. Exclusion of $3, 271$ is sharp (explicitly fails via cubic dominance & cancellation). Verifier should add $p=3,271$ and $u \ne 2$ tests. |
| A3 6-window spike & small-target union bound | L110–L118 | `[PROVED — PAPER]` | **STAND** | Valid (conservative $2^{-l/4}, 2^{-l/8}$ bounds; 5 windows already suffice). |
| B1 Eq. (7) specification & eq. (8) splitting-field corollary | L124–L144 | `[PROVED — PAPER] (using ES)` | **DOWNGRADE** | Must be `[CONDITIONAL — ES]`. Derivation (7) $\Rightarrow$ (8) (multiplicity, norms, Galois stability) **STANDS**. |
| B2 Eq. (9) uniform theorem & controlled growing menus | L148–L168 | `[PROVED — PAPER] (using ES)` | **DOWNGRADE** | Must be `[CONDITIONAL — ES]`. Internal derivation (critical escape, discriminant $O(e^2(1+L+\log(me^2)))$, $\log_2\mathcal{B} = i^{o(1)}$) **STANDS**. |
| B2 Dependency boundary note | L170 | `[CONDITIONAL]` | **STAND** | Honest note, but inconsistent with `[PROVED — PAPER]` tags elsewhere. |
| B3 Eq. (10), multivariate cluster polynomials, (6) consequence | L174–L184 | `[PROVED — PAPER] (using ES)` | **DOWNGRADE** | Must be `[CONDITIONAL — ES]`. Subsequence split & induction **STAND**. |
| C Comparison classification eq. (11), dyadic no-return eq. (12), 3-phase `{1,2,3}`, A1 coupling | L188–L228 (`verify` L153–L204) | `[PROVED — PAPER]` | **STAND** | Airtight; exhaustive mod-128/256 check of "two at four" reset confirms zero missed cycles. |
| D1 Defect inventory eq. (13) & layer spacing | L240–L250 | `[PROVED — PAPER]` | **STAND** | Unconditional elementary bound $O((i+1)2^{i/2} + (T_i+1)^2 2^L) = o(H_i)$. |
| D1 Full-power $P_i$ discard, base mass $H_i - o(H_i)$, radical $\gg H_i$, $\omega \ge 2N - O(1)$ | L234–L238, L252 | `[PROVED — PAPER] (using ES)` | **DOWNGRADE** | Must be `[CONDITIONAL — ES]`. Contradiction step from (9) **STANDS**. |
| D2 Fee budget eq. (14) & unit-hit identity | L256–L267 | `[PROVED — PAPER]` | **STAND** | Verified on fee-bearing odd-greedy segments (strict `<` requires $v > u$). |
| D2 Fixed-support obstruction eq. (15) via Bilu | L269–L273 | `[PROVED — PAPER]` | **STAND** | Unconditional via Bilu Thm 2.3 (Schmidt Subspace Theorem). |
| D2 Changing-support eq. (15) radical bound & $N^2$ sum | L275 | `[PROVED — PAPER] (using ES)` | **DOWNGRADE** | Must be `[CONDITIONAL — ES]`. Deduction from (7) **STANDS**. |
| D3 5-prime high-head family eq. (16), arbitrary-power lift, real placement | L279–L310 (`verify` L207–L253) | `[PROVED — PAPER]` / `[EXACT COMPUTATION]` | **STAND** (paper) / **FIXABLE** (verifier) | Paper lifting & real placement airtight (verified at high $p^h$ for all 5 primes). Verifier only checks mod-$p$/mod-8 residues on non-$T$-uniform controls. |
| D4 Exterior comparison eq. (17), layer packing, 3 pilot primes, cube lag `121968310254178093655040` | L314–L342 (`verify` L256–L308) | `[PROVED — PAPER]` / `[EXACT COMPUTATION]` / `[REFUTED]` | **STAND** | Confirmed by direct full modular orbit iteration (no 3-jet truncation) and eq. (17) invariant tests on nonperiodic growing profiles. |
| E Progress ledger (Tiers 1–6) | L346–L353 | Mixed | **DOWNGRADE** | Tiers 1, 2, 5, 6 **STAND**; Tiers 3–4 (L350–L351) bundle `ES`-dependent results under `[PROVED — PAPER]` and must split them to `[CONDITIONAL — ES]`. |

---

## 6-Tier Honesty Check

| Tier | Claim in `report.md` (Section E, L348–L353) | Honesty Verdict | Notes |
|---|---|---|---|
| **Tier 1** (Full Erdős #282) | `[OPEN]` No termination proof or infinite witness (L348) | **PASS** | Accurate. |
| **Tier 2** (Complete branch: L4 / HighExclusion) | `[OPEN]` Neither closed; comparison table does not decide UUU (L349) | **PASS** | Accurate. |
| **Tier 3** (Specific families excluded) | `[PROVED — PAPER]` Fixed-support (15), 6-window-lacking paths; "With ES, also concentration of an entire late slot..." (L350) | **FAIL (DOWNGRADE)** | Must separate the `ES` clause into `[CONDITIONAL — ES]`. Unconditional clauses pass. |
| **Tier 4** (New necessary conditions) | `[PROVED — PAPER]` Eqs. (5), (6), 3-phase correction; "With ES: moving precision (9)–(10), primitive base mass and radical cost in D1–D2." (L351) | **FAIL (DOWNGRADE)** | Must separate the `ES` clause into `[CONDITIONAL — ES]`. Unconditional clauses pass. |
| **Tier 5** (Equivalence / reformulation) | `[PROVED — PAPER]` Eventual finite scans at both pairs, or one pair + missing-prime unit test (L352) | **PASS** | Unconditional and properly separated from Tier 2. |
| **Tier 6** (Finite verification / witness) | `[EXACT COMPUTATION]` Charts, windows, shifts, comparisons, high lists, 3 modular traces; explicitly disclaims certifying ES/asymptotics/infinite lift/L4 (L353, L367) | **PASS (minor `FIXABLE`)** | Honest scope disclaimer; fix `i=0` 2D-square shortcut in `verify_r12_o.py`. |

---

## Independent Reproduction

```sh
python3 -B theory-exploration/round12/r12-redteam/verify_r12_rt_o.py
```

Observed exit code **`0`** (all assertions enabled, standard library only, exact integer/`Fraction` arithmetic, zero `__pycache__`):
- **Probe 0:** 40 critical-escape checks, 55 D1 defect-propagation/divisibility checks on the 11-step `SEED` orbit, exact rational growing-menu upper bounds on $\log_2(\log_2 \mathcal{B}) / \log_2 i$ (`10835/65536` for $k=1$, `374147/1048576` for $k=2$ at $\log_2 i = 2^{20}$).
- **Probe 1:** Both 11-entrances `[2, 9]`, exact rational interval contraction $X_{10} = [0, 1/4096] \subset [0, 1/1000)$, exact count of `verify_r12_o.py`'s $i=0$ 2D-square violations (`38` at $q=11$, `35` at $q=13$), 60,144 exterior lap checks, explicit failures at $p = 3$ ($v_3 = 7, 8$ cancellation at $f=2$) and $p = 271$ ($v_{271} = 4$ cancellation at $u_* = 31$), 21 full 3-prime lcm ledgers.
- **Probe 2:** 1,536 exhaustive eq. (12) checks (all odd $u \bmod 128$), exhaustive mod-256 "two at four" reset realizing $w_7 \in \{1, 2, 3, 4, 5, 6, 7, 11\}$, 140 exact multi-lap eq. (11) rows, 512 formal 3-phase regime combinations.
- **Probe 3:** 55 fee-bearing odd-greedy budget segments (15 fee events, 20 unit hits), 44 exact high-power Hensel lifting & bijection tests across all 5 primes in $S_*$, exact $T=60$ 100k-bit periodic and 200k-bit rising words, eq. (17) invariants on nonperiodic growing words, and direct modular orbit verification (zero polynomial truncation) of `197` (88,256 steps), `8941` (2,288,640 steps), `36469` (5,689,008 steps) confirming exact common cube lag `121968310254178093655040`.
