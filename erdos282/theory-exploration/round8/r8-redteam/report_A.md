<!--
SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
-->

# Adversarial Red-Team Audit Report — Round 8 Track `R8-A`

**Auditor:** `R8-RT-A` (Independent Adversarial Red-Team Auditor)
**Audited Files (read-only):**
- [r8-A/report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round8/r8-A/report.md)
- [r8-A/verify_r8_a.py](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round8/r8-A/verify_r8_a.py)

**Independent Verification Suite:**
- [verify_r8_rt_a.py](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round8/r8-redteam/verify_r8_rt_a.py) (`python3 -B ...` exits `0`, 18s, pure Python standard library, zero shared code with `verify_r8_a.py`)

**Rigor Tier Convention (7-tier):** `[LEAN VERIFIED]`, `[EXACT COMPUTATION]`, `[PROVED — PAPER]`, `[CONDITIONAL]`, `[PROOF CANDIDATE]`, `[CONJECTURE]`, `[OPEN]`.

---

## Executive Judgment

[PROVED — PAPER] **Both headline theorems of `R8-A` survive adversarial red-teaming completely intact**, with zero fatal or repairable mathematical gaps:

1. **Headline Eq. (1) (`report.md:10–15`, `§§2–4`):** For every system in structural class (4) of `R7-A`, every odd prime power $q \ge 9$, and every $k \ge q$,
   $$
   \dim_H F_k(y) \ge s_k \quad \forall y \in \mathbb Z_p, \qquad \dim_H F_k(y) = s_k \quad \text{for Haar-a.e. } y,
   $$
   together with uniform root count lower bounds $N_n(y) \ge c \beta_k^n$ (and uniform history-independent lower counts for $k \ge q + 1$), **SURVIVES INTACT**. Every critical step — $2B + 1 \le q$ for all $q \ge 9$, fixed-precision rotation (3)–(4), stationary collision bound and $j = m - 1$ boundary in (5), $J_t$ submultiplicativity, unrenormalized trimming (6)–(7) with order-of-limits joint continuity, 1-bank + 1-spare steering at $q \ge 9$, and backward-scheduled delayed exchanges (8)–(9) — is airtight.
2. **Headline Eq. (2) (`report.md:17–21`, `§5`):** At $q = 9$, across the full asymmetric structural class (4),
   $$
   9 \le k_* \le k_{\rm reg} \le 24, \qquad 10 \le k_{\rm loc} \le 24,
   $$
   **SURVIVES INTACT**. The second-jet Fourier renewal (10)–(12) (including integer wrap $-g_0(r - j)/9$), all six table enclosures (`k = 8, 9, 10, 12, 18, 22`), exact-shell differencing (13), and the exact rational contraction factor $\rho < 1$ with zero extra support or Fourier variables were independently re-derived and verified to 70 decimal digits.
3. **Exact Critical-Measure Reductions, Finite-Lookahead Obstruction, and Depth-6 Checks (`§§6–7`):** Eqs. (14)–(16), the finite-lookahead non-integrality obstruction, and all six depth-6 conditional prefix tables **SURVIVE INTACT**.

**Minor findings (zero impact on any theorem or numerical claim):**
- **M1 (`report.md:325`, remark inaccuracy that actually strengthens eq. (16)):** For $P = (W^5, (-W)^5)$ in the symmetric rational family, $b_{-s}(-x) = -b_s(x)$ forces $5W(0) + 5(-W)(0) = 0$ identically for every $W$. Hence the caveat in line 325 ("Even if local constants are allowed to depend on the individual target, a uniform count over all histories need not follow just by this argument") is overly cautious: local Ahlfors regularity of the **single fiber $F_{10}(0)$ alone** already implies $\sup_{W,m}\sum_{h\bmod 9^m}|\widehat{(U_W)_*\nu}_m(h)|^{10} \le C(0)/c(0) < \infty$, which in turn forces uniform local Ahlfors regularity across all $y \in \mathbb Z_3$.
- **M2 (`report.md:137, 173`, expository compression for $k \ge q + 2$):** Freezing the $k - (q + 1)$ excess coordinates to $+^\infty$ during §4.1 shifts the depth-$N$ residual target by the fixed constant $\sum_{i > q+1}(U_i : +^N)(\xi)$ relative to $+^N$; this is harmless because §4.2 exhausts all residues $\bmod q^m$ while holding the excess fixed at $+^N$.
- **M3 (`report.md:203`, sign convention clarity):** Stating explicitly that $D(j') = \sum_l \widehat D(l) E(+l j'/9)$ uses the positive exponential convention makes the sign of the wrap phase $E(-l g_0(r - j)/81)$ immediately transparent (under the negative convention, substituting $v \mapsto -v$ yields the identical modulus $f_l(v - l h_i)$).
- **M4 (`report.md:143`, arbitrary closure histories at $k = q + 1$):** At $k = q + 1$, a limit tuple in $\overline{\mathcal H}_{\rm sim} \subseteq \mathcal C^{q+1}$ can mix empty ($x$) and nonempty coordinates; taking one compatible column puts every coordinate into the exact mod-$q^2$ second jet with $\sigma_i \in \{-1, 1\}$.

---

## Verdict Ledger

| Target | Component & References | Audited Claim(s) | Red-Team Rigor Tier | Verdict | Notes |
|---|---|---|---|---|---|
| **T1a** | `§2` Setup, `2B+1 <= q`, `§2.1` Rotation & mixing, eqs. (3)–(4) ([report.md:34–73](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round8/r8-A/report.md#L34-L73)) | $2B+1 \le q$ for all odd prime powers $q \ge 9$; $U_{\rm now} \equiv \lambda Y_V \pmod{q^m}$; $T^r S^{n-2r}$ bijects onto $G_m$; uniform TV convergence on product chain | `[PROVED — PAPER]` / `[EXACT COMPUTATION]` | **PASS** | Eq. (3) holds mod $q^{m+1}$. Verified on 696 odd prime powers $[9, 5000]$, $2^m+1$ ($m=3..200$), and 6 systems including non-Fan-Liao primes $11, 13$ and cube $27$. |
| **T1b** | `§2.2` Entropy deficit & small positive moment, eq. (5) ([report.md:74–96](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round8/r8-A/report.md#L74-L96)) | Stationary $\mathbb E[\int f_m d\mu] \le K_q$; $j = m - 1$ boundary; Shannon chain rule conditioning on prefixes; $J_t$ submultiplicativity ($t > 0$); $E_n = o(n)$ and eq. (5) | `[PROVED — PAPER]` | **PASS** | Boundary $j=m-1$ gives $q^{-(m-j-1)}=1$ cleanly; $Z_{sm}$ is deterministic from $P^{(s)}$; convexity of $x^{1+t}$ and finiteness of depth-$n_0$ laws are exact. |
| **T1c** | `§3` Trimming two $B$-groups, eqs. (6)–(7) ([report.md:97–132](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round8/r8-A/report.md#L97-L132)) | Unrenormalized $\omega$ density $\le K(n+1)^a q^{\eta l}$; Parseval + R7-A §7 shell decay; clopen truncation order-of-limits joint continuity of $g$; Frostman measure (7) | `[PROVED — PAPER]` | **PASS** | Non-renormalization preserves $\omega \le \mu_{\mathbf U:P}$ and $\omega(\mathbb Z_p) \le 1$; $R \to \infty$ at fixed frequency then $M \to \infty$ on full restriction is completely rigorous. |
| **T1d** | `§4.1–4.3` Steering, delayed exchanges & consequences, eqs. (8)–(9), (1) ([report.md:133–178](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round8/r8-A/report.md#L133-L178)) | 1-bank + 1-spare steering at $q \ge 9$; backward schedule $r_i$; center shift $-2u^{N+j_i} \pmod{q^{N+j_i+1}}$; ordered final maps mod $q^m$; uniform lower counts & eq. (1) | `[PROVED — PAPER]` | **PASS-WITH-MINOR-FIX** | Live constructive steering verified at $q=9, 11$ ($k=q, q+1$, E-starts) and 2-event tuning/exchange verified for all $2^2$ switches. Minor expository notes M2, M4 only. |
| **T2a** | `§5.1` Second-jet Fourier renewal, eqs. (10)–(12) & table ([report.md:179–242](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round8/r8-A/report.md#L179-L242); [verify_r8_a.py:16–83](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round8/r8-A/verify_r8_a.py#L16-L83)) | Wrap phase $-g_0(r-j)/9$; $Q_{l,t}$ operator; $T^5 D \le T^4 D + B_k 1 \implies T^n 1 \ll \lambda^n$; Machin interval table for $k \in \{8,9,10,12,18,22\}$ | `[PROVED — PAPER]` / `[EXACT COMPUTATION]` | **PASS-WITH-MINOR-FIX** | Independent 70-digit Chudnovsky recomputation matches every single table entry to exact $10^{-6}$ ceiling/floor across all 6 units $g_0$. Minor sign-convention note M3 only. |
| **T2b** | `§5.2` Exact-shell contraction at $k = 24$, eqs. (13), (2) ([report.md:243–264](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round8/r8-A/report.md#L243-L264)) | Exact difference cancels $9 \mid h$; pair AM-GM; 4 guarded triples, $C_4 = 3/8$, stabilizer $\le 3$; $\rho < 1$; no extra support/Fourier variable; eq. (2) | `[PROVED — PAPER]` / `[EXACT COMPUTATION]` | **PASS** | Exact rational $\rho \approx 0.98455778 < 1$, joint $(n,h)$ 24-fold Hölder removes 25th factor, §4.3 removes 8 support variables. |
| **T3a** | `§6` Critical-measure reductions & lookahead obstruction, eqs. (14)–(16) ([report.md:265–332](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round8/r8-A/report.md#L265-L332)) | First-success cover (14); $A_k^\infty < \infty$ removes $(n+1)^a$ loss, $j \ne 0$ compactness & $N_{n+1} \le 2N_n + 2^k M_n$ (15); 10th-moment equivalence (16); finite-lookahead obstruction | `[PROVED — PAPER]` / `[EXACT COMPUTATION]` | **PASS-WITH-MINOR-FIX** | Eqs. (14)–(16) and lookahead delays `(2,3,3)`, `(5,5,6)`, `(8,9,9)` all verified. Minor caveat correction M1 strengthens (16) to single fiber $y = 0$. |
| **T3b** | `§7` Depth-6 conditional prefix checks ([report.md:333–354](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round8/r8-A/report.md#L333-L354); [verify_r8_a.py:169–196](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round8/r8-A/verify_r8_a.py#L169-L196)) | Exact $N_5$ minima, minimizing $y_5$, extreme depth-6 lifts across $A \in \{2,5,8,14,23\}$ and asymmetric system | `[EXACT COMPUTATION]` | **PASS** | Independently verified all 6 systems via multiset tree DP (zero bit-packing) + exact $C$-conjugation check in original R7-A $w_s$ coordinates at $A = 5$. |
| **Overall** | Headline eqs. (1) & (2) ([report.md:8–21](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round8/r8-A/report.md#L8-L21)) | $\dim_H F_k(y) \ge s_k$ ($\forall q \ge 9, k \ge q, y$); $9 \le k_* \le k_{\rm reg} \le 24$, $10 \le k_{\rm loc} \le 24$ at $q = 9$ | `[PROVED — PAPER]` | **PASS** | Both headline results survive completely intact. |

---

## Detailed Adversarial Audit by Target

### Target 1: Headline Eq. (1) — $\dim_H F_k(y) \ge s_k$ for all $q \ge 9, k \ge q, y \in \mathbb Z_p$ (`§§2–4`)

#### 1.1 Arithmetic threshold $2B + 1 \le q$ and §2.1 rotation (`report.md:34–73`)
[PROVED — PAPER] **Verdict: PASS**

- **Threshold $2B + 1 \le q$:** For $B = \lceil \log_2 q \rceil \ge 4$ ($q \ge 9$), $q \ge 2^{B-1} + 1 \ge 2B + 1$ since $2^{B-1} \ge 2B$ for all $B \ge 4$ (sharp equality at $q = 9, B = 4$). Confirmed across all 696 odd prime powers $q \in [9, 5000]$ and all $q = 2^m + 1$ ($m = 3 \dots 200$) in `verify_r8_rt_a.py` (`TEST 1`).
- **Closure $\mathcal C$ and congruence persistence (`report.md:45–48`):** For $U_1, U_2 \in \mathcal C$ with $D = U_1 - U_2 = \sum_{i \ge 1} d_i x^i$ ($q^a \mid d_i$), centering gives $[D \circ W]/u^{|W|} = \sum_{i \ge 1} d_i \sum_{r=1}^i \binom{i}{r} W(0)^{i-r} u^{|W|(r-1)} U_W(x)^r$, preserving coefficientwise congruence $\bmod q^a$ with zero precision loss.
- **Eq. (3) & Markov mixing (`report.md:52–73`):** Taylor expanding $U \in \mathcal C$ around $V(0)$ with $[V](x) = u^m U_V(x)$ makes every $r \ge 2$ remainder divisible by $q^{(m+1)(r-1)} \ge q^{m+1}$ (one full order stronger than $\bmod q^m$). Thus $U_{\rm now} \equiv \lambda Y_V \pmod{q^{m+1}}$ with $\lambda = U_{\rm now}'(0) \in G_m$, and $U_{\rm next}'(0) = U_{\rm now}'(s) \equiv \lambda Y_V'(s) \pmod{q^m}$. Since $Y_V'(s) \in G_m$ is a unit, each target state $(V', \lambda')$ has exactly two predecessors of probability $1/2$, making the chain doubly stochastic with uniform stationary law.
- **Eq. (4) reachability (`report.md:63–73`):** With $n = 3m + 2q^{m-1}$ and $m \le r < m + q^{m-1}$, $n - 2r \ge m + 2 > m$, so all end windows are $+^m$, $S^j(0) \equiv \xi \pmod{q^m}$ for $j \ge m$, and $T^r(\xi) \equiv \zeta \pmod{q^{2r}}$ for $r \ge m$. Since $S'/u, T'/u^2, U'$ are $q^{-1}$-Lipschitz, incrementing $r \mapsto r + 1$ multiplies the slope by $R = D/L^2 \equiv 1 - 4u \pmod{q^2}$, which has full order $q^{m-1} = |G_m|$ by LTE for every odd prime power $q = p^e$ ($e \ge 1$). Appending any $m$-word gives a strictly positive power $P^{4m + 2q^{m-1}}$ and uniform Doeblin TV contraction across $\mathcal C^B$. Independently verified in `TEST 2` at $q \in \{9, 11, 13, 25, 27\}$ from nonlinear initial $U_0 \in \mathcal C$.

#### 1.2 §2.2 Entropy deficit & small positive moment, eq. (5) (`report.md:74–96`)
[PROVED — PAPER] **Verdict: PASS**

- **Stationary collision bound & $j = m - 1$ boundary (`report.md:88–92`):** Condition on $V_1, \dots, V_B$ and future inputs $X, X'$, with $\Delta_i = Y_{V_i}(X_i) - Y_{V_i}(X_i')$. Because each $Y_{V_i}$ is an isometry, $v_p(\Delta_i) = e j_i$ where $j_i$ is the common prefix length of $X_i, X_i'$. When $j = \min_i j_i < m$, picking $i^*$ with $\Delta_{i^*} = q^j \alpha$ ($p \nmid \alpha$) and writing the shared independent Haar multiplier $\lambda_{i^*} = 1 + q t$ ($t \sim \text{Unif}(\mathbb Z/q^{m-1}\mathbb Z)$) yields $q^{j+1}\alpha t \equiv C - q^j\alpha \pmod{q^m}$. For $0 \le j \le m - 2$, $t \bmod q^{m-j-1}$ is uniquely fixed (probability $\le q^{-(m-j-1)}$); at the boundary $j = m - 1$, $q^{j+1} = q^m$ annihilates $t$ and the bound $q^{-(m - (m-1) - 1)} = 1$ still holds trivially. Multiplying by $q^m \cdot \Pr(\min_i j_i \ge j) = q^m 2^{-Bj}$ and summing over $j < m$ plus $j \ge m$ yields $\mathbb E_{\pi^{\otimes B}}[\int f_m d\mu] \le (q/2^B)^m + q \sum_{j=0}^{m-1} (q/2^B)^j < K_q = 1 + q/(1 - q/2^B)$ (strictly finite since $q$ is odd $\implies 2^B > q$). Verified by exact enumeration over all $9^4$ multiplier tuples in `TEST 2` ($3.2827 < K_9 = 21.5714$).
- **Shannon chain rule (`report.md:92–95`):** Because $Z \equiv \sum_{i=1}^B U_i(P_i^{(s)}(0)) \pmod{q^{sm}}$, the prefix sum residue $Z_{sm}$ is a deterministic function of $P^{(s)}$. Conditioning reduces entropy: $H(Z_{(s+1)m} \mid Z_{sm}) \ge H(Z_{(s+1)m} \mid P^{(s)})$. Given $P^{(s)}$, the next $m$-digit block (including its carry) is an affine unit bijection of the normalized tail sum $\bmod q^m$, so its deficit equals $\mathbb E_{P^{(s)}}[\phi(\mathbf V^{(s)}, \boldsymbol\lambda^{(s)})] \le \log K_q + (m \log q)\epsilon_s$ with $\epsilon_s \to 0$ uniformly in $\mathbf U \in \mathcal C^B$. Dividing by $n$ and taking $m \to \infty$ gives $E_n = o(n)$.
- **Submultiplicativity of $J_t(n)$ (`report.md:96`):** Writing $q_z(w) = \sum_{P \in \mathcal P_n(z)} \alpha_P r_P(w)$ as a convex combination over prefixes $P$ matching $z \bmod q^n$, convexity of $x^{1+t}$ ($t > 0$) gives $q^{mt} \sum_w q_z(w)^{1+t} \le \sum_P \alpha_P J_t(m) = J_t(m)$, hence $J_t(n + m) \le J_t(n) J_t(m)$. At fixed depth $n_0$ with $E_{n_0} < \epsilon n_0 \log q / 2$, all residue laws have probabilities in $2^{-Bn_0}\mathbb Z \cap [0, 1]$, forming a finite set $\mathcal F$, so $\lim_{t \to 0^+} t^{-1}\log J_t(n_0) = \max_{p \in \mathcal F} g_p'(0) = E_{n_0}$. Choosing small $t_0 > 0$ and iterating proves (5).

#### 1.3 §3 Trimming two projections, eqs. (6)–(7) (`report.md:97–132`)
[PROVED — PAPER] **Verdict: PASS**

- **Unrenormalized tail bound & Parseval (`report.md:110–125`):** Deleting codes failing (6) for any $n \ge 0, l \ge 1$ deletes at most $1/2$ fair mass per $B$-group ($at_0 > 1$, large $K$), leaving total mass $\ge 1/4$. Below any length-$n$ prefix $P$, with fair mass $2^{-Bn}$ divided out and **without** renormalizing, $\omega \le \mu_{\mathbf U:P}$ and $\omega(\mathbb Z_p) \le 1$. Any coset $z + q^l \mathbb Z_p$ with $f_{\mathbf U:P, l}(z) > K(n+1)^a q^{\eta l}$ has zero survivors ($\omega = 0$); all other cosets satisfy $\omega(z + q^l \mathbb Z_p) \le K(n+1)^a q^{(\eta - 1)l}$. Thus $q^l \sum_z \omega(z + q^l \mathbb Z_p)^2 \le K(n+1)^a q^{\eta l} \cdot \omega(\mathbb Z_p) \le K(n+1)^a q^{\eta l}$.
- **Exact shell summability & joint continuity (`report.md:122–125`):** Combining Cauchy–Schwarz across the two independent $B$-groups with R7-A §7's uniform single-coordinate shell bound $|\widehat{(U_*\nu)}_l(h)| \le C_1 q^{-\gamma l}$ ($q \nmid h$, verified valid including partial $p$-conductors since $p^{v_p(h)} < q$) bounds the exact shell sum by $C_1 K(n+1)^a q^{-(\gamma - \eta)l}$ ($\eta < \gamma$). For joint continuity of $g(\mathbf U, t)$ on $\mathcal C^k \times \mathbb Z_p$: each $(n, l)$ test in (6) depends only on $\mathbf U \bmod q^l$ (clopen in $\mathcal C^B$) and the first $n + l$ signs. Truncating to $\max(n, l) \le R$ makes every fixed Fourier coefficient $\widehat{\omega^{(R)}_{\mathbf U, M}}(h)$ locally constant in $\mathbf U$, and $|\widehat{\omega_{\mathbf U, M}}(h) - \widehat{\omega^{(R)}_{\mathbf U, M}}(h)| \le \sum_{\max(n,l) > R} \Pr(\text{fail}(n,l)) \to 0$ uniformly in $\mathbf U$ as $R \to \infty$. Thus every fixed Fourier coefficient of the full restriction is continuous in $\mathbf U$, and uniform convergence over shells $M \to \infty$ yields joint continuity of $g(\mathbf U, t)$.
- **Frostman measure (7) (`report.md:126–132`):** Consistency $g_P(t_P) = \beta_k^{-1} \sum_{s \text{ compat}} g_{Ps}(t_{Ps})$ holds everywhere by dividing the cylinder identity $\mu_P(t_P + q^r \mathbb Z_p) = 2^{-k} \sum_{s \text{ compat}} \mu_{Ps}(t_{Ps} + q^{r-1} \mathbb Z_p)$ by $q^{-r}$ and passing to $r \to \infty$ using continuity of $g_P, g_{Ps}$. Every set $E$ of diameter $d \in (q^{-(n+1)}, q^{-n}]$ lies inside a single depth-$n$ cylinder $P$, giving $\pi(E) \le \frac{C q^{s_k}}{g(\mathbf U, t)} d^{s_k}(1 + \log_q(1/d))^a$, which yields positive gauge measure and $\dim_H F_{\mathbf U}(t) \ge s_k$.

#### 1.4 §4.1–4.3 Steering, delayed exchanges & consequences, eqs. (8)–(9) (`report.md:133–178`)
[PROVED — PAPER] **Verdict: PASS-WITH-MINOR-FIX**

- **§4.1 1-bank + 1-spare steering (`report.md:135–148`):** With $q \ge 9$, 1 bank pair + 1 spare pair + $k - 4 \ge 5$ singletons realize all filler counts $[0, k - 2]$. Split 1 (separation 4) ensures $2 \le j' \le q - 2$, allowing Split 2 (both pairs split, bank moved to $z = 2$, spare at $z' \in \{1, 3\}$ giving separation $2z' \in \{2, 6\}$ and $1 \le j'' \le q - 1$). The core of $q - 2$ coordinates needs $j_{\rm core} \in [1, q - 3]$ (achievable via outside count $c \in \{0, 1, 2\}$); the forbidden set $\{q-2, q-1, 0\}$ is disjoint from its $+4$ shift for all $q \ge 9$. End-to-end constructive execution verified in `TEST 3` on real $p$-adic trees for $q = 9, k = 9$ (E-starts and I-starts, rational and asymmetric), $q = 9, k = 10$ (from nontrivial history), and non-Fan-Liao prime $q = 11, k = 11$ (E-start).
- **§4.2 Backward schedule & delayed exchanges (`report.md:149–170`):** Backward recurrence $r_i = r_{i+1} + 1 + L(r_{i+1}) + j_i - j_{i+1}$ with $r_{\rm last} = m + 1$ satisfies $n_i + r_i = N + j_i$ identically, $r_i \ge r_{i+1} + L(r_{i+1}) > r_{i+1} + 1$, and last tuning at $n_K = N + (m - 1) - (m + 1) = N - 2$ (split at $N - 1 < N$). By induction on $i$, earlier swaps at $h < i$ perturb ordered lane maps by multiples of $q^{r_h} \in q^{r_i+1}\mathbb Z_p$, preserving (8) at every event and leaving ordered final lane maps congruent $\bmod q^{m+1}$. Toggling event $i$ evaluates $u^{n_i}((U_1 - U_2)(x_-) - (U_1 - U_2)(x_+)) \equiv -2 u^{n_i + r_i} = -2 u^{N + j_i} \pmod{q^{N + j_i + 1}}$ (eq. (9)), independent of all other switches. Since $\gcd(2, q) = 1$, greedy digit selection exhausts $\mathbb Z/q^m\mathbb Z$ with the core prefix held completely fixed. Verified constructively in `TEST 3` via live 2-event actual tuning words at $q = 9$ across all 4 switch settings.
- **§4.3 Uniform lower counts & exceptional set dimension (`report.md:171–178`):** Clopen compatibility + joint continuity of $g$ + finite subcover over $\mathbb Z_p$ ($k = q$) or $\overline{\mathcal H}_{\rm sim} \times \mathbb Z_p$ ($k \ge q + 1$) + domination of $g$-averages by unrestricted residue densities + full lifting yield $N_n(y) \ge c \beta_k^n$ uniformly. Countable union over starting depths $n_0$ where $N_n \ge \beta_k^n q^{(\delta - \varepsilon)n}$ gives $\dim_H\{y : \dim_H F_k(y) \ge s_k + \delta\} \le 1 - \delta$.
- **Minor Expository Notes M2 & M4 (`report.md:137, 143, 173`):** For $k \ge q + 2$, freezing excess coordinates to $+^\infty$ during §4.1 shifts the depth-$N$ residual by the fixed constant $\sum_{i > q+1}(U_i : +^N)(\xi)$ relative to $+^N$, which is absorbed seamlessly because §4.2 exhausts all residues $\bmod q^m$. For $k = q + 1$, taking one compatible column puts any limit tuple in $\overline{\mathcal H}_{\rm sim}$ (even with mixed empty/nonempty coordinates) into the exact mod-$q^2$ second jet.

---

### Target 2: §5 Second-Jet Fourier Renewal (eqs. (10)–(12)) & Exact-Shell Contraction at $k = 24$ (eqs. (13), (2))

#### 2.1 §5.1 Second-jet Fourier renewal (`report.md:179–242`)
[PROVED — PAPER] / [EXACT COMPUTATION] **Verdict: PASS-WITH-MINOR-FIX**

- **Algebraic derivation of eqs. (10)–(12):** Reflecting negative copies via $\tilde b_s(x) = -b_{-s}(-x)$ preserves structural class (4) with identical $u = 9d$ and $g_0 = d^{-1} \bmod 9$. After one column, even arbitrary $U \in \mathcal U$ (not necessarily $9^{j-1} \mid a_j$) acquires the exact mod-$9^2$ jet $(1 + u h_i)x + \frac{u}{2}\sigma_i x^2$, because $9(R(s + ux + \dots) - R(s))/u = 9R'(s)x + O(9^2)$. Substituting $s_i = 2b_i - 1$ and $t = 2j - k + 9M$ yields eq. (10) verbatim, including the mandatory integer wrap $-g_0(r - j)/9 \bmod 9$ (confirmed directly on actual $p$-adic $q = 9, k = 9$ trees at $j = 0$ in `TEST 4`). Under the positive exponential convention $D(j') = \sum_l \widehat D(l) E(+l j'/9)$ (**Minor Note M3**), eq. (11) follows directly; each step of $T$ applies $Q_{l, t}$ via $\frac{1}{2}|a + E(t/9)b'| = \frac{1}{2}\sqrt{(a - b')^2 + 4 c_t^2 a b'}$ (symmetric in $a, b'$, eliminating $\sigma_i$!). Four iterations + Hölder in $v$ yield $T^5 D \le T^4 D + B_k(g_0) \cdot 1$; applying $T$ once gives $T^6 D \le T^5 D + B_k(g_0) D$, whose characteristic equation is $\lambda^6 - \lambda^5 = (\lambda - 1)\lambda^5 \ge B_k(g_0)$, giving $T^n 1 \ll_k \lambda^n$ for both even and odd $k$.
- **Symmetries & independent 70-digit verification:** Shifting $g_0 \mapsto g_0 + 9$ translates $f_l(x)$ (leaving $B_k$ invariant), and reflecting $g_0 \mapsto -g_0$ reflects $f_l(x) \mapsto f_l(-x)$ (commuting with $Q_{l,t}$), so $g_0 \in \{1, 2, 4\}$ covers all 6 units. `verify_r8_a.py`'s Machin brackets, cosine truncations (omitted terms starting at $i = 12, 13$ strictly decrease on $[0, 40\pi/81]$), and outward interval arithmetic are completely valid. Independent 70-digit Chudnovsky `Decimal` evaluation across all 6 units $g_0 \in \{1, 2, 4, 5, 7, 8\}$ plus $g_0 = 10$ in `TEST 4` reproduces every table row identically:

| $k$ | $\lambda$ | Independent 70-digit $\max_{g_0} B_k$ | Reported `ceil(1e6 B)` | Reported `floor(1e6 cap)` | Match |
|---:|---:|---:|---:|---:|:---:|
| 8 | 1.931 | 24.81238071 | 24812381 | 24995455 | EXACT |
| 9 | 1.768 | 13.19750743 | 13197508 | 13266993 | EXACT |
| 10 | 1.633 | 7.29658497 | 7296585 | 7350800 | EXACT |
| 12 | 1.422 | 2.43480287 | 2434803 | 2453637 | EXACT |
| 18 | 1.090 | 0.13685422 | 136855 | 138476 | EXACT |
| 22 | 1.022 | 0.02423683 | 24237 | 24528 | EXACT |

#### 2.2 §5.2 Exact-shell contraction at $k = 24$, eqs. (13), (2) (`report.md:243–264`)
[PROVED — PAPER] / [EXACT COMPUTATION] **Verdict: PASS**

- **Exact cancellation of low shells:** For fixed $U \in \mathcal U$ and $n = N + m$ ($m \ge 1$), both depth-$n$ and depth-$(n - 1)$ signed 24th moments share the identical prefix match indicator $I_N(P)$ and factor $9^N$. Subtracting cancels all $9 \mid h$ terms identically, leaving ONLY $h \in S_m = \{h \bmod 9^m : 9 \nmid h\}$ with zero low-shell residual (verified numerically on a toy 4th moment in `TEST 4`).
- **Pair AM-GM, guarded slope collision & stabilizer:** $\prod_{r=1}^{24} a_r \le \binom{24}{2}^{-1} \sum_{r < s} a_r^{12} a_s^{12}$ holds since each factor appears in $23$ pairs and $12 \cdot 23 = \binom{24}{2}$. Prefix elimination for the remaining 22 variables yields $\le 9^{-N} H_{22}(N)$ even when the pair has equal signs (unbalanced 10 vs 12 remaining). Four guarded triples ($N = 12m + i$) give exact derivative-ratio factorization $\bmod 9^{m+1}$ even for arbitrary $U \in \mathcal U$, collision bound $\le 16(m+1)^4 C_4^m$ with $C_4 = 2^{-4}\binom{4}{2} = 3/8$, and exact shell stabilizer size $\max_{h \in S_m} |\text{Stab}(h)| = 3 \le 9$ (verified exhaustively for $m = 1, 2, 3$ in `TEST 4`).
- **Exact rational contraction & elimination of extra variables:** Exact fraction arithmetic confirms $\rho = \frac{3}{8}(1422/1000)^2(1022/1000)^{12} = \frac{480741105469095117460133422020254587923}{488281250000000000000000000000000000000} \approx 0.98455778 < 1$. Joint $(n, h)$ 24-fold Hölder over all shells $n \ge 1, h \in S_n$ gives uniform absolute Fourier summability for any 24 normalized outputs with **no 25th factor**; §4.3 supplies uniform lower descendant counts at all $k \ge 10$ with **no 8 support variables**. Subsequential cylinder limits of uniform measures on level-$n$ solutions yield uniform local Ahlfors regularity for all $k \ge 24$, proving (2) for the full asymmetric structural class.

---

### Target 3: §6–§7 Critical-Measure Reductions (eqs. (14)–(16)), Finite-Lookahead Obstruction & Depth-6 Checks

#### 3.1 Eq. (14) — First-success cover (`report.md:274–289`)
[PROVED — PAPER] **Verdict: PASS**

- Prescribing common-length words $W(Q)$ of length $M_0 = 4m + 2q^{m-1}$ yields a uniform per-trial success probability $p_{\rm succ} \ge 2^{-k M_0} L q^{-m} > 0$, driving unsuccessful mass $(1 - p_{\rm succ})^T \to 0$.
- Including $[P]$ (diameter $q^{-|P|} \le q^{-d_0}$) only for targets $y \in B_P$ (depth $|P| + m$, Haar measure $q^{-|P| - m}$) covers every fiber $F_k(y)$ completely and has exact integrated cost $\beta_k^{-|P|} q^{-|P|-m} = 2^{-k|P|} q^{-m} \le L^{-1}\Pr(\text{first success through } P)$.
- Borel measurability of $\mathcal H^{s_k}_{q^{-d_0}}(F_k(y))$ holds rigorously because compactness reduces covers to countably many finite clopen cylinder unions $V_{\mathcal F}$, and $\{y : F_k(y) \subseteq V_{\mathcal F}\} = \mathbb Z_p \setminus \Sigma(V_{\mathcal F}^c)$ is open. Letting $T \to \infty$, $d_0 \to \infty$ (Monotone Convergence), and $L \to \infty$ proves (14).

#### 3.2 Eq. (15) — Removing $(n+1)^a$ loss & $j \ne 0$ recursion (`report.md:291–320`)
[PROVED — PAPER] **Verdict: PASS**

- After $n \ge 1$ letters from any $\mathbf U_0 \in \mathcal C^k$, $\mathbf U_0 : P$ has the form (3) at precision $n$, hence agrees $\bmod q^n$ with some $\mathbf U_{\rm rec} \in \mathcal R$. Thus the average $g_{P, n}(t_P) \le N_n(\mathbf U_{\rm rec}, t_P)/\beta_k^n \le A_k^\infty$, while $|g_P(t_P) - g_{P, n}(t_P)| \le C'(n+1)^a q^{-(\gamma - \eta)n} = O(1)$, removing the $(n+1)^a$ loss in (7) completely.
- At $k = q$, $\mathcal S_{j \ne 0} = \overline{\mathcal H}_{\rm sim} \times \{t \in \mathbb Z_p : t \not\equiv 0 \pmod q\}$ is compact. Taking one mixed column produces $\sum \sigma_i' = 2r - q \not\equiv 0 \pmod q$, guaranteeing a nonzero $x^2$-coefficient $\bmod q^2$ even if $\sum U_i$ started flat, so Escape from E and §§4.1–4.3 yield a uniform lower $\mathcal H^{s_q}$ bound on $\mathcal S_{j \ne 0}$. Summing over disjoint depth-$n$ pieces gives $M_n(y) \ll \beta_q^n$; since $j = 0$ nodes have exactly 2 children, $N_{n+1}(y) \le 2N_n(y) + 2^q M_n(y)$ unrolls to $B_q^{\rm root} < \infty$ because $\beta_q = 2^q/q > 2$.

#### 3.3 Eq. (16) & Finite-Lookahead Obstruction (`report.md:321–332`)
[PROVED — PAPER] / [EXACT COMPUTATION] **Verdict: PASS-WITH-MINOR-FIX**

- **Eq. (16) and Minor Finding M1 (`report.md:325`):** For the symmetric rational family, $b_{-s}(-x) = -b_s(x)$ gives $U_{-W}(x) = -U_W(-x)$ and $(-W)(0) = -W(0)$ (verified across all five $A$ in `TEST 5`). Both directions of (16) hold cleanly. **Caveat correction (M1):** Because $5W(0) + 5(-W)(0) = 0$ for **every** word $W$, the test $(W^5, (-W)^5)$ always sits inside the single fiber $F_{10}(0)$! Consequently, the cautious disclaimer in line 325 ("Even if local constants are allowed to depend on the individual target, a uniform count over all histories need not follow just by this argument") understates what the proof actually establishes: local Ahlfors regularity of $F_{10}(0)$ alone already forces $\sup_{W, m}\sum_{h \bmod 9^m}|\widehat{(U_W)_*\nu}_m(h)|^{10} \le C(0)/c(0) < \infty$, which implies uniform local Ahlfors regularity for all $y \in \mathbb Z_3$.
- **Finite-lookahead obstruction (`report.md:327–332`):** Averaging over one fresh digit gives exact expected child weight $\beta_k W$; at $r$ steps with $q^r > 2^{kb}$ ($q$ odd), $\beta_k^r W = 2^{kr}W/q^r$ is never an integer, forcing uniform relative gaps $\ge 2^{-k(r+b)}$ in both directions and exponential deviations upon iteration. Independently confirmed one-digit lookahead delays `(2,3,3)`, `(5,5,6)`, `(8,9,9)` at $q = 9, 25, 49$ in `TEST 5`.

#### 3.4 §7 Depth-6 conditional prefix computations (`report.md:333–354`)
[EXACT COMPUTATION] **Verdict: PASS**

- Independently re-verified all six rows ($A \in \{2, 5, 8, 14, 23\}$ and asymmetric $u = 9, c_{+,3}=1, c_{-,3}=2$) via an exact depth-$0 \to 5 \to 6$ multiset tree DP (`TEST 6` in `verify_r8_rt_a.py`, zero bit-packing). Every single $N_5$ minimum and every single extreme depth-6 lift (`[697680, 949140]`, `[469908, 572058]`, `[1099368, 2279844]`, `[867492, 1148436]`, `[428868, 501552]`, `[142902, 418176]`) matches bit-for-bit.
- Independently verified the $C$-conjugation transfer at $A = 5$ directly in original `R7-A` $w_s$ coordinates: $C \cdot 1530 \equiv 23481 \pmod{9^5}$ matches `R7-A`'s minimizing representative verbatim, and the original $w_s$ depth-6 lifts match `[469908, 572058]` identically.

---

## Final Survival Summary

- **Eq. (1) ($\dim_H F_k(y) \ge s_k$ for all $q \ge 9, k \ge q, y \in \mathbb Z_p$, Haar-a.e. equality, uniform count lower bounds):** **SURVIVES INTACT** (`[PROVED — PAPER]`).
- **Eq. (2) ($9 \le k_* \le k_{\rm reg} \le 24$, $10 \le k_{\rm loc} \le 24$ at $q = 9$, including asymmetric class):** **SURVIVES INTACT** (`[PROVED — PAPER]` + `[EXACT COMPUTATION]`).
- **Eqs. (14)–(16), finite-lookahead obstruction, and §7 depth-6 tables:** **SURVIVE INTACT** (with remark refinement M1 noting that eq. (16) even follows from local regularity of $F_{10}(0)$ alone).
