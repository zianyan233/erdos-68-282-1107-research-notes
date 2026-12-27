<!--
SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
-->

# Adversarial Red-Team Audit Report — Round 7 Track `R7-A`

**Auditor:** `R7-RT-A` (Independent Adversarial Red-Team Auditor)
**Audited Files (read-only):**
- [r7-A/report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round7/r7-A/report.md)
- [r7-A/verify_r7_a.py](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round7/r7-A/verify_r7_a.py)

**Independent Verification Suite:**
- [verify_r7_rt_a.py](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round7/r7-redteam/verify_r7_rt_a.py) (`python3 -B ...` exits `0`, 27s, zero shared code with `verify_r7_a.py`)

**Rigor Tier Convention (7-tier):** `[LEAN VERIFIED]`, `[EXACT COMPUTATION]`, `[PROVED — PAPER]`, `[CONDITIONAL]`, `[PROOF CANDIDATE]`, `[CONJECTURE]`, `[OPEN]`.

---

## Executive Verdict

[PROVED — PAPER] **The headline results of `R7-A` survive adversarial red-teaming intact.** Specifically, for every Fan–Liao admissible $q = p^e \ge 2^{20000}$ ($p$ odd, $e$ even) — and more generally for every odd prime power $q = p^e \ge 2^{20000}$ in the structural class (4) — uniformly in the parameter $a$,
$$
k_{\rm cov} = q - 1, \qquad k_{\rm pos} = q, \qquad k_* = q, \qquad k_{\rm reg} = q, \qquad k_{\rm loc} = q + 1
$$
are rigorously proved without fatal or repairable mathematical gaps. Every key analytic estimate (matching faces (17), real Parseval Gaussian bound (18), explicit slack at $\log_2 l \ge 16384$, guarded multi-comparison pressure descent (11)–(15), telescoping doubling to $P_l = 0$, carry steering (2)–(3), and local regularity obstruction (9)) was independently re-derived and stress-tested algebraically and numerically.

**Minor issues found (zero impact on eq. (1), $k_{\rm loc} = q + 1$, or any tabulated Fan–Liao value):**
1. **Code bug (`verify_r7_a.py:56`)**: `threshold(q)` computes sufficient arity as `k + 1 + min(2*(q-1).bit_length(), q-1)`, which is invalid on the five non-Fan-Liao structural-class sizes $q \in \{11, 13, 17, 19, 23\}$ where $4B + 4 > q$ (understating the proved sufficient arity $M + q - 1$ by $2, 4, 6, 8, 12$).
2. **Scope proof omission (`report.md:329`)**: The proof of the all-$q$ linear bound $(2^{19}+1)q$ covers $q \ge 25$ and $q = 9$ (complete for Fan–Liao where $e$ is even), omitting explicit verification of the structural-class sizes $q \in \{11, 13, 17, 19, 23\}$ (easily closed by recursion (19), giving $M + q - 1 \le 243 \ll (2^{19}+1)q$).
3. **Expository compression (`report.md:139`)**: Passing to the uniform closure of $(U_{W_i})$ invokes 1-Lipschitz compactness without noting that every $U_W$ obeys uniform coefficient decay $a_{W,k} \in q^{k-1}\mathbb Z_p$, which guarantees that the uniform closure remains inside $\mathcal U$ (and $p$-adic uniform convergence preserves finite normalized tails mod every $q^N$).
4. **Terminology clarity (`report.md:8,54,327`)**: Distinguish Fan–Liao admissible $q$ (even $e$) from structural-class (4) $q$ (any $e \ge 1$) upfront, and note that $b = \lceil k_0/12 \rceil$ in §7 need not be even because (11) holds for all integers $b \ge 2$.

---

## Verdict Ledger

| Target | Component & References | Audited Claim(s) | Red-Team Rigor Tier | Verdict | Notes |
|---|---|---|---|---|---|
| **T1** | §2–§3 Carry steering, eqs. (2)–(7), weighted bound & $q=9$ (`report.md:23-35,54-133`) | $4B+4 \le q$ ($q \ge 25$), $\inf_y \dim_H F_q(y) \ge (q-2B)\log_q 2$, $q=9 \implies \log_9 14 > 1/2$, $k=q+1$ steering without E lemma | `[PROVED — PAPER]` / `[EXACT COMPUTATION]` | **PASS** | Sharp edge $q=25$ ($4B+4=24 \le 25$) and $q=9$ weighted branching $D_1=14$ verified constructively on real $p$-adic trees. |
| **T2** | §4 Smoothing-to-fibers & local Ahlfors obstruction, eqs. (8)–(9) (`report.md:135-167`) | Uniform measure bounds via (8); $R = D/L^2 \equiv 1 - 4u \pmod{q^2}$ generates $1+q\mathbb Z_p$ for odd $p$; local regularity fails at $k=q$; $k_{\rm loc}=q+1$ for $q \ge 2^{20000}$ | `[PROVED — PAPER]` | **PASS-WITH-MINOR-FIX** | Obstruction (9) and $p=2$ exclusion airtight. Minor expository fix (M3) on why uniform closure stays in $\mathcal U$. |
| **T3** | §5 Guarded multi-comparison pressure descent, eqs. (10)–(15) (`report.md:169-242`) | Guarded factorization mod $q^j$, $C_{v+1}/C_v \ge 1/2$, stabilizer factor $q$ in (15), pair AM-GM & eq. (11) for even $k \ge 4$ | `[PROVED — PAPER]` | **PASS** | Guarded factorization holds even mod $q^{m+1}$ (zero leakage). Unbalanced signs after releasing 2 coords and odd $k/2$ limsup both hold cleanly. |
| **T4** | §6–§7 Higher-jet matching faces, real Parseval Gaussian sums & thresholds, eqs. (1), (16)–(18) (`report.md:243-338`) | $\Delta_T Z \equiv 2^D a_1 u^{j-1} \pmod{q^j}$, $R_j \ge \frac{1}{32}48^{r_j}$, real lift & summation order, $P_l \le \log q - (\frac{1}{2}+\frac{1}{90})\log l$ for $\log_2 l \ge 16384$, $q \ge 2^{20000}$, linear bound $(2^{19}+1)q$ | `[PROVED — PAPER]` | **PASS-WITH-MINOR-FIX** | All §6 and §7 large-$q$ constants independently verified to 60 digits. Minor scope omission (M2) for structural-class $q \in \{11..23\}$ in linear bound proof (`report.md:329`). |
| **T5** | §7–§9 Computable pressure recursion (19), `verify_r7_a.py`, & $q=9$ depth-5 verification (`report.md:39-48,339-394`; `verify_r7_a.py:13-365`) | Valid upper enclosure `uplog`, recursion (19) table (`9:61`, `25:259`, `49:643`, `81:1235`, `121:2047`, `169:3095`), $q=9$ depth-5 minima & cuts | `[EXACT COMPUTATION]` | **PASS-WITH-MINOR-FIX** | All 6 Fan–Liao table entries, `uplog`, and $q=9$ depth-5 counts/cuts independently confirmed. Code bug (M1) in `verify_r7_a.py:56` on non-Fan-Liao $q \in \{11,13,17,19,23\}$. |
| **Overall** | Headline theorem eq. (1) & $k_{\rm loc} = q + 1$ (`report.md:8-18`) | $k_{\rm cov}=q-1, k_{\rm pos}=k_*=k_{\rm reg}=q, k_{\rm loc}=q+1$ for $q \ge 2^{20000}$ | `[PROVED — PAPER]` | **PASS** | Survives intact; no mathematical gap in the proof chain. |

---

## Detailed Audit by Target

### Target 1: §2–§3 Carry Steering & All-Size Dimension Bounds (eqs. (2)–(7))

[PROVED — PAPER] **Verdict: PASS**

1. **Transfer equations (4)–(7) (`report.md:54-87`)**:
   - In the Fan–Liao case, conjugating $w_s$ by the unit $C = \sqrt{1 - 1/a} \equiv 1 \pmod q$ gives $C^{-1} w_s(Cx) = ux + s\sqrt{1 + u^2 x^2}$, whose formal Taylor coefficients divide only by powers of $2$ (invertible for odd $p$), placing it in the structural class (4).
   - Inductive derivation of $U_W(x) \equiv (1 + u h_W)x + \frac{1}{2} u \sigma_W x^2 \pmod{q^2}$ (eq. (5)) and the equal-plus-count carry difference $j'(s) - j'(\tilde s) \equiv -\frac{1}{2} \sum_i h_i (s_i - \tilde s_i) \pmod q$ (eq. (7)) are algebraically exact.
2. **Escape from E (`report.md:93`)**:
   - At root, $\sum U_i(x) = qx$ is nonconstant; after any mixed column, $\sum \sigma_i = 2r - q \not\equiv 0 \pmod q$ makes the $x^2$-coefficient nonzero mod $q^2$; pure steps compose with the injective branch $b_s$ and preserve nonconstancy. Translating a nonzero restricted series to an accumulation point of $K'$ yields a dominant leading term, excluding all-E infinite continuations (even after prescribing a pure step at E).
3. **Permanent-pair steering and capacity checks (`report.md:95-116`)**:
   - Under $4B + 4 \le q$ ($B = \lceil \log_2 q \rceil$), reserving $B$ bank pairs and $1$ extra pair leaves $q - 2B - 2 \ge 2B + 2 \ge 1$ singletons, so fillers realize every plus count in $[0, q-2]$ with parked pairs kept equal.
   - Step 1–3 of moving $z \mapsto z + 2\tau$ (avoiding $0 \pmod q$): if both orientations in Step 3 were blocked at I, then $b - z_0 \equiv \tau$ and $b + z_0 \equiv -\tau \pmod q$, giving $-2z_0 \equiv 2\tau \pmod q \implies z + 2\tau \equiv 0 \pmod q$, contradiction.
   - **Sharpness of $4B + 4 \le q$**: Check 1 uses $z_{\rm ex} = B + 1$, giving circular separation $2(B+1) \le q/2$ and distance $\ge B + 1$ from $0$. After Check 1, $z_{\rm ex}' \in \{B, B + 2\}$. In Check 2, the circular separation for $z_{\rm ex}' = B + 2$ is $\min(2B + 4, q - (2B + 4)) \ge 2B \iff 4B + 4 \le q$.
   - Exhaustive check over odd prime powers $9 \le q \le 200$ in [verify_r7_rt_a.py](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round7/r7-redteam/verify_r7_rt_a.py) confirms $4B + 4 \le q$ fails **precisely** for $q \in \{9, 11, 13, 17, 19, 23\}$ and holds for all $q \ge 25$. At the sharp edge $q = 25, B = 5$ ($4B + 4 = 24 \le 25$), end-to-end constructive execution on general asymmetric (4) branches reaches $5 \le j \le 20$ and covers all 25 residues modulo $25$.
   - At $k = q + 1$, counts $[1, q]$ allow splits and $[0, q-1], [2, q+1]$ allow either equal sign for every residue mod $q$, so steering requires no E lemma and works from arbitrary simultaneous histories (tested constructively at $k = 26$ starting from a flat history mod $25^2$).
4. **Weighted lower bound and $q = 9$ (`report.md:118-133`)**:
   - $4L + 4 \le q$ with $L = \lfloor \log_2 \sqrt{q} \rfloor$ holds for every odd prime power $q \ge 9$ (at $q = 9$, $L = 1$, $4L + 4 = 8 \le 9$).
   - At $q = 9, L = 1, w_1^* = 4$, the nine cyclic sums $W(j) + W(j+4)$ are $[35, 36, 28, 28, 36, 35, 22, 14, 22]$, so $D_1 = 14$ and $\inf_y \dim_H F_9(y) \ge \log_9 14 \approx 1.201 > 1/2$. Independently confirmed on actual depth-$(n_0+1)$ trees across all 5 Fan–Liao $A$ values $\times$ 6 targets (`30` pairs), plus $D_L$ exact match at $q = 25, 49, 81$.

---

### Target 2: §4 Smoothing-to-Fibers & Local Ahlfors Regularity Failure (eqs. (8)–(9))

[PROVED — PAPER] **Verdict: PASS-WITH-MINOR-FIX**

1. **Conditioning & measure bounds (`report.md:137-147`)**:
   - Eq. (8), $\pi_y(P) = 2^{-kn} q^n g_P(t) / g(y)$, is consistent under cylinder refinement because $g_P(t) = 2^{-k} q \sum_{s \text{ compat}} g_{Ps}(t'(s))$ for continuous densities. Whole-fiber two-sided $\mathcal H^{s_k}$ bounds need only $g(y) \ge c_0 > 0$ at the root and uniform $g_P(t) \le C_0$; local Ahlfors regularity requires uniform $g_P(t) \ge c_1 > 0$ on all compatible products $P$.
   - **[Minor Fix M3 — Expository compression at `report.md:139`]**: Line 139 passes to the closure of equal-length history tuples $(U_{W_i})$ in the uniform topology on 1-Lipschitz functions and invokes continuous densities of $M$-fold tail sums after finite steering prescriptions. In $p$-adic analysis $C(\mathbb Z_p, \mathbb Z_p)$ is strictly larger than $\mathbb Z_p\langle x \rangle$, so a reader may question whether limit functions remain in $\mathcal U$. The argument is nonetheless **completely valid** for two reasons: (i) in the ultrametric uniform topology, $U_i^{(r)} \to V_i$ implies exact congruence $U_i^{(r)}(x) \equiv V_i(x) \pmod{q^N}$ for all $x \in \mathbb Z_p$, so finite normalized tails $[V_i \circ W'_i]/u^{n'}$ are uniform limits of elements of $\mathcal U$, transferring the uniform Cauchy convergence of finite residue densities directly; and (ii) by induction on word length, every $U_W(x) = \sum_{k \ge 1} a_{W,k} x^k$ satisfies $a_{W,k} \in q^{k-1} \mathbb Z_p$, so the uniform closure is literally a compact subset of $\mathcal U$. Adding one sentence recording $a_{W,k} \in q^{k-1}\mathbb Z_p$ makes line 139 self-contained.
2. **Local obstruction at $k = q$ (`report.md:148-167`, eq. (9))**:
   - $S = b_+$ has fixed point $\xi \equiv 1 \pmod q$ with $L = S'(\xi)/u \equiv 1 + u \pmod{q^2}$; $T = b_+ \circ b_-$ has fixed point $\zeta \equiv 1 \pmod q$ with $b_-(\zeta) \equiv -1 \pmod q$ and $D = T'(\zeta)/u^2 \equiv (1-u)^2 \equiv 1 - 2u \pmod{q^2}$. Thus $R = D/L^2 \equiv 1 - 4u \pmod{q^2}$.
   - **Why $p = 2$ is excluded**: For odd $p$, $v_p(4u) = e$, so $v_p(R^{p^j} - 1) = e + j$ and $\langle R \rangle$ exhausts $1 + q\mathbb Z_p \pmod{q^m}$. For $p = 2$, $v_2(4u) = e + 2 > e$, so $\langle R \rangle$ generates at most an index-$4$ subgroup (verified in `verify_r7_rt_a.py` at $q=16, m=3$: order $64 < 256$).
   - Factoring out $S^m$ yields $U_{W_i}(x) \equiv (Q_i'(\xi)/u^{N-m}) U_{S^m}(x) \pmod{q^m}$ (higher Taylor terms are divisible by $q^{m+1}$ since $a_{Q_i,k} \in q^{k-1}\mathbb Z_p$ and $u^m \mid S^m(x) - S^m(0)$). Since $T^h \xi \equiv \zeta \pmod{q^{2m}}$ for $h \ge m$, incrementing $r_i \mapsto r_i + 1$ multiplies the coefficient by $R \pmod{q^m}$. Because every coefficient is $1 \pmod q$, the negative sum of the first $q-1$ coefficients is also $1 \pmod q$ and can be matched by the $q$-th coordinate.
   - Iterating with $m$ all-plus columns yields a single target $y^*$ with depth-$N_m$ balls containing at most $2^m$ depth-$(N_m + m)$ descendants (all pure E steps), forcing $1 \ll (2q/2^q)^m \to 0$ against any local Ahlfors regularity at $s_q$. Independently verified in `verify_r7_rt_a.py` across all five $A$ values at $q=9$, asymmetric (4), and $q=25$ with non-empty distinct prefixes, including exact $2^3 = 8$ E-only descendants below the $N=77$ flat node at $q=9, A=5, m=3$.
   - Combined with §3 and §7, this proves $k_{\rm loc} = q + 1$ for $q \ge 2^{20000}$.

---

### Target 3: §5 Guarded Multi-Comparison Pressure Descent (eqs. (10)–(15))

[PROVED — PAPER] **Verdict: PASS**

1. **Submultiplicativity & eq. (10) (`report.md:171-185`)**:
   - Even-$l$ submultiplicativity of $H_l(n)$ follows by conditioning on first-block prefixes and applying Fourier inversion + Hölder to tail match probabilities, yielding $P_l = \lim_n n^{-1}\log_2 H_l(n) \le m^{-1}\log_2 H_l(m)$.
   - For odd $q$, $\{|\cos(2\pi r/q)| : r \bmod q\} = \{|\cos(\pi j/q)| : j \bmod q\}$, so $H_l(1) = q C_l$. The Gaussian bound $C_b \le 1/q + \sqrt{2/(\pi b)}$ holds by $\cos x \le e^{-x^2/2}$ on $[0, \pi/2]$ and decreasing integral comparison.
2. **Derivative comparison (12) & guarded factorization (13)–(14) (`report.md:194-225`)**:
   - Eq. (12) holds even when $W_0 = \emptyset$ and $U \in \mathcal U$ is arbitrary: $U'(b_s(z))/U'(b_{-s}(z)) = \text{unit const} + O(q^2 z)$, while $b_s'(z)/b_{-s}'(z) = 1 + 2suz + O(q^2 z^2)$.
   - **Zero cross-block carry leakage**: Because each guard $G_{i+1}$ contracts by $q^{-m}$, inputs to $V_i$ agree mod $q^m$, and since $V_i'(y)/q^m$ has nonconstant terms divisible by $q$, the ratio $V_i'(y_i)/V_i'(\tilde y_i) \equiv 1 \pmod{q^{m+1}}$. Likewise inputs $V_i(y_i), V_i(\tilde y_i)$ to $G_i L_i, G_i \widetilde L_i$ agree with $V_i(0)$ mod $q^m$, so the derivative ratio factors **exactly mod $q^{m+1}$** (one full order sharper than the needed mod $q^j$, $j \le m$). Exhaustively confirmed in `verify_r7_rt_a.py` for $b=3$, nontrivial $U$, and asymmetric (4) branches.
   - **Log-convexity & delay cancellation**: For $X = |\cos(\pi J/q)|$, moment log-convexity gives $C_{v+1}/C_v \ge C_1/C_0 = C_1 \ge C_2 = 1/2$ for all $v \ge 0$ (including $v = 0$). Thus $C_{b_t} \le 2^{b - b_t} C_b$ and $\sum_{t < j} (b - b_t) = \sum_{i=1}^b r_i$, canceling identically against the delay-vector probability bound $2^{b - \sum r_i}$ to give (14): $\mathbb E \sum_c \rho_j(c)^2 \le 2^b j^b C_b^j$. Confirmed by exact rational collision calculations at $q = 9$ for $a_0 = 2$ ($m=3$) and $b = 2$ ($m=2$).
3. **Partial $p$-conductors in (15) (`report.md:227-234`)**:
   - On the shell $S_j = \{h \bmod q^j : q \nmid h\}$, each unit-orbit element has stabilizer size $p^{v_p(h)} < q$, giving $\|T_a\|_{\ell^2(\mathcal O)}^2 \le p^{v_p(h)} \sum \rho_j^2 < q \sum \rho_j^2$. Triangle inequality on each orbit, embedding $S_j \hookrightarrow \mathbb Z/q^m\mathbb Z$, Jensen, and (14) yield (15). Verified numerically on worst-case $v_3(h) = 1$ point masses at $q = 9, j = 2$.
4. **Pair AM-GM, unbalanced signs, & parity in (11) (`report.md:236-242`)**:
   - For every even $k \ge 4$, $\prod_{i=1}^k a_i \le \binom{k}{2}^{-1} \sum_{i < l} (a_i a_l)^{k/2}$ is exact.
   - Removing two coordinates from the $k$-fold prefix match can leave unbalanced signs ($k/2 - 2$ pluses and $k/2$ minuses), which is harmless because $|\widehat\mu_N(-h)| = |\widehat\mu_N(h)|$ still yields the Fourier/Hölder bound $q^{-N} H_{k-2}(N)$ (valid down to $k = 4$, where $k - 2 = 2$).
   - Since $k$ and $k - 2$ are even, $n^{-1}\log_2 H_k(n) \to P_k$ and $N^{-1}\log_2 H_{k-2}(N) \to P_{k-2}$ are genuine limits; even when $k/2$ is odd, $\limsup_m m^{-1}\log_2 H_{k/2}(m) = P_{k/2}$ suffices on the RHS upper bound. For $P_k > 0$, the low-frequency exponent $(a_0 + 1 - \epsilon)P_k$ is strictly below $(a_0 + 1)P_k$, so letting $\epsilon \downarrow 0$ rigorously yields (11).

---

### Target 4: §6–§7 Higher-Jet Matching Faces, Real Parseval Gaussian Sums, & Explicit Thresholds (eqs. (16)–(18), (1))

[PROVED — PAPER] **Verdict: PASS-WITH-MINOR-FIX**

1. **Matching faces eq. (17) (`report.md:253-267`)**:
   - Treating $u$ formally and reducing sign polynomials mod $s_i^2 = 1$ (using $2 \in \mathbb Z_p^\times$ so $c_{s_i, h}$ is affine in $s_i$):
     - $X_i$ has sign-degree $\le v + 1$ at order $u^v$.
     - $(X_a^+ - X_a^-)/2 = 1 + O(u^2)$ has degree $\le v$ at order $v \ge 2$.
     - $D_i$ ($i < a$) has degree $\le v + 1$ at order $v \ge 1$, with $v = 1$ equal to $s_i s_{i+1}$ for $i < a - 1$ and $0$ for $i = a - 1$.
     - Crucially, the outer divided difference $D_0 = a_1 + u \frac{R_0(X_1^+) - R_0(X_1^-)}{X_1^+ - X_1^-}$ has degree strictly $< 2v$ for all $v \ge 1$ regardless of the degree of $R_0$, because all order-zero factors are powers of the single sign $s_1$ (or $\pm 1$ if $a=1$), reducing mod $s_1^2 = 1$ to degree $\le 1$, so total degree is $\le 1 + 2(v - 1) = 2v - 1 < 2v$.
   - Hence order $r$ achieves degree $2r$ uniquely via $r$ disjoint nearest-neighbor edges, which are uniquely reconstructed from their endpoint set, yielding $\Delta_T Z \equiv 2^D a_1 u^{j-1} \pmod{q^j}$ independent of all complementary signs. Stress-tested in `verify_r7_rt_a.py` across all 27 faces at $q = 9$ (mod $9^8$) and all 8 faces at $q = 25$ (mod $25^5$) with $a_1 = 4 \ne 1$, degree-11 $U$, and asymmetric (4) branches.
2. **Real lift, Parseval (18), & frequency summation (`report.md:268-308`)**:
   - Combinatorial count $R_j = \binom{j - 2r_j - 1}{r_j} \ge \frac{1}{32} 48^{r_j}$ holds for all $r \ge 0$ (verified analytically via $21e/48 > 9/8$ and $8e < 32$, and by exact integer check for $r = 1 \dots 500$).
   - Near condition $1 - |A_h| \le 2^{-m - 2D_* - 12}$ with $1 - \cos(2\pi x) \ge 8x^2$ on $[-1/2, 1/2]$ yields both $\|x_h\|_\infty \le 2^{-D_* - 7.5} < 2^{-D_* - 4}$ and Parseval (18).
   - For two near frequencies with $h - h' \equiv q^{m-j} v \pmod{q^m}$, $|\Delta_T(x_h - x_{h'})| \le 2^{D_j} \cdot 2 \cdot 2^{-D_* - 4} \le 1/8 < 1/4$, forcing $\Delta_T(x_h - x_{h'})$ to equal the same real number in $(-1/4, 1/4)$ at all complementary signs. Averaging gives constancy of $b_T(h)$ on classes mod $q^{m-j+1}$ and separation $\ge 1/(2^{D_j} q)$ across distinct extensions of a residue mod $q^{m-j}$. Empirically verified on 81 near frequencies at $q = 1681, m = 4$ (including an $r=1, D=3$ matching face: 1458 constant pairs and all 3240 separated pairs).
   - Summing in order $j = 1, 2, \dots, m$ (from highest frequency digit $d_{m-1}$ down to $d_0$) properly keeps all later-$j$ factors constant at each step.
3. **Explicit constants & telescoping amplification (`report.md:307-338`)**:
   - Every inequality verified in exact rational and 60-digit `Decimal` arithmetic in `verify_r7_rt_a.py`:
     - Gaussian integral constant $\sqrt{\pi/8} \approx 0.6267 < 1 = C$; $2 + 2\sqrt{32} \approx 13.31 < 32 = C'$; near-part additive constant $5 + \frac{25}{48}\log_2 3 \approx 5.826 < 7$.
     - At $t = \log_2 l \ge 16384$: $2^{t/8 - 14} \ge 2^{2034} \gg t^2$, $\log_2 e > 3/4 \implies \text{Far} \le q^m l^{-m}$, combined additive constant $\le 8$, and $(\frac{3}{256} - \frac{1}{90}) \cdot 16384 \approx 9.956 \ge 8$ with $\log_2 3 > 3/2$. Thus (16) holds cleanly for all even $l$ with $2^{16384} \le l \le q$.
     - Telescoping identity $\prod_{r=1}^i 2 \frac{1 + 6b/k_r}{1 + 12b/k_r} = 2^i \frac{1 + 6b/k_i}{1 + 6b/k_0}$ is exact (convexity $P_{k-2} - P_k \le \frac{4}{k}(P_{k/2} - P_k)$ holds for all $k \ge 4$).
     - §7 Bullet 1 ($q \ge 25$, $k_0 = 16q$, $b = q$): $C_q \le q^{-1/2}$ ($D = 0$), $G_{k_0} \ge 1$, $\frac{8}{11} Q > \frac{1}{2} Q$ at $i = \lceil \log_2 Q \rceil$. Exact.
     - §7 Bullet 2 ($Q \ge 20000$, least even $k_0 \ge q^{0.99}$, $b = \lceil k_0/12 \rceil$): note $b$ need not be even since (11) applies to every integer $b \ge 2$ (**Minor Note M4**); $G_{k_0} \ge 0.006 Q$, $-\log_2 C_b \ge \frac{1}{2}\log_2 k_0 - 3$, $D = 0.005 Q + 3 \implies G_{k_0} - D \ge 0.00085 Q > 0.0008 Q$, $1 + 6b/k_0 < 1.501 < 3$, and $2^{11} \cdot 0.0008 / 3 \approx 0.5461 > 1/2$. Thus $P_l = 0$ for $l = 2^{11} k_0$, and $l + 1 + 2B \ll q$ (as $q^{0.01} \ge 2^{200}$).
     - One-factor exponential shell smoothing ($n = 3m + i$, Jensen + Cauchy–Schwarz + stabilizer multiplicity $< q$) gives uniform convergence of continuous densities for $M = l + 1$ factors.
   - **[Minor Fix M2 — Scope omission at `report.md:329`]**: Line 329 proves the all-$q$ linear bound $k_{\rm reg}, k_{\rm loc} \le (2^{19} + 1)q$ by invoking Bullet 1 for $q \ge 25$ ($Q < 20000 \implies \lceil \log_2 Q \rceil \le 15 \implies 16 \cdot 2^{15} = 2^{19}$, plus $1 + 2B < q$) and the table for $q = 9$. This is complete for Fan–Liao ($e$ even), but leaves the five structural-class (4) odd primes $q \in \{11, 13, 17, 19, 23\}$ unproved in the prose. Recursion (19) closes all five immediately (`M + q - 1 <= 243 << (2^{19}+1)q`).

---

### Target 5: §7 Computable Pressure Recursion (19), `verify_r7_a.py`, & $q = 9$ Depth-5 Computations

[EXACT COMPUTATION] **Verdict: PASS-WITH-MINOR-FIX**

1. **Validity of `uplog` and recursion (19) (`report.md:339-345`, `verify_r7_a.py:13-57`)**:
   - `uplog(a, b)` maintains $(a_0/b_0)^{2^{20}} \le 2^e (x/t)$ with outward rounding at every step, and `max(0, (x-1).bit_length() - 72)` strictly upper-bounds $\log_2(x/t)$ for all $x \ge t = 2^{72}$. Audited against 60-digit `Decimal` across all calls for $q \in \{9, 25, 49, 81\}$: strict upper enclosure within $\le 2$ ULPs everywhere.
   - Recursion (19) rearranges (11) validly for even $k \ge 4$ (interpolating odd $k/2$ via convexity $2 P_{k/2} \le P_{k/2-1} + P_{k/2+1}$). Hitting $U_k = 0$ rigorously rules out $P_k > 0$.
   - Independent 60-digit `Decimal` implementation in `verify_r7_rt_a.py` reproduces every single entry of the §1 table (`report.md:39-47`) with zero grid-rounding loss:
     - $q = 9$: $l = 52$, sufficient $= 61$
     - $q = 25$: $l = 248$, sufficient $= 259$
     - $q = 49$: $l = 630$, sufficient $= 643$
     - $q = 81$: $l = 1220$, sufficient $= 1235$
     - $q = 121$: $l = 2032$, sufficient $= 2047$
     - $q = 169$: $l = 3078$, sufficient $= 3095$
2. **[Minor Fix M1 — Confirmed code bug in `verify_r7_a.py:56`]**:
   - Line 56 returns `k, k+1+min(2*(q-1).bit_length(), q-1)`.
   - On the five non-Fan-Liao structural-class sizes $q \in \{11, 13, 17, 19, 23\}$, $4B + 4 > q$, so §3's $2B$-variable bank controller does not exist and §2 (`report.md:61`) requires the fallback $M + q - 1$, NOT $M + 2B$. Yet `min(2*B, q-1)` selects `2*B`, understating the proved sufficient arity:

     | $q$ | $B = \lceil \log_2 q \rceil$ | $4B + 4$ | Certified $l$ | True sufficient $M + (q - 1)$ | `verify_r7_a.py:56` output | Understatement |
     |---:|---:|---:|---:|---:|---:|---:|
     | 11 | 4 | 20 ($>11$) | 72 | 83 | 81 | $-2$ |
     | 13 | 4 | 20 ($>13$) | 94 | 107 | 103 | $-4$ |
     | 17 | 5 | 24 ($>17$) | 142 | 159 | 153 | $-6$ |
     | 19 | 5 | 24 ($>19$) | 166 | 185 | 177 | $-8$ |
     | 23 | 5 | 24 ($>23$) | 220 | 243 | 231 | $-12$ |

   - **Fix**: Replace line 56 with `B = (q-1).bit_length(); return k, k + 1 + (2*B if 4*B + 4 <= q else q - 1)`.
   - This bug is never triggered by `verify_r7_a.py`'s `__main__` test list `(9, 25, 49, 81, 121, 169)` because $2B = q - 1 = 8$ at $q = 9$ and $4B + 4 \le q$ for all $q \ge 25$.
3. **$q = 9$ depth-5 computations (`report.md:372-394`, `verify_r7_a.py:80-158`)**:
   - Independently re-verified $A = 5$ and $A = 23$ (the two lowest depth-5 minima in the table) via direct sparse cyclic convolution (no Kronecker bit-packing) and independent multiset DP cut at $\beta = 512/9$, plus depth-3 eventually-fixed counts ($A = 5 \to 92$, $A = 8 \to 1334$). Every single number, minimizing target $y$, path vector $N_1, \dots, N_5$, diagonal minimum, and reduced rational cut $T_5$ matches `report.md` bit-for-bit.

---

## Final Judgment on Survival of Main Claims

- **`k_* = k_reg = q` for all admissible $q \ge 2^{20000}$ (eq. (1)):** **SURVIVES INTACT** (`[PROVED — PAPER]`).
- **`k_loc = q + 1` for all admissible $q \ge 2^{20000}$:** **SURVIVES INTACT** (`[PROVED — PAPER]`).
- **All-size bounds (eqs. (2)–(3)), $q = 9$ bound $\log_9 14$, tabulated sufficient arities, and linear bound $(2^{19}+1)q$:** **SURVIVE INTACT** (with trivial fixes M1–M2 for structural-class odd primes $11..23$ and minor expository polish M3–M4).
