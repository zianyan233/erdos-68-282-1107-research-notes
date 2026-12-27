<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# Round 6 Independent Adversarial Audit · Tracks R6-O and R6-X

## 1. Executive Summary and Overall Verdicts

**[PROVED — PAPER] Overall audit outcome: ZERO `FAIL / REFUTED` claims in either [r6-O/report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round6/r6-O/report.md) or [r6-X/report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round6/r6-X/report.md).** Every theorem, lemma, countermodel, finite certificate, external literature invocation, and adversarial separation survives independent mathematical and exact computational scrutiny under its stated hypotheses.

* **Track `R6-O` overall verdict: `PASS WITH MINOR FIXES` (`[PROVED — PAPER]` / `[EXACT COMPUTATION]`).**
  Theorems 1–5, the 19-turn minimum certificate `84479983321351680424742952297815348917095`, and the separations against [r4-P/report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round4/r4-P/report.md) Theorem 5 and [r5-O/report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round5/r5-O/report.md) Theorem 5 are mathematically sound. Minor precision fixes are:
  1. In Theorem 1 item 1, replacing $u \equiv 3,5 \bmod 6$ by the stabilized test $u \equiv 11 \bmod 18$ changes the period from $6 \cdot 559^N$ to $18 \cdot 559^N$ and halves the class count from $12 \cdot 4^N$ to $6 \cdot 4^N$ ($4^N$ with the extra gap); in the proof of Theorem 1, "integral polynomial" in $u = r + p z$ means $p$-integral ($\mathbb Z_{(p)}[z]$), not $\mathbb Z[z]$.
  2. In the §3 eight-cycle corollary ($\log[B_{j+r} - B_j]_{\{2,11,13\}} = o(\log B_j)$), the inherited Theorem 3 quantifier $j \to \infty$ (growing capped lookback before $B_j$) should be stated explicitly inside the display sentence: at $j = 0$ (zero lookback), lifting a 13-adic fixed point of $\Phi$ yields legal turns with $\log[B_1 - B_0]_{\{2,11,13\}} > \frac{1}{2}\log B_0$ (explicit witness $B_0 = 8560503484567065997$ with $v_{13}(B_1 - B_0) = 10$), and $\ge \frac{2\log 13}{\log(1024\cdot 121\cdot 169)}\log B_0 - O(1)$ even among $l$-turn legal seeds.
  3. In the §4 exit bound, $\gcd(M_i, M_{i+1}) \mid D^4 e^2(e^2 + 12)$ is valid as printed, and the sharper divisor $D^3 |e|(e^2 + 12)$ already holds before multiplying by the extra factor $D e$.

* **Track `R6-X` overall verdict: `PASS` (`[PROVED — PAPER]` / `[EXACT COMPUTATION]`).**
  Theorems 1–3, the Evertse–Ferretti parametric subspace extraction, the $49/648$ mean $\ell^1$ price and its scalar relaxation sharpness, the finite rational shadow bound $\log B_0 > L_{T-K}/10$, the §4 adaptive schedules and block-replacing package stress test, and the §5 parity ledger and unit-cascade cubic cost all check line by line.
  * **Scope-sharpening finding on §5.3 / Theorem 3:** Exhaustive inspection below the polynomial cutoffs ($5 \le n \le 128$ odd squarefree and $3 \le u \le 1509$ for $n = 2u$ even squarefree) establishes that **no** ordinary root $n \ge 4$ has a gap-1 cubefree unit continuation, so no large-$n$ threshold beyond $n \ge 4$ is needed once three lookahead unit steps exist. Conversely, our 3-step finite unit witness $1/35 \to 1/1260 \to 1/45360 \to 1/228659760$ achieves $N = 3$ consecutive cubefree square gaps ($1, 36, 9$) with $C = 0$, $J_i = \emptyset$, and $|U(35)| - |U(228659760)| = 0$, giving $N = 3 > 2$ on the right-hand side of (11) immediately before step 4 leaves the unit family. This confirms that §5.3's restriction to an infinite unit tail (specifically, three subsequent unit transitions) is strictly necessary.

* **[OPEN] Termination and `xhigh` escalation:** Neither HighExclusion nor Erdős #282 (odd or square variant) is resolved. Both `xhigh: No` recommendations are accurate.

* **[EXACT COMPUTATION] Standalone adversarial verification:** [verify_r6_rt_ox.py](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round6/r6-redteam/verify_r6_rt_ox.py) uses only the Python standard library (`int`, `fractions.Fraction`, zero floating point, zero sibling imports) and exits `0` under `python3 -B`. Both original verifiers [verify_r6_o.py](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round6/r6-O/verify_r6_o.py) and [verify_r6_x.py](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round6/r6-X/verify_r6_x.py) also exit `0`.

---

## 2. Consolidated Verdict Ledger

Rigor tiers reflect the mathematical status of the **audit conclusion** across the seven mandatory labels (`[LEAN VERIFIED]`, `[PROVED — PAPER]`, `[PROOF CANDIDATE]`, `[EXACT COMPUTATION]`, `[CONDITIONAL]`, `[CONJECTURE]`, `[OPEN]`). No new Lean build is claimed.

| Track | Claim / Target | Rigor Tier | Verdict | Key Audit Finding |
|---|---|---|---|---|
| `R6-O` | §1 row reduction, turn identity $T(b)$, label maps $F, H, J$ | `[PROVED — PAPER]` | `PASS` | $26^2\cdot 129(T(b)-b)=b^2 R(b)$ and parity alternation exact. |
| `R6-O` | Theorem 1 ($12\cdot 4^N \bmod 6\cdot 559^N$, nonroot terminal 13-digit) | `[PROVED — PAPER]` | `PASS WITH MINOR FIXES` | Count exact; stabilized test gives $6\cdot 4^N \bmod 18\cdot 559^N$; $J(r+pz)\in\mathbb Z_{(p)}[z]$. |
| `R6-O` | 3-adic stabilization to $9 \mid b$ | `[PROVED — PAPER]` | `PASS` | Reaches $9\mid b$ within $\le 2$ turns ($\le 3$ conservative) and $v_3(b)$ stays constant thereafter. |
| `R6-O` | 19-turn minimum `84479983321351680424742952297815348917095` & controls | `[EXACT COMPUTATION]` | `PASS` | Exhaustive $N=1,2,3$; 7-turn big-int + 19-turn widened guard; exits row 38 via $(26,35,5)\to 7$. |
| `R6-O` | 13-turn and 19-turn extra-gap separation | `[EXACT COMPUTATION]` | `PASS` | Extra-gap minima ($5.382\times 10^{29}$ at $N=13$; $1.022\times 10^{43}$ at $N=19$) strictly exceed unrestricted minima. |
| `R6-O` | Theorem 2 eq. (1) via Hsia–Silverman Thm 10 | `[PROVED — PAPER]` | `PASS` | Checked against published text: $h(1/u)=\log u$, $\infty$ gives $\log u$, $u\ge 5 \implies J(u)>u$. |
| `R6-O` | Effective piece bound eq. (2) ($\log_2^* N \le m + \log_2^* b_0 + O_K(1)$) | `[PROVED — PAPER]` | `PASS` | $p^{l-r}\mid u_{t+r}-u_t$, $T(b)<b^4$ for $b\ge 87$, $Y'\le 2^Y$, missing 13-sign cost $\le 1$ turn all hold. |
| `R6-O` | Theorem 3 eqs. (3)–(4) (pullback local degree $\le 2$, uniform concentration) | `[PROVED — PAPER]` | `PASS` | Odd $p\mid a$ order $\le -1$ and $a=2^m$ order $-(2+m)\le -3$ double in magnitude; mult $\le 2D$. |
| `R6-O` | §3 eight-cycle fixed-lag corollary | `[PROVED — PAPER]` | `PASS WITH MINOR FIXES` | Valid as $j\to\infty$; state $j\to\infty$ explicitly since $j=0$ admits $\log[B_1-B_0]_S > \frac{1}{2}\log B_0$. |
| `R6-O` | Theorem 4 eq. (5) (prime set $S$, disjoint carry stack $M_i^*$) | `[PROVED — PAPER]` | `PASS` | $9961=7\cdot 1423$, $28272=2^4\cdot 3\cdot 19\cdot 31$, $3877$; $\{M_0^*\}\cup\{U_q^*\}$ pairwise coprime and miss all $b_j, n_j$. |
| `R6-O` | §4 root-sign run length $\min(v_p(u^2+3),\text{cap})$ & exit bound | `[PROVED — PAPER]` | `PASS WITH MINOR FIXES` | $J(\xi)=\xi$ exact; printed $D^4 e^2(e^2+12)$ valid, sharper $D^3|e|(e^2+12)$ already divides $\gcd(M_i,M_{i+1})$. |
| `R6-O` | Theorem 5 eqs. (6)–(7) (rejected-boundary lcm law & chain nesting) | `[PROVED — PAPER]` | `PASS` | Injectivity on $\mathbb R_{>0}$ gives single chain; error $O_{a_0,b_0}((j+1)2^{j/2})$ and $V_j\leftrightarrow W_j$ exact. |
| `R6-O` | §5 two-step even-head parity exclusion & backward-pair bounds $3/2, 5/4$ | `[PROVED — PAPER]` | `PASS` | Odd $d_i \mid 2r_i+d_{i+1}$ (even) forces $z_{i+1}+s_{i+1}=2$; $(7/8+1/4)/(3/4)=3/2$, $(1/2+7/16)/(3/4)=5/4$. |
| `R6-O` | §5 separation from future actual spending up to $m=2j-\lceil 3\log_2(j+2)\rceil$ | `[PROVED — PAPER]` | `PASS` | Telescoping $\prod_{t<j}g_t < 2^j a_0$ and $\gcd(D_j,n_t)\mid P_{jt}(r_j)+L_{jt}d_t$ verified. |
| `R6-O` | §6 adversarial gate vs `R4-P` Thm 5 and `R5-O` Thm 5 | `[PROVED — PAPER]` | `PASS` | Exact nonzero boundary residues $25 L h_j \bmod (B_j-5)$ and $9\delta \bmod (B-9)$ separate both models. |
| `R6-O` | §6 external archive file references & `xhigh: No` | `[CONDITIONAL]` | `CONDITIONAL / SCOPE-LIMITED` | Hsia–Silverman and lab files verified directly; external odd-archive files outside workspace not inspected. |
| `R6-X` | §1 recursion, last-skip exclusion, ordinary cells, $(3/2)$ log growth | `[PROVED — PAPER]` | `PASS` | $1/(m+1)>1/m^2$ for all $m\ge 2$; $\Delta(n)<\min(n^{-2},4n^{-3})$ for $n\ge 4$; $b=\log 4$ exact. |
| `R6-X` | Theorem 1 eqs. (2)–(4) (Evertse–Ferretti setup, twisted height, net, $\delta$) | `[PROVED — PAPER]` | `PASS` | Checked against *Annals* 177 (2013) Thm 2.1; all $d\times d$ minors $\pm 1$; $D=1$ and $D=2$ ($\mathbb Q(\sqrt 2)$) verified. |
| `R6-X` | §2 determinant domination ($g\ge 3$) & $3(d-1)$ subspace visit cap | `[PROVED — PAPER]` | `PASS` | $((3/2)^{g-1}-2)(L_{j+1}-b)-O(1)\ge \frac{1}{4}(L_{j+1}-b)-O(1)>\log(d!)$ needs no upper growth bound. |
| `R6-X` | Theorem 2 eq. (5), $49/648$ constant, relaxation sharpness, transcendence | `[PROVED — PAPER]` | `PASS` | Past $O_m(1)/N$ absorbed into $C^{r+1}/N$ for all $N\ge 1, r\ge 0$; $m=4$ maximizes $(1-2(2/3)^m)/(2m)$. |
| `R6-X` | §3 finite rational shadow bound ($\log B_0 > L_{T-K}/10$) | `[PROVED — PAPER]` | `PASS` | $(5/2)(1/10)=1/4$ and $32/81-3/4=-115/324 < -3/16$; valid at terminal $n_T$ and $T=K>C^{r+1}+4$. |
| `R6-X` | §4.1–4.3 schedules, $\mathbb Q[\lambda]$-monomial gap, packages, progression (7) | `[PROVED — PAPER]` | `PASS` | Strict $\lambda>3/2$ gives $4/n_1^2<\Delta(n_0)$; eq. (6) RHS $\rho$ pays step $i\to i+1$; cross-block windows disjoint. |
| `R6-X` | §5.1–5.2 parity ledger (8), sharp cube charge, divisor (9)–(10), odd-$t$ lemma | `[PROVED — PAPER]` | `PASS` | Works at $p=2$ and valuation ties; $Q=h^2/\gcd(D',y^2)\in\mathbb Z_{>0}$ and $4D'>t^3$ hold for all $n\ge 4$. |
| `R6-X` | §5.3 gap-1 exclusion, Theorem 3 eq. (11), ordinary-nesting impossibility | `[PROVED — PAPER]` | `PASS` | Zero ordinary exceptions ($n\ge 4$) once 3 lookahead unit steps exist; finite 3-step witness $B_0=35$ proves lookahead necessary. |
| `R6-X` | §6 scope distinctions, archive provenance & `xhigh: No` | `[CONDITIONAL]` | `CONDITIONAL / SCOPE-LIMITED` | Evertse–Ferretti and lab notes 01–05 verified directly; external square-archive files outside workspace not inspected. |

---

## 3. Detailed Adversarial Audit: Track `R6-O`

### 3.1. `[PROVED — PAPER]` / `[EXACT COMPUTATION]` Theorem 1 and the 19-Turn Certificate

1. **Exact local admissibility and class count.**
   For $b = 26 u - 43$ with $u \ge 5$ odd, $b \ge 87 > 3 \cdot 26$, $b \equiv 3 \pmod 4$, and $\gcd(b, 26) = \gcd(-43, 26) = 1$ automatically. On the first row $(26, 43, 1)$, $y = b u$ requires $43 \mid y + 78 \iff 43 \mid u^2 + 3 \iff u \equiv 13, 30 \pmod{43}$, which forces $y \equiv -78 \equiv 8 \not\equiv 0 \pmod{43}$ (so $g_0 = 1$ automatically) and $v = \frac{26}{43}(u^2 + 3) - u$ odd. On the second row $(43, 78, 3)$, since $y, v$ are odd and $43 v = y + 78$, $\gcd(78, y v) = 3 \iff 3 \mid y$ and $13 \nmid y$.
   * At $p = 3$: at turn $0$, $3 \mid y_0 = (26 u_0 - 43) u_0 \iff u_0 \equiv 0, 2 \pmod 3$, which with $u_0$ odd gives $u_0 \equiv 3, 5 \pmod 6$. Thereafter $3 \mid y_t, v_t$ implies $3 \mid b_{t+1} = y_t v_t / 3$, persisting without further conditions at $3$.
   * Stabilization at $p = 3$: for $b = 3 z$, $T(3z)/3 = z + \frac{z^2((3z+43)^2 + 2028)}{26^2 \cdot 43} \equiv z + z^2 = z(z+1) \pmod 3$. If $u_0 \equiv 5 \pmod 6$ ($3 \mid b_0$), $z \mapsto z(z+1) \bmod 3$ reaches $0 \bmod 3$ in at most $2$ turns; if $u_0 \equiv 3 \pmod 6$ ($3 \nmid b_0$), explicit check modulo $27$ shows $9 \mid b_1$ when $u_0 \equiv 0, 6 \pmod 9$ and $b_1/3 \equiv 2 \pmod 3 \implies 9 \mid b_2$ when $u_0 \equiv 3 \pmod 9$. Thus $9 \mid b_t$ within **at most two turns** (confirming "within three turns"), and once $v_3(b) = e \ge 2$, $v_3\big(\frac{b R(b)}{26^2 \cdot 129}\big) = e - 1 \ge 1$ keeps $v_3(T(b)) = e$ constant.
   * At $p = 2$: for every odd $y$, $y(y + 78) \equiv 3 \pmod 4$, and $129 \equiv 1 \pmod 4$, so $b' = y(y+78)/129 \equiv 3 \pmod 4$ and $(b' + 43)/2 \equiv 1 \pmod 2$ automatically.
   * At $p = 13$: $13 \nmid y_t \iff u_t \not\equiv 0 \pmod{13}$ suffices to complete turn $t$ with $g_{2t+1} = 3$ and $\gcd(b_{t+1}, 26) = 1$. Starting turn $t+1$ ($0 \le t \le N-2$) additionally requires $13 \mid b_{t+1} + 43 \iff 13 \mid v_t^2 + 3 \iff u_t \equiv 6, 7 \pmod{13}$ (since $v_t \equiv -u_t \pmod{13}$). No $13$-root or $43$-root condition is required after turn $N - 1$, and $u \in \{1, 3\}$ yields $b = -17 < 0$ and $b = 35$ ($43 \nmid 12$).
   * Local expansion of $J = H \circ F$: for $p \in \{13, 43\}$ and $r^2 + 3 = p k_r$, expanding $J(r + p z)$ yields a polynomial in $\mathbb Z_{(p)}[z]$ ($p$-integral rational coefficients, not $\mathbb Z[z]$) whose linear coefficient is invertible modulo $p$ ($-9r \bmod 43$ at $p = 43$; $\frac{43 r}{3} \bmod 13$ at $p = 13$) and whose $z^2, z^3, z^4$ coefficients are divisible by $p$. Hence $J(x + p^k t) \equiv J(x) + c_1(r) p^{k-1} t \pmod{p^k}$ holds for every $k \ge 1$ (including $k = 1$, because $p$ already divides the higher coefficients).
   * Class counts: $2 \cdot 2^N \cdot (12 \cdot 2^{N-1}) = 12 \cdot 4^N$ modulo $6 \cdot 559^N$.
     * *Minor fix:* When item 1 replaces $u \equiv 3, 5 \bmod 6$ by the single stabilized class $u \equiv 11 \bmod 18$, the combined modulus becomes $18 \cdot 559^N$ and the class count becomes $6 \cdot 4^N$ (or $4^N \bmod 18 \cdot 559^N$ with the extra gap, versus $2 \cdot 4^N \bmod 6 \cdot 559^N$ unstabilized).

2. **Certificate and small-$N$ exhaustive checks.**
   * Exhaustive enumeration in [verify_r6_rt_ox.py](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round6/r6-redteam/verify_r6_rt_ox.py) over full periods confirms for $N = 1, 2, 3$:
     * Unrestricted counts $48, 192, 768$ modulo $6 \cdot 559^N$ and minima $2531, 223895, 5939111$.
     * Stabilized ($9 \mid b_0$) counts $24, 96, 384$ modulo $18 \cdot 559^N$ and minima $6327, 3729267, 291019491$.
     * Extra-gap counts $8, 32, 128$ modulo $6 \cdot 559^N$.
   * At $N = 19$, our independent solver reproduces `b_0 = 84479983321351680424742952297815348917095` ($9 \mid b_0$), directly replays 7 full big-integer turns (14 rows, reaching `2,137,873` bits), and replays all 19 turns (38 rows) under a widened exact modular guard $2 \cdot 26 \cdot 43 \cdot 9 \cdot 35 \cdot (26 \cdot 43 \cdot 3)^{19}$. Its 19th turn has marks $(9, 30)$ at $(13, 43)$ (non-returning terminal 13-residue $9 \notin \{6, 7\}$), and on **row 38** it exits index 5 immediately with $(a_{38}, d_{38}, g_{38}) = (26, 35, 5) \to a_{39} = 7$.
   * Requiring the extra gap increases the minimum at $N = 13$ from `51835687852798603429136023923` to `538200939041824084138448535663`, and at $N = 19$ to `10222214554232773224910735158587863473294099`.
   * The wraparound formula `c = 5 + t + ys[k % L] + (k // L - 1) * M` in [verify_r6_o.py](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round6/r6-O/verify_r6_o.py#L93) was checked across both $k = L$, $k = L + k_0$, and the boundary case $t = 0$ ($k_0 = L$): it enumerates candidates in strictly increasing order with no off-by-one gap.

### 3.2. `[PROVED — PAPER]` Theorem 2 (Independent Templates and Piece Bound)

1. **Verification against Hsia–Silverman Theorem 10.**
   Checked directly against Hsia–Silverman (*Pacific J. Math.* 249 (2011), §4, Theorem 10, p. 333): for $K = \mathbb Q$ ($d_v = 1$), finite place set $S_{\text{HS}} = \{\infty\} \cup \{p \in \{13, 43\} : l_p \ge 1\}$, and $x = 1/u$ ($u \ge 5$ integer), the height is $h(1/u) = \log u$. Each infinite string of preperiod $h \le K$ and period $r \le K$ ($r \ge 1$) defines a unique unit $\xi_p \in \mathbb Z_p^\times$ via contracting inverse branches of $J$, satisfying $J^{h+r}(\xi_p) = J^h(\xi_p)$. Since $\deg J = 4$, $\deg(J^{h+r} - J^h) = 4^{h+r} \ge 4$, so $\xi_p$ is algebraic over $\mathbb Q$. No integer $u \ge 5$ can equal $\xi_p$: for real $u \ge 5$, $b = 26u - 43 \ge 87 > 0$ implies $T(b) > b$, hence $J(u) > u$ and $J^{h+r}(u) > J^h(u)$. Since $u$ and $\xi_p$ are both $p$-adic units when $l_p \ge 1$, $|1/u - \xi_p^{-1}|_p = |u - \xi_p|_p \le p^{-l_p}$, contributing $\ge l_p \log p$, while $\beta_\infty = 0$ contributes $\log^+|1/u|_\infty^{-1} = \log u$. Thus $\sum_{p=13,43} l_p \log p > (1 + \epsilon)\log u$ yields $\sum_{v \in S_{\text{HS}}} \log^+|x - \beta_v|_v^{-1} > (2 + \epsilon) h(x)$, holding for only finitely many $u$ across the finitely many templates of complexity $\le K$. Conversely, CRT lifting within $[5, 5 + 18 \cdot 559^N)$ supplies $\log b_{\min} \le N \log 559 + O(1)$.

2. **Effective piece bound eq. (2).**
   For $b \ge 87$, $T(b) = \frac{b(b+43)(b^2+43b+2028)}{87204} < \frac{6}{87204} b^4 < b^4$, so $u_{t+r} < b_{t+r} \le b_0^{4^{t+r}}$. On a piece at turn $t$ of length $l > r$ and period $r \le K$, $u_t$ and $u_{t+r}$ share $l - r$ root signs; since $J(B_s) \subset \mathbb Z_p$ at both $p = 13$ and $p = 43$, $l - r$ inverse contractions give $p^{l-r} \mid u_{t+r} - u_t$. Strict monotonicity $u_{t+r} > u_t$ makes $u_{t+r} - u_t$ a positive integer, giving $l \le K + 4^{t+K} \log_2 b_0$ (which also covers $l \le r \le K$). With $Y_j = C_K(t_j + \log_2 b_0 + 1)$ and $C_K \ge 2K + 10$, $Y_{j+1} \le 2^{Y_j}$ holds at every piece step, yielding $\log_2^* N \le m + \log_2^* b_0 + O_K(1)$ after accounting for the at most one unprescribed terminal turn at $13$.

### 3.3. `[PROVED — PAPER]` Theorem 3 (Fixed-Place Concentration and the Eight-Cycle Lookback)

1. **Critical-point multiplicity $\le 2$ and Roth bound (4).**
   For $f_t(X) = \frac{X(X + d_t)}{a_t g_t}$ with $a_t > 1$, $\gcd(a_t, d_t) = 1$, and $g_t$ odd, the unique critical point $-d_t/2$ has critical value $v_t = -\frac{d_t^2}{4 a_t g_t}$.
   * If an odd prime $p$ divides $a_t$, then $p \nmid d_t$ gives $v_p(v_t) = -v_p(a_t g_t) \le -1 < 0 \le v_p(-d_r/2)$.
   * If $a_t = 2^m$ ($m \ge 1$), then $d_t$ and $g_t$ are odd, so $v_2(v_t) = -(2 + m) \le -3 < -1 \le v_2(-d_r/2)$.
   In both cases, negative $p$-adic valuation satisfies $v_p(f_s(x)) = 2 v_p(x) - v_p(a_s g_s) \le 2 v_p(x)$ on all subsequent rows because $v_p(d_s) \ge 0 > v_p(x)$. Hence an orbit under $P = f_{i-1} \circ \cdots \circ f_{i-k}$ hits at most one critical point, giving local degree $\le 2$ everywhere and root multiplicity $\le 2 D$ for cleared $V(X) = L_P^D G(P(X))$. At each $p \in S$, selecting a closest root $\beta_p$ in $\mathbb C_p$ forces $|\beta_p - \alpha|_p \le |z - \alpha|_p$ for every other root $\alpha \ne \beta_p$ by the ultrametric triangle inequality. Applying Hsia–Silverman Theorem 10 over $\mathbb Q$ to $z = b_{i-k}$ (where $\log^+|z - \beta_\infty|_\infty^{-1} = 0$ for large $z$, properly bounded below by $0$) yields (4), and exact pullback $b_i = P(b_{i-k})$ with $\log b_i = 2^k \log b_{i-k} + O_{k,A}(1)$ and $x_{i-k} \ge 2(3/2)^{2^{i-k}}$ yields (3) for both $D \ge 1$ and constant $G \ne 0$.

2. **Adversarial finding on the eight-cycle corollary (explicit $j \to \infty$ quantifier).**
   Applying Theorem 3 to the cleared polynomial $V_r(X) = L_r(\Phi^r(X) - X)$ evaluated at $b_{8j} = B_j$ proves $\log[B_{j+r} - B_j]_{\{2,11,13\}} = o(\log B_j)$ **as $j \to \infty$** (using lookback rows before $B_j$). This does **not** hold at $j = 0$ as $B_0 \to \infty$: in [verify_r6_rt_ox.py](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round6/r6-redteam/verify_r6_rt_ox.py), lifting a 13-adic fixed point of $\Phi$ produces the legal 1-turn seed $B_0 = 8560503484567065997$ with $v_{13}(B_1 - B_0) = 10$ and $(13^{10})^2 > B_0$, so $\log[B_1 - B_0]_{\{2,11,13\}} > \frac{1}{2}\log B_0$ (and $\ge \frac{2\log 13}{\log(1024\cdot 121\cdot 169)}\log B_0 - O(1) \approx 0.2529\log B_0$ even for $l$-turn legal seeds at $j = 0$). State "as $j \to \infty$" explicitly in the corollary display.

### 3.4. `[PROVED — PAPER]` Theorem 4 (Disjoint Carry Stack and Exit Bound)

1. **Identities, prime exclusions, and pairwise coprimality.**
   On both index-5 phases $(26, 43, 1)$ and $(43, 78, 3)$, $s_{i+1} = 3/s_i = 3 t$ ($t = a_i/d_i$), giving $n_{i+1} = t M_i - n_i$ and $M_{i+1} = M_i((t n_i - 1)^2 + 3 t^2) = M_i U_i / d_i^2$.
   * Common prime $p \notin S_0 = \{2, 3, 13, 43\}$ of $M_i = n_i^2 + 3$ and $U_i = (a_i n_i - d_i)^2 + 3 a_i^2$ forces $2 a_i n_i \equiv d_i \pmod p \implies p \mid d_i^2 + 12 a_i^2$, which equals $9961 = 7 \cdot 1423$ on $(26, 43)$ and $28272 = 2^4 \cdot 3 \cdot 19 \cdot 31$ on $(43, 78)$.
   * Common prime $p \notin S_0$ of $U_i$ and $n_i$ forces $p \mid d_i^2 + 3 a_i^2$, equal to $3877$ on $(26, 43)$ and $11631 = 3 \cdot 3877$ on $(43, 78)$.
   * All nine elements of $S = \{2, 3, 13, 43, 7, 1423, 19, 31, 3877\}$ are prime. Off $S$, $\gcd(M_i^*, U_i^*) = 1$ proves by induction that $\{M_0^*\} \cup \{U_q^*\}_{q < i}$ are pairwise coprime in $M_i^* = M_0^* \prod_{q < i} U_q^*$. Every prime $p \mid U_i^*$ misses $b_i$ (else $p \mid 3 a_i^2$), hence misses $b_0$ and $n_0, \dots, n_{i-1}$ via $b_i \prod_{t<i} g_t = b_0 \prod_{t<i} n_t$ ($g_t \in \{1, 3\}$), misses $n_i$ (since $3877 \in S$), and divides $M_j = n_j^2 + 3$ for all $j > i$ (hence misses $n_j$ since $3 \in S$), therefore missing every denominator in the run including the final output denominator. Every such prime has $(-3/p) = 1$, so $p \equiv 1 \pmod 3$.
   * Evaluating Theorem 3 directly on $X^2 + 3 a^2$ and $(X + d)^2 + 3 a^2$ (which equals $a_i^2 M_i$) avoids summing over early unstabilized cuts $q = O(1)$, establishing $\log U_i^* = (2+o(1))\log b_i$ and $\log M_i^* = (2+o(1))\log b_i$ uniformly at all late cuts. And $\log|C_i| = (2^3 - 3)\log b_i + O(1) = 5\log b_i + O(1)$ is exact.

2. **Root-sign run lengths and sharp exit bound.**
   * If $\xi \in \mathbb Z_p$ ($p \in \{13, 43\}$) satisfies $\xi^2 + 3 = 0$, then $F(\xi) = -\xi$ and $H(-\xi) = \xi$, so $J(\xi) = \xi$ identically, while $|(-\xi) - \xi|_p = 1$. Since $J$ expands distances on $\xi + p\mathbb Z_p$ by $p$, a returning label $u$ with $v_p(u^2 + 3) = v_p(u - \xi) = k \ge 1$ stays in $\xi + p\mathbb Z_p$ for $j = 0, \dots, k-1$ and satisfies $|J^k(u) - \xi|_p = 1$ at $j = k$, proving run length $\min(v_p(u^2+3), \text{cap})$.
   * At a wrong-phase exit $s' \ne 3/s_i$, $n_{i+1} = t M_i - n_i + e$ ($e = s' - 3/s_i \ne 0$). With $D \in \mathbb Z_{>0}$ clearing $t$ and $e$ ($T = D t, E = D e \in \mathbb Z$), squaring $D n_{i+1} = T M_i - D n_i + E$ and adding $3 D^2$ yields $D^2 M_{i+1} \equiv E(E - 2 D n_i) \pmod{M_i}$. Multiplying by $E + 2 D n_i \in \mathbb Z$ and using $n_i^2 \equiv -3 \pmod{M_i}$ already gives the sharper divisibility
     $$
     \gcd(M_i, M_{i+1}) \ \big|\  E(E^2 + 12 D^2) = D^3 |e| (e^2 + 12),
     $$
     which divides the printed $D^4 e^2 (e^2 + 12)$ (obtained by multiplying by $E(E + 2 D n_i)$). Across all wrong-phase exits from $(26, 43, 1)$ and $(43, 78, 3)$, the printed bound has maximum $1{,}411{,}122{,}384$ and the sharper bound has maximum $11{,}199{,}384$. Note also that if a run exits index 5 at a 26-cut via $13 \mid u_i$ while $43 \mid u_i^2 + 3$, row $i+1$ has $(a, d, g) = (43, 78, 39)$ (retaining phase $78/43 = 3/s_i$ and $M_i^* \mid M_{i+1}^*$) before breaking at row $i+2$ ($a_{i+2} = 2$, wrong phase), matching the explicit $s' \ne 3/s_i$ hypothesis.

### 3.5. `[PROVED — PAPER]` Theorem 5 (Nonperiodic Rejected-Boundary LCM Law) and §6 Separations

1. **Exact transport (7), chain reduction, and heights.**
   With $r_i = 2 a_i - d_i \in (0, 2 a_i)$ and $D_i = b_i - r_i = a_i(n_i - 2) > 0$, clearing $f_{j-1} \circ \cdots \circ f_i = P_{ij} / L_{ij}$ via $P \gets P(P + d_t L), L \gets a_t g_t L^2$ gives $P_{ij}(b_i) = L_{ij} b_j$ and $z_j^{(i)} = P_{ij}(r_i) / (L_{ij} a_j)$ inductively. Thus $D_i \mid P_{ij}(b_i) - P_{ij}(r_i) = L b_j - h$, $\gcd(D_i, D_j) \mid L D_j - (L b_j - h) = h - L r_j = E_{ij}$, and $E_{ij} = 0 \iff i \to j \implies D_i \mid L D_j$. Since $a_t \le 2^t a_0$ and $d_t, g_t < 2 a_t$, $\log\max(2, h, L, |E_{ij}|) \ll_{a_0} (j+1) 2^{j-i}$ (independent of $b_0$) and $\log b_j = \lambda 2^j + O_{a_0}(j+1)$ with $\lambda \ge \log(x_0/2) > \log(3/2) > 0$.
   * Because $z \mapsto z + z^2 / s_t$ is strictly increasing on $(0, \infty)$ and $z_i = 2 - s_i > 0$, compositions on $(0, \infty)$ are injective, forcing $\{i < j : i \to j\}$ to form a single chain ending at $k$.
   * Using $\gcd(V_j, D_j) = \operatorname{lcm}_{i < j} \gcd(D_i, D_j)$, indices $i < j/2$ contribute $\le \sum_{i < j/2} \log D_i = O_{a_0, b_0}(2^{j/2})$, non-hitting $i \ge j/2$ contribute $\le \sum_{j/2 \le i < j} \log |E_{ij}| = O_{a_0}((j+1) 2^{j/2})$, and hitting $j/2 \le i \le k$ divide $D_k \prod_{j/2 \le i < k,\, i\to j} L_{ik}$ with $\sum \log L_{ik} = O_{a_0}((j+1) 2^{j/2})$, while $D_k / \gcd(D_k, L_{kj}) \mid \gcd(V_j, D_j)$. Finally $W_j \mid V_j \mid W_j \operatorname{lcm}_{i<j} a_i \mid W_j \prod_{i<j} a_i$ costs $O_{a_0}((j+1)^2)$, proving (6) on infinite paths and finite prefixes alike.

2. **Finite descendants, two-step parity exclusion, backward pairs, and spending separation.**
   * Before a hit $i \to j$, $z_t < z_j = 2 - s_j < 2$ and $s_t < 2$, so $\frac{1}{z_t} - \frac{1}{z_{t+1}} = \frac{1}{z_t + s_t} > \frac{1}{4}$; summing $j - i$ steps with $\frac{1}{z_j} > \frac{1}{2}$ yields $\frac{a_i}{r_i} > \frac{1}{2} + \frac{j-i}{4}$, i.e., $j - i + 2 < 4 a_i / r_i$, and $z_i < z_j \implies s_j < s_i$.
   * *One-step and two-step parity audit:* In denominator coordinates $y_t = a_t z_t$, $y_{i+1} = f_i(r_i) = \frac{r_i(2 a_i)}{a_i g_i} = \frac{2 r_i}{g_i}$. Since $g_i \mid d_i$, $\gcd(a_i, d_i) = 1$, and $g_i$ is odd, $\gcd(2 r_i, g_i) = 1$. Any negative valuation at $i+1$ doubles under $f_t$ and can never recover to an integer. Thus both $i \to i+1$ and $i \to i+2$ require $g_i = 1$, $y_{i+1} = 2 r_i$, and $a_{i+1} = d_i$.
     * For $i \to i+1$: $2 r_i = r_{i+1} = 2 d_i - d_{i+1} \implies d_{i+1} = 4(d_i - a_i)$ is even, so $\gcd(a_{i+1}, d_{i+1}) = 1$ forces $a_{i+1}$ odd and $a_i$ even.
     * For $i \to i+2$ into an even head $a_{i+2}$: alternating parity makes $a_i$ even and $a_{i+1} = d_i$ **odd**, which in turn makes $d_{i+1} = a_{i+1} n_{i+1} - b_{i+1} = \text{odd}\cdot\text{odd} - \text{odd}$ **even**. Integrality of $y_{i+2} = \frac{2 r_i (2 r_i + d_{i+1})}{d_i g_{i+1}}$ with $\gcd(2 r_i, d_i) = 1$ forces the odd integer $d_i$ to divide the even integer $2 r_i + d_{i+1}$. Hence the quotient $Q = \frac{2 r_i + d_{i+1}}{d_i} = z_{i+1} + s_{i+1}$ is a positive **even** integer; since $z_{i+1} < z_{i+2} < 2$ and $s_{i+1} < 2$, $0 < Q < 4$, forcing $Q = 2$, i.e., $i \to i+1$ and therefore $i+1 \to i+2$ from the odd head $a_{i+1}$, a contradiction. Across 458 tested trajectories in [verify_r6_rt_ox.py](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round6/r6-redteam/verify_r6_rt_ox.py), zero even heads have incoming lag 1 or 2, while lag 1 odd (`(2,7)`), lag 2 odd (`(7,361)`), and lag 3 even (`(11,893)`) all occur.
   * *Backward pairs:* Even $a_j$ gives pair weight $\frac{7}{8} + \frac{1}{2}\cdot\frac{1}{2} = \frac{9}{8}$, summing geometrically with ratio $\frac{1}{4}$ to $\frac{9/8}{3/4} = \frac{3}{2}$; odd $a_j$ gives $\frac{1}{2} + \frac{7}{8}\cdot\frac{1}{2} = \frac{15}{16}$, summing to $\frac{15/16}{3/4} = \frac{5}{4}$.
   * *Spending separation:* Adjoining $S_m = b_0 \prod_{t=0}^m n_t$ ($m \ge j$) loses at most $\log \gcd(S_m, n_j - 2)$: for $t < j$, $b_0 \prod_{t<j} n_t = b_j \prod_{t<j} g_t$ with $\gcd(D_j, b_j) \le r_j < 2^{j+1} a_0$ and telescoping $\prod_{t<j} g_t < 2^j a_0 / a_j < 2^j a_0$ (from $g_t a_{t+1} = d_t < 2 a_t$); at $t = j$, $\gcd(n_j - 2, n_j) = 1$ since $n_j$ is odd; for $j < t \le m$, $L_{jt} b_t - P_{jt}(r_j) = L_{jt} a_t n_t - (P_{jt}(r_j) + L_{jt} d_t)$ forces $\gcd(D_j, n_t) \mid P_{jt}(r_j) + L_{jt} d_t > 0$, summing over $t \le m$ to $O_{a_0}((m+1) 2^{m-j})$, which is $O_{a_0}(2^j / (j+2)^2) = o(\log b_j)$ at $m = 2j - \lceil 3\log_2(j+2)\rceil$.

3. **§6 adversarial gate.**
   * Against `R4-P` Theorem 5 ($B_{j+1} = \Phi(B_j) + h_j B_j^2$, $r_0 = 5$): $L B_{j+1} - P(5) = (P(B_j) - P(5)) + L h_j B_j^2 \equiv 25 L h_j \pmod{B_j - 5}$, strictly between $0$ and $B_j - 5$ for large $j$ since $L$ is fixed and $1 \le h_j \le Q_{K+j+2}$ grows exponentially while $B_j$ grows doubly exponentially.
   * Against `R5-O` Theorem 5 ($26 N = B + 43 + \delta$, $\delta \asymp B^{15/16}$, $B' = B N$, $r = 9$): $26 B' - 9 \cdot 52 = (B(B+43) - 9 \cdot 52) + B \delta \equiv 9 \delta \pmod{B - 9}$, with $0 < 9 \delta < B - 9$ eventually, and $676(N^2 + 3) - R(B) = 2(B+43)\delta + \delta^2 > 0$.

---

## 4. Detailed Adversarial Audit: Track `R6-X`

### 4.1. `[PROVED — PAPER]` / `[EXACT COMPUTATION]` Theorems 1–2 (Evertse–Ferretti Extraction)

1. **Exact verification of Evertse–Ferretti (*Annals* 177 (2013), Theorem 2.1, eqs. (2.4)–(2.18)).**
   Checked directly against the published paper (pp. 513, 519–520):
   * Dimension $n_{\text{EF}} = d = m + 1 \ge 2$ since $m \ge 1$. Over $K = \mathbb Q(\alpha) \subset \mathbb R$ of degree $D = [K : \mathbb Q]$ with distinguished real place $v_*$, the product-formula absolute values restrict on $\mathbb Q$ to $|\cdot|_p^{\lambda_v}$ with $\lambda_v = [K_v : \mathbb Q_p]/D$ ($\lambda_{v_*} = 1/D$, $\sum_{v \mid p} \lambda_v = 1$, $\sum_{v \mid \infty} \lambda_v = 1$).
   * Linear forms: $Z_0 - \sum_{i=1}^m Z_i$ and $Z_1, \dots, Z_m$ at $v_*$, and $Z_0, \dots, Z_m$ elsewhere. Total distinct forms: $R = d + 1$. Every $d \times d$ subset of these $d + 1$ forms has determinant $\pm 1$, so $\Delta_{\mathcal L} = H_{\mathcal L} = 1$, $\Delta_{\mathcal L}^{1/d} = 1$, and $C_0 = \max(H_{\mathcal L}^{1/R}, d^{1/\delta}) = d^{1/\delta}$.
   * Raw array norm: projecting $V$ onto the finite set $\mathcal P$ of primes dividing the tested prefix gives finitely supported minimizers $W_j$ with $\|W_j\|_1 \le (m+1) L_j = d L_j$. Hence
     $$
     \sum_{v \in M_K} \max_{0 \le i < d} |U_{iv}| \le \frac{1}{L_t}\left(\|W_*\|_1 + \sum_{j=s}^{t-1} \|W_j\|_1\right) + \sum_{v \mid \infty} \lambda_v \le d \frac{P_t}{L_t} + 1 \le 3 d + 1
     $$
     once $P_t / L_t \le 2 + o(1) \le 3$. Note that this lateness cutoff depends only on the root sequence, **not** on $V$ or $r = \dim V$. With $H = 8(d+1)$ and $c_{iv} = (U_{iv} - \bar U_v)/H$, $\sum_i c_{iv} = 0$ and $\sum_v \max_i c_{iv} \le \frac{2(3d+1)}{8(d+1)} < \frac{3}{4} < 1$ (including for every net center, since centers are chosen among the actual arrays).

2. **Line-by-line verification of twisted height eq. (4) and exact $D = 2$ check.**
   With $Q_t = \exp(2 H L_t)$, $\log \mathcal H_t = 2 L_t \sum_v \bar U_v + \sum_v \max_i(\log\|F_{iv}(z_t)\|_v - 2 L_t U_{iv})$:
   * Centering sum: $\sum_i (L_t U_{iv})$ equals $\lambda_v \sum_{j<t} W_j(p)$ at $v \mid p$, $-\frac{1}{D}(L_t + \sum_{s \le j < t} L_j)$ at $v_*$, and $-\lambda_v \sum_{s \le j < t} L_j$ at $v \mid \infty, v \ne v_*$. Since $\frac{1}{D} + \sum_{v \mid \infty, v \ne v_*} \lambda_v = 1$, summing over all $v$ gives $2 L_t \sum_v \bar U_v = \frac{2}{d}\big(\sum_{j<t} w_j - \sum_{s \le j < t} L_j - \frac{L_t}{D}\big)$.
   * Uncentered local maxima: at $v \mid p$, $\log\|r_s\|_v - 2 \lambda_v W_*(p) \le \log^+\|\alpha\|_v + 2 \lambda_v \sum_{j<s}(X_j(p) - W_j(p))_+$ and $\log\|n_j^{-2}\|_v - 2 \lambda_v W_j(p) = 2 \lambda_v(X_j(p) - W_j(p))$ ($s \le j < t$); since $\max(A + B_0, B_1, \dots, B_m) \le A + \sum_{k=0}^m B_k$ for nonnegative terms, finite places sum to $\le \sum_{v \nmid \infty} \log^+\|\alpha\|_v + 2 \sum_{j<t} M_j$ (with $\sum_p \log^+|\alpha|_p = \log B_0$ for rational $\alpha = A_0/B_0$). At $v_*$, $i = 0$ gives $\frac{1}{D}\log(r_t n_t^2) \in [0, \frac{2}{D}\log\frac{4}{3})$ and $i \ge 1$ gives $0$. At $v \mid \infty, v \ne v_*$, $i = 0$ gives $\le \lambda_v \log(|\sigma_v(\alpha)| + 1)$ and $i \ge 1$ gives $0$.
   * Multiplying by $\frac{d}{2}$ and substituting $w_j - L_j + d M_j = m e_m(X_j, W_j) = m a_j L_j$ yields (4) with an error constant $O_{m,\alpha}(1)$ completely independent of $V$ and $r$.
   * In [verify_r6_rt_ox.py](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round6/r6-redteam/verify_r6_rt_ox.py), we extend exact exponentiated height testing beyond $D = 1$ ($1/2$, $1/3$, and a terminal cut $r_T = n_T^{-2}$) to **$D = 2$** on $K = \mathbb Q(\sqrt 2)$ with $\alpha = \sqrt 2 / 4$ across 51 configurations, verifying the second infinite place $v_2$, ramified $p = 2$, split/inert odd primes, and the $-L_t/2$ degree exponent in pure rational arithmetic.

3. **Net covering, perturbation budget, and aggressive determinant domination audit.**
   * All arrays $U$ lie in a real linear subspace $\mathcal W$ of dimension $N_{\dim} \le d r + d$ equipped with the norm $\|U\| = \sum_v \max_i |U_{iv}|$. Packing disjoint balls of radius $\frac{\eta}{16 d}$ inside $B(0, 3d + 1 + \frac{\eta}{16 d})$ gives at most $(1 + 16 d(3d+1)/\eta)^{N_{\dim}} \le (1 + 16 d(3d+1)/\eta)^{d r + d}$ centers of radius $\frac{\eta}{8 d}$ chosen inside the set of actual arrays.
   * Since $H|c_{iv} - \tilde c_{iv}| \le 2 \max_i |U_{iv} - \widetilde U_{iv}|$ and $\log Q_t = 2 H L_t$, replacing $U$ by a center $\widetilde U$ changes $\log \mathcal H_t$ by at most $4 L_t \|U - \widetilde U\| \le \frac{\eta L_t}{2 d}$. At a violation of (2) with eq. (4)'s error $\le \frac{\eta L_t}{4}$, $\frac{d}{2}\log \mathcal H_t < -\frac{3}{4}\eta L_t \implies \log \mathcal H_t < -\frac{3\eta L_t}{2 d}$, leaving $\log H_{\mathcal L, \tilde c, Q_t}(z_t) < -\frac{\eta L_t}{d} = -\delta \log Q_t$ at $\delta = \frac{\eta}{2 H d} \in (0, 1)$.
   * *Determinant domination without an upper growth bound:* On row $Y(s) = (n_s^{-2}, \dots, n_{s+m-1}^{-2}, r_{s+m})$, consecutive column ratios $R_k(s) = Y_k(s)/Y_{k+1}(s)$ satisfy $\log R_k(s_1) = 2(L_{j+1} - L_j) + O(1) \le 2(L_{j+1} - b) + O(1)$ ($j = s_1 + k$, no matter how large $L_{j+1}/L_j$ is). On a later row $s_2 = s_1 + g$ with $g \ge 3$, $L_{j+g+1} - L_{j+g} \ge \frac{1}{2}(L_{j+g} - b)$ gives $\log R_k(s_2) \ge L_{j+g} - O(1) \ge (3/2)^{g-1}(L_{j+1} - b) - O(1)$. Subtracting gives
     $$
     \log \frac{R_k(s_2)}{R_k(s_1)} \ge \Big((3/2)^{g-1} - 2\Big)(L_{j+1} - b) - O(1) \ge \frac{1}{4}(L_{j+1} - b) - O(1),
     $$
     which exceeds $\log(d!)$ uniformly for all sufficiently late $s_1$ and all $g \ge 3$. (On `1/3` at $s_1 = 2$, the early quadratic step $7 \to 49$ yields adjacent ratio factor $\approx 70.75 < 120 = 5!$, whereas from $s_1 = 3$ onward every adjacent factor exceeds $8688 > 120$, confirming why lateness is essential.) Every non-reverse permutation $\pi \ne \pi_{\text{rev}}$ admits at least one inversion-increasing swap multiplying its positive term by $> d!$, so $T(\pi_{\text{rev}}) > d! \cdot T(\pi)$ for each of the $d! - 1$ other permutations, forcing $\det \ne 0$. By pigeonhole modulo $3$, $3(d-1) + 1$ distinct starts yield $d$ starts in one residue class mod $3$ (hence pairwise spacing $g \ge 3$), so one proper subspace holds at most $3(d-1)$ late violating rows.

4. **Theorem 2 eq. (5), $49/648$ sharpness, and the finite rational shadow bound.**
   * Summing (2) divided by $L_t$ over $t \in I$ ($|I| = N$), the past $j < \min I$ costs at most $m P_{\min I} \sum_{t \ge \min I} L_t^{-1} = O_m(1)$; because $r + 1 \ge 1$ even when $r = 0$, $\frac{C_{\text{old}}^{r+1} + O_m(1)}{N} \le \frac{C_{m,D,\epsilon}^{r+1}}{N}$ holds for all $N \ge 1$ and $r \ge 0$ upon enlarging $C$. For $j \in I$, $\sum_{t > j} L_j / L_t \le \frac{2 L_j}{L_j - b} = 2 + o(1)$.
   * At $D = 1, m = 4$, $\frac{1 - 2(2/3)^4}{8} = \frac{49}{648}$, which uniquely maximizes $\frac{1 - 2(2/3)^m}{2 m}$ over $m \ge 1$ and satisfies $2(2/3)^m + 2 m \cdot \frac{49}{648} \ge 1$ for all $m \ge 1$ on $L_j = (3/2)^j$.
   * *Finite rational shadow check:* At $m = 4$ ($d = 5$), $\eta = 1/4$, $a_j = 0$, assuming $\log B_0 \le \frac{1}{10} L_{T-K}$ makes the rational input height error in (4) at most $\frac{5}{2} \log B_0 \le \frac{1}{4} L_t$ for all $t \in [\max(4, T-K), T]$. Then the right-hand side of (4) is $\le \big(\frac{32}{81} - 1 + \frac{1}{4} + o(1)\big) L_t = \big(-\frac{115}{324} + o(1)\big) L_t < -\frac{3}{16} L_t = -\frac{3}{4}\eta L_t$, triggering the same net and $\delta$. Even at the boundary $T = K$ with integer $K > C^{r+1} + 4$, the interval $[4, T]$ contains $K - 3 > C^{r+1} + 1$ cuts (and at a terminal root $n_T$, $r_T = n_T^{-2} > 0$ gives $r_T n_T^2 = 1$), yielding a contradiction.

### 4.2. `[PROVED — PAPER]` §4 Adaptive Schedules, Block Packages, and Partial-Numerator Congruences

1. **Schedules and polynomial relation exclusion (§4.1).**
   For $0 < c < 1/4$, since $(1 - c) \sum_{k=1}^\infty (3/2)^{-k} = 2(1 - c) > 3/2$, transcendental $\lambda > 3/2$, rational $a > 1$, and integer $h$ exist satisfying (6): $(1 - c)\sum_{k=1}^h \rho^{-k} > \rho$ ($\rho = a \lambda$). Both cyclic-$h$ and fresh-prime schedules satisfy $n_{i+1}^2 \ge n_i^3$ and $\sum_{j > i} n_j^{-2} \le \frac{1}{n_i^2(n_i - 1)} < \Delta(n_i)$ for large $T_0$. On a window of length $W$ and total degree $\le M$, distinct monomials $\mathbf{n}^{\mathbf{e}} \ne \mathbf{n}^{\mathbf{e}'}$ have limiting normalized log weights $\sum_{r=0}^{W-1} e_r a^{b_r} \lambda^r$; because $a \in \mathbb Q_{>1}$ and $e_r - e'_r \in \mathbb Z$ are not all zero, equality would give a nonzero polynomial in $\mathbb Q[\lambda]$ vanishing at transcendental $\lambda$. Positivity of the minimum gap across the finitely many $(b, \mathbf{e}, \mathbf{e}')$ triples excludes subpower-height rational polynomial relations eventually.

2. **Block-replacing packages (§4.2) and cross-block windows.**
   In dyadic block $[N, 2N)$, cycling $h$ packages of $N$ unused consecutive odd primes gives package log $O_h(N \log(2N)) = o(T_N)$ while each prime carries $\frac{\log p}{\log B_{N,r}} = O_h(1/N)$ of $L_i$, so any $o(N)$ primes miss $1 - o(1)$ of every digit log, whereas $\dim V_N = h$ fits $[N, 2N)$ with zero error (forcing transcendence by Theorem 2). Crucially, for **every** $i \ge h$ — including windows $[i - h, i)$ straddling block boundaries — any two roots in the same block are $< h$ apart (distinct mod $h$) and any two in different blocks use disjoint prime pools, so the last $h$ roots always have pairwise disjoint prime supports.

3. **Full-denominator / partial-numerator progression (§4.3).**
   Because $\lambda > 3/2$ is **strict**, $n_1^2 = n_0^{2\lambda + o(1)}$ with $2\lambda > 3$, ensuring $\frac{4}{n_1^2} < \Delta(n_0)$ at entry so $(n_0^{-2} + 2 n_1^{-2}, n_0^{-2} + 4 n_1^{-2}) \subset [n_0^{-2}, (n_0 - 1)^{-2})$. Meanwhile $\sum_{j \ge 1} n_j^{-2} < \frac{2}{n_1^2}$ ensures $F_i = B_i(x - \sum_{j<i} n_j^{-2}) > 0$ for all $i$, and strict prime-exponent records keep $\gcd(F_i, B_i) = 1$. For $i \ge h$, $\frac{1}{2}\log B_i \ge \sum_{k=1}^h L_{i-k}$ and $L_{i-k} / L_{i+1} \ge \rho^{-(k+1)}(1 - o(1))$ (where the extra factor $\rho^{-1}$ across $i \to i+1$ is paid precisely by the right-hand side $\rho$ of (6)), giving $B_i / n_{i+1}^2 > B_i^c \ge D_i$ and reduced $A_i / B_i$ inside (7) with $A_i \equiv F_i \pmod{D_i}$ simultaneously against the same $x$, while $A_i \ne F_i$ eventually since $x > \sum_{j \ge 0} n_j^{-2}$.

### 4.3. `[PROVED — PAPER]` §5 Parity Ledger, Odd-$t$ Lemma, and Unit-Cascade Cost

1. **Parity ledger (8) and sharp cubic birth charge.**
   From $B' G = B n^2$, $v_p(G) \equiv v_p(B) + v_p(B') \pmod 2$, giving $U(G) = U(B) \mathbin{\triangle} U(B')$ and $|U(G)| = |U(B)| - |U(B')| + 2|J|$. If $p \in J = U(B') \setminus U(B)$, $v_p(B)$ is even and $v_p(B')$ is odd; unequal orders of $A n^2$ and $B$ (given $\gcd(A, B) = 1$) leave an even order in $B'$, forcing a positive even tie $v_p(B) = 2 v_p(n) = 2k \ge 2$ ($v_p(A) = 0$) and odd $v_p(G) = 4k - v_p(B') \ge 2k$, hence $v_p(G) \ge 2k + 1 \ge 3$ for all primes including $p = 2$. Sharpness holds for every $p$ via $n = p m, B = p^2(m^2 - p)$ ($p \nmid m$, e.g. $m = p^2 + 1$, giving $G = p^3$ even at $p = 2, n = 10, B = 92 \to B' = 1150$).

2. **Complementary divisor (9)–(10) and unconditional odd-$t > 1$ lemma.**
   * In $1/B \to 1/B'$ with $d = n^2 - B$, $B' = B n^2 / d = n^4 / d - n^2$ requires $d \mid n^4$. Checking $v_p(d) < 2 v_p(n)$, $v_p(d) > 2 v_p(n)$, and the tie $v_p(d) = 2 v_p(n)$ (where $v_p(B)$ may exceed $2 v_p(n)$, e.g. $n = 15, d = 9, B = 216$, in which case $v_p(B') = v_p(B)$ so both quotients have valuation $0$) confirms $\frac{B}{\gcd(B, B')} = \frac{d}{\gcd(d, n^2)}$ identically.
   * For nested $d = t^2 \mid n^2$ ($n = t m \ge 4$, $t^2 < 2 t m - 1 \implies m > t/2$): when $t$ is odd, integrality forces $m \ge \frac{t + 1}{2}$, which implies **both** $(2y - 1) - D' = t m^2 - \frac{(t+1)^2}{4} > 0$ for all $n \ge 4$ ($t = 1 \implies m \ge 4$; odd $t \ge 3 \implies t m^2 \ge \frac{3}{4}(t+1)^2$) **and** $4 D' = 4 t m^2 + (t-1)^2 \ge t(t+1)^2 + (t-1)^2 = t^3 + 3 t^2 - t + 1 > t^3$ for every odd $t \ge 3$ without exception.
   * Moreover, with $h = (t^2 - 1)/4$ and $y = D' - h$, every prime power $p^e \parallel \gcd(D', y^2)$ satisfies $v_p(h^2) = 2 v_p(D' - y) \ge \min(2 v_p(D'), 2 v_p(y)) \ge e$, so $Q = \frac{c' h^2}{D'} = \frac{h^2}{\gcd(D', y^2)} \in \mathbb Z_{>0}$ holds unconditionally (even when $D' \nmid y^4$), with $(4 D')(4 Q) = c'(16 h^2) \implies 4 Q \equiv c' \pmod t$ and $4 Q < \frac{c' t^4}{t^3} = c' t$. At $c' = 1$ ($D' \mid y^2$), $0 < 4 Q < t$ and $4 Q \equiv 1 \pmod t$ are incompatible.

3. **Gap-1 cubefree exclusion, Theorem 3 eq. (11), and finite-lookahead boundary.**
   * At gap $1$ with ordinary root $n \ge 4$ followed by cubefree $D_1 = n^2$ ($n$ squarefree):
     * Odd $n \ge 5$: $4 D' = (n + 1)(4 n^2 - 3 n + 1)$ with $\gcd(4n^2 - 3n + 1, n^2 - 1) \mid 2 \cdot 8 = 16$, so $D' \mid h^4 \implies 4n^2 - 3n + 1 \le 16^4$ ($n \le 128$). Exhaustive check over $5 \le n \le 128$ finds **zero** unit continuations.
     * Even $n = 2 u \ge 6$ ($u \ge 3$ odd squarefree): $4 D' = 4 u(8 u^2 - 1)^2 + (u - 1)^2$ takes values $196, -192$ at $u = \pm 1$, so $\gcd(4 D', u^2 - 1) \mid 196 \cdot 192 = 37632$, and $D' \mid h^4 \implies 4 D' \le 37632^4$ ($u \le 1509$). Exhaustive check over $3 \le u \le 1509$ finds **zero** unit continuations.
   * Consequently, in any cubefree run with at least 3 subsequent unit steps, all square gaps are confined to the final two slots (at most $2(C + 1)$ square cubefree gaps across $\le C + 1$ runs). Counting removals $|R_i| = |U(B_i) \setminus U(B_{i+1})| = |U(B_i)| - |U(B_{i+1})| + |J_i|$ (noting $J_i = \emptyset \implies |R_i| = |U(d_i)| \ge 1$ on nonsquare cubefree steps) yields (11) with $+1 \cdot \sum |J_i|$ rather than $+2 \cdot \sum |J_i|$, and hence cubic lower frequency $\ge 1/(k + 3)$.
   * *Finite no-lookahead boundary witness:* Starting at $1/35$ ($n_0 = 6$ even squarefree, $d_0 = 1$), three exact unit steps $1/35 \xrightarrow{6} 1/1260 \xrightarrow{36} 1/45360 \xrightarrow{213} 1/228659760$ have cubefree square gaps $1, 36, 9$ ($N = 3, C = 0, J_i = \emptyset, U(35) = U(228659760) = \{5, 7\}$), giving $N = 3 > 2$ in (11) right before step 4 ($n_3 = 15122$, remainder numerator $67 > 1$) exits the unit family. Thus Theorem 3's infinite-tail (3-step lookahead) scope is sharp.
   * *Impossibility of ordinary nesting alone:* Under $d_i \mid n_i^2$, eq. (8) gives $J_i = \emptyset$, forcing finitely many nonsquare gaps; eventual square gaps halve even $t_i$ until $t_j$ is odd ($t_j > 1$ fails by the lemma; $t_j = 1$ gives $t_{j+1} = n_j \ge 4$, which either halves to an odd $u > 1$ or, when $n_j = 2^a \ge 4$, halves to $t_r = 2$ and returns at $r + 1$ to gap $1$ with odd root $2 m_r^2 - 1 \ge 7 > 1$, failing two steps later).

---

## 5. Provenance, Rigor Labels, and Actionable Fixes

1. **`[PROVED — PAPER]` External literature citations.** Both primary external theorems — Hsia–Silverman (*Pacific J. Math.* 249 (2011), §4, Theorem 10, p. 333) in `R6-O` and Evertse–Ferretti (*Annals of Mathematics* 177 (2013), Theorem 2.1, pp. 519–520) in `R6-X` — were checked directly against the published journal texts, confirming exact match of hypotheses, height normalizations, and quantitative dependencies.
2. **`[CONDITIONAL]` Internal vs external archive provenance.** Within this repository, cross-references to [notes/01-profinite-rigidity.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/notes/01-profinite-rigidity.md) through [notes/05-phase3-lattice-inverse.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/notes/05-phase3-lattice-inverse.md), `track-{A,B,C,X}`, `round2`–`round5` (`R3-O`, `R4-O`, `R4-P`, `R5-O`, `R5-X`, `R5-redteam`) were verified directly and match the scope distinctions in `R6-O` §6 and `R6-X` §6. Citations to external read-only sibling archives (`updates/2026-12-19/...`, `updates/2026-12-20/...`, `lean/GreedyTransfer.lean`) refer to paths outside this workspace and are marked `[CONDITIONAL]` for direct file inspection.
3. **`[PROVED — PAPER]` Rigor label compliance.** All seven-tier tags in `R6-O` and `R6-X` match their evidence level; neither report promotes finite replays to asymptotic proofs or claims new Lean verification.
4. **Concise list of minor precision edits (optional polish, no theorem invalidated):**
   * `R6-O` Theorem 1: note that the stabilized test $u \equiv 11 \bmod 18$ gives $6 \cdot 4^N$ classes modulo $18 \cdot 559^N$, and write "$p$-integral polynomial" for $J(r + p z) \in \mathbb Z_{(p)}[z]$.
   * `R6-O` §3 eight-cycle corollary: insert "as $j \to \infty$" explicitly into the display sentence to exclude $j = 0$ fixed-point lifts.
   * `R6-O` §4 exit paragraph: optionally note the sharper divisor $D^3 |e| (e^2 + 12) \mid D^4 e^2 (e^2 + 12)$.

---

## 6. Independent Verification Reproduction

Run from `$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab`:

```sh
python3 -B theory-exploration/round6/r6-redteam/verify_r6_rt_ox.py
```

Observed output (exit status `0`):

```text
R6-O T1: exhaustive N=1..3, 19-turn min + row-38 exit (26->7, d=35, g=5) PASS
R6-O T2/T3: critical-point valuation doubling & 8-cycle j=0 lookback necessity PASS
R6-O T4: prime set S, disjoint stack, wrong-fee vs wrong-phase exit bounds PASS
R6-O T5 & §6: 458 trajectories, 0 even lag-1/2 violations (witnesses lag1=72, lag2=1, lag3_even=1) PASS
R6-X T1/T2: EF minors, D=1 (156+terminal) & D=2 Q(sqrt 2) (51) heights, det PASS
R6-X §4: cross-block package disjointness & package partial-numerator model PASS
R6-X §5: parity p=2/ties, 1560 odd-t cases, ALL ordinary gap-1 excluded, 3-step finite boundary witness PASS
[EXACT COMPUTATION] R6-RT-OX ALL ADVERSARIAL CHECKS PASS
```
