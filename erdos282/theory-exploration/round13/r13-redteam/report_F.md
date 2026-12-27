SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R13-RT-F · Hostile Mathematical Red-Team Audit of R13-F

## 1. Overall Verdict

**Overall Verdict: `STAND` (with 2 minor `FIXABLE` findings; zero `DOWNGRADE`, zero `BROKEN`).**
**Hard Gate `PASS — X, including unbounded lifts` is UPHELD.**

Every mathematical theorem, exact identity, divisibility estimate, asymptotic exponent ($8/5 + o(1)$, $1/20000$, $1 + 1/15$, $1 + 2/9$), elementary Pell switch impossibility proof, Pell refill calculation, mod-8 refill obstruction, external-dependency disclosure, and 6-tier honesty classification in [report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-F/report.md) survives hostile line-by-line verification without any flaw affecting correctness or scope. No dependency on `EffectiveSubspace.lean` (ES) exists anywhere in the proofs or controls.

Two non-theorem-breaking `FIXABLE` defects were found:
1. **Verifier dead-code branches & §7 phrasing** ([verify_r13_f.py](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-F/verify_r13_f.py#L57-L62), [L70-L88](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-F/verify_r13_f.py#L70-L88); [report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-F/report.md#L233)): `edge()` is invoked only on nonintegral $Q$ ($v \ge 2$), where both `if k == r*v**3:` and `"R-"` ($k < 0$) are provably unreachable (0 executions). The §3.1 theorem genuinely requires the $k = rv^3$ case (because §3 includes integral matches $v = 1$), whereas $k \ge 0$ holds unconditionally after every strict R move.
2. **Minor wording precision in §4.3** ([report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-F/report.md#L184)): Across arbitrary disjoint record intervals $[a_k, b_k)$, the total increase in $w$ is *at least* $\sum_k (w_{b_k} - w_{a_k})$ (with equality when $w$ is constant on the intervening gaps, which holds for the immediately following application to successive pure-run records).

---

## 2. Probe 1 Audit (§2–§3: Nonintegral Match Cancellation & $8/5 + o(1)$ Bound, Eqs. (1)–(5))

### 2.1. Setup and Exact Moves — Eqs. (1)–(2) (L24–L45)
- **Definitions**: From $R_i = x_i^{-2}$, $R_{i+1} = R_i - n^{-2} = (n^2 - x^2)/(n^2 x^2)$, we confirm $Q = \sqrt{R_i/R_{i+1}} = n/\sqrt{n^2 - x^2} > 1$, $\lambda = n/Q = \sqrt{n^2 - x^2}$, and $x'^2 = Q^2 x^2 = n^2(Q^2 - 1)$. From $n - 1 < x < n$, $n^2 - x^2 < 2n - 1 < 2n$, so $Q^2 > n/2$ and $\lambda = n/Q < 2Q$. With $n_0 \ge 8$, $Q > 2$ and $x' > \sqrt{3}\,n > n$, so $n_i$ strictly increases to $\infty$, $Q \to \infty$, and $N \sim nQ$. With $t = n/\gcd(n, M)$ and $M' = tM$, $Q = t\sqrt{V/V'}$ and $\lambda = \gcd(n, M)\sqrt{V'/V}$ are exact. Changing the fixed seed $D$ multiplies $M_i$ by a bounded factor, leaving all limiting exponents invariant.
- **Eq. (1)**:
  - Move D ($N = Y = \lambda(2Q^2 - 1)/2$): $Y^2 - x'^2 = \frac{\lambda^2}{4}\big((2Q^2-1)^2 - 4Q^2(Q^2-1)\big) = \lambda^2/4$, giving $Q' = 2Q^2 - 1$ and $\lambda' = \lambda/2$.
  - Move R ($N = nQ$): $N^2 - x'^2 = n^2$, giving $Q' = Q$ and $\lambda' = n = \lambda Q$.
  - Both D and R force $Q \in \mathbb Q$ (since $Q^2 \in \mathbb Q$ always, both $nQ$ and $n(2Q^2-1)/(2Q)$ are irrational whenever $Q \notin \mathbb Q$).
  - Since $nQ - x' = n/(Q + \sqrt{Q^2-1}) > n/(2Q) = \lambda/2$, strictness $nQ - x' < 1$ forces $\lambda < 2$. After R, $\lambda' = n \ge 8 > 2$, so two consecutive R moves are impossible.
- **Eq. (2)**: Using $(Q + \sqrt{Q^2-1})^{-2} = (Q - \sqrt{Q^2-1})^2 = 2Q^2 - 1 - 2Q\sqrt{Q^2-1}$,
  $$0 < Y - x' = \frac{\lambda}{2(Q + \sqrt{Q^2 - 1})^2} < \frac{Q}{(Q + \sqrt{Q^2-1})^2} < \frac{1}{Q}$$
  holds unconditionally for all $Q > 1$ (using $\lambda < 2Q$ and $Q + \sqrt{Q^2-1} > Q$).

### 2.2. Exact Cancellation and Exit Price — Eqs. (3)–(4) (L47–L65)
- **Eq. (3)**: $M'' = M'N/d$ and $R'' = E/(x'^2 N^2)$ with $M'^2 = V' x'^2$ yield $V'' = V' E / d^2$ identically. Since $v^2 M'^2 = V' n^2(u^2 - v^2)$, $M'^2 \mid V' n^2(u^2 - v^2)$; hence $d^2 = \gcd(N^2, M'^2) \mid \gcd(N^2, V' n^2(u^2 - v^2)) \mid V' J$. Thus $V'/d^2 \ge 1/J$ and $V'' \ge E/J$ hold with zero dependence on the size of $V'$.
- **Eq. (4)**: Since $h = 2sv^2(N - Y) = 2sv^2((N - x') - (Y - x'))$ and $0 < N - x' < 1$, $0 < Y - x' < 1/Q$:
  - $h < 2sv^2$ holds unconditionally, and $2sv^2 < Q$ forces $h > -1 \implies 0 \le h < 2sv^2$.
  - $h = 0 \iff N = Y$ (D); $h = rv^2 \iff 2sv^2 N = 2ru^2 \iff N = nQ$ (R).
  - Off D and R, for $h > 0$: $N - x' > N - Y = h/(2sv^2) \ge 1/(2sv^2)$ and $N + x' > N$, giving $E > N/(2sv^2)$.
  - Since $n = ru/(sv)$ with $\gcd(r,s) = \gcd(u,v) = 1$, we have $s \mid u$, $v \mid r$, and $n \mid ru$. Thus $\gcd(N, n) \mid \gcd(N, r)\gcd(N, u)$. Because $\gcd(N, r) \mid h$ and $\gcd(N, u) \mid 2sv^2 N - 2ru^2 = h - rv^2$ (both nonzero), $\gcd(N^2, n^2) \le h^2(h - rv^2)^2$.
  - From $h + rv^2 = 2sv^2 N - 2r(u^2 - v^2)$, squaring gives $(h + rv^2)^2 \equiv 4s^2 v^4 N^2 \pmod{u^2 - v^2}$, so $\gcd(N^2, u^2 - v^2) \mid (h + rv^2)^2$ unconditionally (no coprimality assumption on $2sv^2$ is needed because $2sv^2$ multiplies $N$, not $h + rv^2$). Multiplying without coprimality yields $J \le h^2(h - rv^2)^2(h + rv^2)^2$.

### 2.3. Ordinary Exit & After-R Second Calculation — §3.1, Eq. (5) (L67–L106)
- **Light-cut bounds**: At any cut (match or not), $Q_j = t_j\sqrt{V_j/V_{j+1}} \le n_j\sqrt{V_j}$. For $V_j \le n_j^{1/10000}$ and $n_j \ge 8$, $n_{j+1} < n_j^{2.00005} + 1 < n_j^{2.01}$ (verified exactly at $n = 8$). Iterating over three light cuts $i, i+1, i+2$ with $n_i < 2Q^2$ gives $n_{i+3} < (2Q^2)^{2.01^3} = 2^{8.120601} Q^{16.241202} \le Q^{18}$ for all $Q \ge 25$ (verified by exact integer powers). From $\sqrt{V/V'} = p/q$ reduced, $p \le \sqrt{V}, q \le \sqrt{V'}$, so $s \le \sqrt{V}, v \le \sqrt{V'}$, and all of $s, v, V'', V''' \le C = Q^{1/100}$ and $\lambda \ge 1/s \ge 1/C$ hold eventually ($Q \ge 25$). Also $2sv^3 \le 2C^4 < Q$ for $Q \ge 3$.
- **Eq. (5)**: With $0 < h < 2C^3$ and $rv^2 \le rC^2 \le rC^3$ ($C > 1, r \ge 1$), $|h \pm rv^2| \le 3rC^3$, so $J \le (2C^3)^2(3rC^3)^4 = 324 r^4 C^{18}$. With $Q > 2$, $N > \lambda Q\sqrt{Q^2 - 1} > \lambda Q^2/2$ and $r = \lambda s \le \lambda C$, giving
  $$V'' \ge \frac{\lambda Q^2/2}{2C^3 \cdot 324 \lambda^4 C^{22}} = \frac{Q^2}{1296 \lambda^3 C^{25}}.$$
  Then $V'' \le C \implies \lambda^3 \ge Q^2/(1296 C^{26}) = Q^{1.74}/1296 > Q^{1.65} = (Q^{0.55})^3$ for all $Q > 1296^{100/9}$ (explicitly verified at $Q = 10^{35}$).
- **After-R calculation**:
  - $k = 2sv^3 L - ru(2u^2 - v^2) = 2sv^3(L - Y')$ with $Y' = n(2Q^2 - 1)/2$. By (2), $0 \le k < 2sv^3 \le 2C^4$ ($k = 0$ is D).
  - For $k > 0$: $r < 2s \le 2C$ (since $\lambda < 2$) and $N = ru^2/(sv^2) \implies N \mid ru^2$. Since $\gcd(L, u) \mid k$, $\gcd(L, N) \le \gcd(L, r)\gcd(L, u)^2 \le rk^2 < 8C^9$, so $\gcd(L^2, N^2) \le 64 C^{18}$.
  - Congruence $2sv^3 L \equiv k + ruv^2 \pmod{u^2 - v^2}$ multiplied by $k - ruv^2$ and reduced via $u^2 \equiv v^2 \pmod{u^2 - v^2}$ gives $2sv^3(k - ruv^2)L \equiv k^2 - r^2 v^6 \pmod{u^2 - v^2}$ as an exact integer identity (valid even if $k = ruv^2$, which is also impossible since $ruv^2 = nsv^3 \ge 8sv^3 > k$). Squaring gives $\gcd(L^2, u^2 - v^2) \mid (k^2 - r^2 v^6)^2$. Since $0 < k^2, r^2 v^6 < 4C^8$, when $k \ne rv^3$ we get $\gcd(L^2, u^2 - v^2) \le (k^2 - r^2 v^6)^2 < 16 C^{16} < 64 C^{16}$.
  - Exceptional case $k = rv^3$: residue is $rv^2(u + v)$, so $\gcd(L^2, u^2 - v^2) \mid \gcd((rv^2)^2(u+v)^2, (u+v)(u-v)) \mid (rv^2)^2(u+v)\gcd(u+v, u-v)$. Since $\gcd(u+v, u-v) \le 2 \le 2v$ and $u + v = v(Q + 1) < 2vQ$, this is $\le 2r^2 v^5(u + v) < 16 C^8 Q$.
  - Combining both cases: $\max(64 C^{16}, 16 C^8 Q) \le 64 C^{16} Q$ ($C, Q > 1$), hence $A \le 64 C^{18} \cdot 64 C^{16} Q = 4096 C^{34} Q$.
  - Applying (3) at step $i+1$ with $L > x'' = \lambda Q^2\sqrt{Q^2-1} > \lambda Q^3/2$ and $\lambda \ge 1/C$:
    $$V''' \ge \frac{L}{2sv^3 A} \ge \frac{\lambda Q^3 / 2}{2C^4 \cdot 4096 C^{34} Q} = \frac{\lambda Q^2}{16384 C^{38}} \ge \frac{Q^2}{16384 C^{39}} > C$$
    for all $Q \ge 431$ ($431^{16} > 16384^{10}$), contradicting $V''' \le C$. Hence R must be followed by D on a light tail.
- **Red-Team Discovery (`FIXABLE` on verifier / §7 L233, `STAND` on §3.1 theorem)**:
  1. *Characterization of $k = rv^3$*: From $2sv^3 L = r(2u^3 - uv^2 + v^3)$ and $s \mid u$, reducing mod $s$ forces $s \mid rv^3$. Because $\gcd(s, r) = 1$ and $\gcd(s, v) = 1$ (from $s \mid u, \gcd(u, v) = 1$), $s = 1$; then $\lambda = r < 2$ forces $r = 1$; then $v \mid r$ forces $v = 1$. Therefore $k = rv^3$ occurs **exclusively** for integral alignments $s = r = v = 1$ with odd $u = T$ (the Pell exit, where $u + v = T + 1$ genuinely survives up to a factor of 2). This confirms §3.1's exceptional-case analysis is genuinely necessary (since §3 covers all rational matches, including $v = 1$), but proves the branch `if k == r*v**3:` in `verify_r13_f.py` L57–58 is **dead code** inside `rational_tests()` (which restricts to $v \ge 2$, yielding 0 hits).
  2. *Unconditional $k \ge 0$ after R*: After any strict R move, $N = nu/v \in \mathbb Z \implies v \mid n$, so $2v Y' = (n/v)(2u^2 - v^2) \in \mathbb Z$. Simultaneously $N - x' = n/(Q + \sqrt{Q^2-1}) < 1 \implies Q + \sqrt{Q^2-1} > n$, so by (2), $0 < Y' - x'' = n/(2(Q+\sqrt{Q^2-1})^2) < 1/(2n) \le 1/(2v)$. No integer $L$ can lie in $(x'', Y')$, so $k \ge 0$ unconditionally. Hence `"R-"` in `verify_r13_f.py` L62 is also dead code (0 hits), and `report.md` L233 slightly overstates negative $k$ as illustrating the grid-size test (only negative $h$ occurs and requires $2sv^2 < Q$).

### 2.4. Dyadic Reserve, Horizon, $8/5 + o(1)$ & $1/20000$ Excess — §3.2 (L108–L114)
- **Block chaining**: Any late match with $\lambda \le Q^{0.55}$ takes D or RD; both end at $\widetilde Q = 2Q^2 - 1 > Q$ with $\widetilde\lambda < Q < (2Q^2-1)^{0.55} = \widetilde Q^{0.55}$ (for D from any $\lambda < 2Q$, $\widetilde\lambda = \lambda/2 < Q$; for RD, $\lambda < 2 \implies \widetilde\lambda = \lambda Q/2 < Q$). Thus any D, R, or $\lambda \le Q^{0.55}$ triggers an infinite chain of D/RD blocks on an all-light tail.
- **Dyadic reserve**: For any rational $z$, $v_2(z) \ge 0 \implies v_2(2z^2 - 1) = 0$, and $v_2(z) \le -1 \implies v_2(2z^2 - 1) = 1 + 2v_2(z) < 0$. Hence after block 1, $v_2(Q) \le 0$ persists under both R and D, forcing $v_2(\lambda) = v_2(n) - v_2(Q) \ge 0$ at every subsequent cut. R adds $v_2(Q) \le 0$; D subtracts $1$; so every D or RD block decreases $v_2(\lambda)$ by at least $1$.
- **Horizon $i + 2 + 2w + 3$**: If block 1 fails, §3.1 contradicts lightness within the first four cuts $\{i, i+1, i+2, i+3\}$. If block 1 completes at $j_0 \le i + 2$ with $w = v_2(\lambda_{j_0}) \ge 0$, at most $w$ further blocks (each of length $\le 2$) can finish, ending at $j_w \le i + 2 + 2w$; testing one additional block uses cuts up to $j_w + 3 \le i + 2 + 2w + 3$, contradicting lightness of $[i, i + 2 + 2w + 3]$.
- **$1/20000$ excess**: Infinitely many light failures $V_i > n_i^{1/10000}$ yield $M_i = x_i\sqrt{V_i} > (n_i - 1)n_i^{1/20000}$, so $\limsup \log M_j / \log n_j \ge 1 + 1/20000$. If $N \ge n^{5/3}$, then $nQ > x' > N - 1 \ge n^{5/3} - 1 \implies Q > (n^{5/3} - 1)/n$, giving $n < Q^{3/2}(1 + o(1))$ and $\lambda < Q^{1/2 + o(1)} \le Q^{0.55}$ eventually. Thus infinitely many matches with $N \ge n^{5/3}$ or infinitely many exact moves preclude an all-light tail and force the $1/20000$ excess.
- **$8/5 + o(1)$ subpower bound**: $M_j = n_j^{1 + o(1)} \implies V_j = n_j^{o(1)}$, giving an all-light tail (so D and R are excluded eventually) and $C = \max(2, s, v, V'', V''') = Q^{o(1)}$. Plugging this $C$ into (5) yields $\lambda^3 \ge Q^{2 - o(1)}$, $\lambda \ge Q^{2/3 - o(1)}$, $n = \lambda Q \ge Q^{5/3 - o(1)}$, $Q \le n^{3/5 + o(1)}$, and $N \sim nQ \le n^{8/5 + o(1)}$. Equivalently $\lambda \ge n^{2/5 - o(1)}$ and since $\sqrt{V/V'} = n^{o(1)}$, $\gcd(M, n) = \lambda\sqrt{V/V'} \ge n^{2/5 - o(1)}$.

---

## 3. Probe 2 Audit (§4: Integral Alignments, Pell Switch Impossibility, $1 + 1/15$, $1 + 2/9$, Eqs. (6)–(8))

### 3.1. Integral Alignment Setup & Eq. (6) (L116–L134)
- **Converse strictness**: For integers $T \ge 2$ and $1 \le g < 2T$, $g \le 2T - 1 < T + \sqrt{T^2 - 1}$ because $(T - 1)^2 < T^2 - 1 \iff T > 1$. Hence $n - x = g/(T + \sqrt{T^2 - 1}) \in (0, 1)$ holds for all $T \ge 2$, including $g = 2T - 1$.
- **Lift descent**: $M^2 = g^2(T^2 - 1)V \implies g^2 \mid M^2 \implies g \mid M$, so $g \mid \gcd(n, M)$ and $V' = V(g/\gcd(n, M))^2 \mid V$ with $V' \le V$. Equal lifts $V = V'$ always satisfy $Q = t \in \mathbb Z, \lambda = \gcd(n, M) \in \mathbb Z$.
- **Next root and Eq. (6)**: From $g < T + \sqrt{T^2 - 1}$ and $T + \sqrt{T^2 - 1} > 1$, $0 < Y - x' = g/[2(T+\sqrt{T^2-1})^2] < 1/2$. Since $2Y \in \mathbb Z$, $N = \lceil Y \rceil = \lceil g(2T^2 - 1)/2 \rceil$ is exact: even $g$ gives D, $g = 1$ gives R.
- For odd $g > 1$ ($g = 2a + 1, a \ge 1$):
  - $N = gT^2 - a$, $E = N^2 - g^2 T^2(T^2 - 1) = g(g - 2a)T^2 + a^2 = gT^2 + a^2$.
  - $\gcd(N, g) = \gcd(-a, 2a + 1) = 1$ (valid for all odd $g \ge 3$, regardless of parity of $a$).
  - Discarding $g^2$, $\gcd(T^2, T^2 - 1) = 1$ gives exact factorization $J = \gcd(N^2, T^2)\gcd(N^2, T^2 - 1)$.
  - $N \equiv -a \pmod T \implies \gcd(N^2, T^2) = \gcd(a, T)^2$, and $N = g(T^2 - 1) + (a + 1) \implies \gcd(N^2, T^2 - 1) = \gcd((a + 1)^2, T^2 - 1)$.
  - Using $a(a + 1) = (g^2 - 1)/4 < g^2/4 \implies a^2(a+1)^2 < g^4/16$ and $E > gT^2$, $V'' \ge E/J > 16 T^2 / g^3$.

### 3.2. Elementary Proof of No Pell Parameter Switch — §4.1 (L136–L156)
- For $T \ge 2$, $T^2 - 1$ is never a square, so $T^2 - 1 = d_0 b^2$ with squarefree $d_0 > 1$.
- If the next cut is aligned with $(S, G)$, then $GS = N$ and $G^2(S^2 - 1) = g^2 T^2(T^2 - 1)$, forcing the same squarefree part $d_0$.
- The subring $\mathbb Z[\sqrt{d_0}]$ contains $T + b\sqrt{d_0}$, so the minimal norm-one unit $\epsilon = s_1 + b_1\sqrt{d_0} > 1$ in $\mathbb Z[\sqrt{d_0}]$ exists and generates all positive norm-one integer solutions (valid regardless of $d_0 \bmod 4$). Thus $T = s_m, S = s_l$ ($m, l \ge 1$).
- From $\epsilon^{2m} = (2T^2 - 1) + (2Tb_m)\sqrt{d_0}$, we have $s_{2m} = 2T^2 - 1, b_{2m} = 2Tb_m$, so $2Gb_l = gb_{2m}$ and (for odd $g$) $2Gs_l = 2N = gs_{2m} + 1$.
- Eliminating $2G$: $b_l = g(b_{2m} s_l - s_{2m} b_l) = g b_{2m - l}$, where $b_{2m - l}$ is the $\sqrt{d_0}$-coefficient of $\epsilon^{2m}\epsilon^{-l}$.
- Since $b_l > 0$ and $g \ge 1$, $z = 2m - l > 0$. By induction on $b_{p+q} = s_p b_q + b_p s_q$, $b_l \equiv s_z^{\lfloor l/z \rfloor} b_{l \bmod z} \pmod{b_z}$. Since $\gcd(s_z, b_z) = 1$ (from $s_z^2 - d_0 b_z^2 = 1$) and $0 \le b_{l \bmod z} < b_z$ strictly increases from $b_0 = 0$, $b_z \mid b_l \implies l \bmod z = 0 \implies z \mid l$.
- Case analysis: $l = z \implies g = 1$; $l = 2z \implies g = 2s_z$ (even); $l \ge 3z \implies 2m = l + z \ge 4z \implies z \le m/2, l \ge 3m/2$, so by monotonicity of $t \mapsto \epsilon^t - \epsilon^{-t}$ and $u = \epsilon^{m/2}$,
  $$g = \frac{\epsilon^l - \epsilon^{-l}}{\epsilon^z - \epsilon^{-z}} \ge \frac{u^3 - u^{-3}}{u - u^{-1}} = u^2 + 1 + u^{-2} = 2s_m + 1 = 2T + 1,$$
  contradicting $g < 2T$. Verified cleanly even at $T = 2, g = 3$.

### 3.3. Run Prices and $1 + 1/15$, $1 + 2/9$ Bounds — §4.2 (L158–L168)
- For $g_0 = 2^r h$ ($r \ge 1, h$ odd), $h < 2T_0 / 2^r \le T_0$, and $T = f^{(r)}(T_0)$ ($f(z) = 2z^2 - 1$) is odd. Since $2z^2 - 1 > z^2$ for all $z \ge 2$, induction gives $T > T_0^{2^r}$.
- **Case $h > 1$**: $h \le T_0 - 1 \implies h^2 < T_0^2 < T$, so $N = hT^2 - a < hT^2 < T^{5/2}$ and $V'' > 16T^2/h^3 > 16\sqrt{T} > 16 N^{1/5} > N^{1/5}$. As $r \to \infty$, $\log h / \log T < 2^{-r}$ uniformly in $T_0, h$, so $\log V'' / \log N > (2 - 3 \cdot 2^{-r})/(2 + 2^{-r}) = 1 - o_r(1)$, giving $V'' \ge N^{1 - o(1)}$ and exit exponent $1 + 1/3 - o(1) > 1 + 2/9$.
- **Case $h = 1$**: Compulsory R leads to odd $(T, T)$ ($T \ge 3$ odd; $T \ge 7$ if $r \ge 1$). In (6) with $g = T$, $a = (T - 1)/2$, $\gcd(a, T) = 1$, and $J = \gcd(((T+1)/2)^2, (T+1)(T-1)) \le (T+1)\gcd(T+1, T-1) = 2(T+1)$ (sharp whenever $T \equiv 7 \bmod 8$, e.g. $T = 7 \implies J = 16$). Using $E = (T+1)(4T^2 - 3T + 1)/4$, $V'' \ge (4T^2 - 3T + 1)/8 \ge T^2/3$ because $4T^2 - 9T + 3 \ge 12 > 0$ for all $T \ge 3$. Since $N = T^3 - (T-1)/2 < T^3$, $V'' \ge T^2/3 > N^{2/3}/3$.
- **Case initial $g_0 = 1$**: Odd $T_0$ goes directly to $(T_0, T_0)$; even $T_0 = 2^r h$ goes to $(T_0, T_0)$ and then follows the even case. Because every double produces odd $T$, at most **two** repeats can occur in any maximal aligned run (attained for $T_0 = 2^r, g_0 = 1$, e.g. $T_0 = 8, g_0 = 1$).
- **Exit geometry and exponents**: At every odd exit, $E = N + a + a^2$. Since $a < T$ and $N \ge 3T^2 - (T - 1) > 2T^2$, $N < E < \frac{3}{2} N$ holds uniformly, so $x'' = N\sqrt{N^2/E - 1} \asymp N^{3/2}$ uniformly and $\log n'' = \frac{3}{2}\log N + O(1)$. Every maximal aligned run is finite, so infinitely many aligned pairs (in particular infinitely many triples $V_i = V_{i+1} = V_{i+2}$ with unbounded common values) force infinitely many distinct exits with $V'' \ge N^{1/5}/3$, giving $\limsup \log M_j/\log n_j \ge 1 + (1/5)/3 = 1 + 1/15$. Arbitrarily long constant runs force $r \to \infty$, giving $\limsup \ge \min(1 + 1/3, 1 + (2/3)/3) = 1 + 2/9$.

### 3.4. Pell Refill & Mod-8 Record Constraint — §4.3, Eqs. (7)–(8) (L169–L186)
- **Eq. (7)**: For $V = 2$, $T_0^2 - 2b_0^2 = 1$, $M_0 = 2b_0 2^r$ ($r \ge 1, 2^r < 2T_0, 2^r T_0 \ge 8$): $T_0$ is odd, $b_0$ is even ($v_2(b_0) \ge 1$), $\gcd(T_0, 2b_0) = 1$, so $r$ doubles keep $V = 2$ and $w = v_2(M_0) \ge r + 2 \ge 3$ invariant, ending at $(T, 1)$ with $T = 2T_{\rm prev}^2 - 1 \equiv 1 \pmod 8$ and $(T + 1)/2 = T_{\rm prev}^2$ (an odd square). The repeat roots $T, T^2$ are odd, keep $V = 2$ and $w$ invariant, and give $M' = 2bT^2$ so $M'^2 = 2T^4(T^2 - 1)$. Then $N = T^3 - (T-1)/2$ is odd, $d^2 = \gcd(N^2, 2T^4(T^2-1)) = J = (T+1)/2 = T_{\rm prev}^2$, and $V_{\rm out} = 2 \cdot \frac{(T+1)(4T^2-3T+1)}{4} / \frac{T+1}{2} = 4T^2 - 3T + 1$. The requirement $r \ge 1$ is essential (verified by negative control $r = 0, (T_0, b_0) = (99, 70)$, where $T \equiv 3 \bmod 4$, $N$ is even, and eq. (7) fails). Moreover, any aligned cut with $V = 2$ and $r'$ initial doubles forces $M^2 = 2g_0^2(T_0^2 - 1) \implies T_0^2 - 1 = 2b_0^2$ with $b_0$ even, so $v_2(M) = 1 + r' + v_2(b_0) \ge r' + 2$.
- **Eq. (8)**: From $\sum_{j=a}^{b-1} (M_b/n_j)^2 = (M_b/M_a)^2 V_a - V_b$, since $w_b > w_a$ gives $4 \mid (M_b/M_a)^2$ and $2 \mid V_a$ (as $V_a \equiv 2 \bmod 8$), $(M_b/M_a)^2 V_a \equiv 0 \pmod 8$, so the RHS is $\equiv -2 \equiv 6 \pmod 8$. On the LHS, $(M_b/n_j)^2 \equiv 1, 4, 0 \pmod 8$ according as $v_2(n_j) = w_b$, $w_b - 1$, or $\le w_b - 2$. Because $w_b > w_a$, $A = \#\{v_2(n_j) = w_b\} \ge 1$; then $A + 4B \equiv 6 \pmod 8$ forces $A \ge 2$ even and $A + B \ge 3$, with $A + B = 3 \iff (A, B) = (2, 1)$ (orders $(w_b, w_b, w_b - 1)$). Taking $a$ immediately before $N$ in (7) gives $V_a = 2$, $w_a \ge 3 \implies w_b - 1 \ge 3 > 0 = v_2(N)$, so all counted rows lie strictly after $N$. Independently verified on genuine square-greedy orbits including a minimal 3-row witness $(M_0, V_0) = (50, 34)$, $a = 2, b = 5$, orders $[2, 1, 2]$.
- **Minor wording nit (`FIXABLE`, L184)**: "Across disjoint record intervals the rows charged are disjoint; the total increase in $w$ is the sum of the increments." For arbitrary disjoint record intervals $[a_k, b_k)$ ($b_k \le a_{k+1}$), $w$ may also increase in the gaps $[b_k, a_{k+1})$, so the total increase in $w$ is *at least* $\sum (w_{b_k} - w_{a_k})$, with equality when $w$ is flat on the gaps (which holds for the successive pure-run record entries immediately cited, since $w$ is invariant through each pure run).

---

## 4. Probe 3 Audit (§5–§6: Controls, External Dependencies, 6-Tier Honesty & Hard Gate)

- **All six §5 controls independently verified**:
  1. *R12-X §4.4 separators*: Separators at indices $3, 8$ among 13 roots from $(17, 12, e=3, M=192)$ indeed miss the old rational $2/M^2$ ($n_{\rm old} = s < 2^{2i+5}s$, $1/(\text{chosen}-1)^2 < 2/M^2$, $B_{\rm old} \ne \operatorname{lcm}(M, \text{chosen})$).
  2. *Ordinary Pell & rational prefixes*: `D = 192` gives `[2, 2, 2, 2, 2, 2, 3145168096063177073439746]`. Our verifier checked 35 Pell entries across 5 Pell pairs (including $r = 10$ for $(577, 408)$, omitted only because `verify_r13_f.py` L138 used `range(1, 10)`, which accurately reported 22 entries) and all 32 rows from $1/50, 1/101, 1/147, 1/257$.
  3. *R12-F X12*: Both mod-5 signs die at edge 3; the 10-root $3, 7, 3$ midpoint satisfies `max(prices) < 1 <= max(prices)*(D^2 z).denominator` with 0 adjacent square-class matches.
  4. *R12-F O12*: Reserved sibling pairs for `first in (4, 11)` are separated mod 169 under all units coprime to 13 (not just 1–12).
  5. *R11-O C2 (`24292165005`)*: Direct least-odd greedy selection yields fee 1 on rows 0–15 and prescribed gap with fee 11 on row 16.
  6. *R12-O D3–D4*: The 1,240-bit loop passes all congruence/Legendre/neighbor tests; $N = U + rV \implies aN > U + r$ holds identically for $a \ge 2, V \ge 1$; for the three reference pilots $(197, 8941, 36469)$, our verifier checked $p = 197$ by **direct brute-force iteration mod $197^3$** (no Taylor shortcut), confirming exact minimal returns $(16, 448, 88256)$, and cross-checked exact 1-period composition against the quadratic Taylor polynomial at $x + kp$ ($k = 0, 1, 2$) plus exact multiplicative order $d$ and no premature mod-$p^2$ return for all three primes, confirming exact joint cube lag `121968310254178093655040`.
- **Zero ES usage**: Confirmed zero references to or dependence on `EffectiveSubspace.lean` in any proof or control. External-dependency table (L201–L208) is accurate and transparent.
- **6-tier classification & Question G (L210–L223)**: Completely honest. Tiers 1–2 are marked `[OPEN]`; Tiers 3–5 are accurately scoped to their proved hypotheses; Tier 6 is `[EXACT COMPUTATION]` with no infinite inference. Question G's qualified yes within X (and explicit non-transfer to endogenous Odd addresses) matches the proved evidence.
- **Hard Gate PASS honesty (L8–L20)**: `PASS — X, including unbounded lifts` is fully justified and strictly accompanied by `[OPEN]` disclaimers on L18.

---

## 5. Per-Claim Verdict Table

| Claim / Component | Location | Verdict | Audit Notes |
|---|---|---|---|
| Hard Gate `PASS — X, including unbounded lifts` + `[OPEN]` scope | [report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-F/report.md#L8-L20) | **STAND** | All §1 headline claims proved unconditionally without lift bounds; non-claims explicitly stated. |
| §2 Setup, $Q^2 > n/2$, $\lambda < 2Q$, $N \sim nQ$, seed invariance | [report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-F/report.md#L24-L32) | **STAND** | Exact algebra; verified across 10,000+ exact states. |
| Eqs. (1)–(2): moves D, R, $\lambda < 2$, no RR, $0 < Y - x' < 1/Q$ | [report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-F/report.md#L34-L45) | **STAND** | Exact identities; one-sided $< 1/Q$ holds for all $Q > 1$. |
| Eqs. (3)–(4): $V'' = V'E/d^2 \ge E/J$, $0 \le h < 2sv^2$, $E \ge N/(2sv^2)$, $J \le h^2(h-rv^2)^2(h+rv^2)^2$ | [report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-F/report.md#L47-L65) | **STAND** | $d^2 \mid V'J$ and $(h+rv^2)^2$ divisibility hold without coprimality assumptions. |
| §3.1 Eq. (5): $J \le 324 r^4 C^{18}$, $V'' \ge Q^2/(1296 \lambda^3 C^{25})$, $\lambda > Q^{0.55}$ | [report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-F/report.md#L71-L82) | **STAND** | Every constant, exponent, and effective threshold ($Q \ge 10^{35}$) verified in exact integer arithmetic. |
| §3.1 After-R calculation: $k$, $\gcd(L, N) \le 8C^9$, $64C^{16}$ / $16C^8 Q$, $A \le 4096C^{34}Q$, $V''' \ge Q^2/(16384C^{39}) > C$ | [report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-F/report.md#L84-L106) | **STAND** | Airtight; $k = rv^3$ holds iff $s = r = v = 1$, which is genuinely in §3's scope; $V''' > C$ holds for $Q \ge 431$. |
| §3.2 Dyadic reserve $v_2(Q) \le 0$, $v_2(\lambda) \ge 0$, horizon $i + 2 + 2w + 3$ | [report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-F/report.md#L108-L112) | **STAND** | Ultrametric check and worst-case RD counting exact; first-block failure uses 4 cuts. |
| §3.2 Light-tail theorem, $1/20000$ excess, subpower $8/5 + o(1)$ & $\gcd(M, n) \ge n^{2/5 - o(1)}$ | [report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-F/report.md#L114) | **STAND** | Exact rational exponent algebra; $N \ge n^{5/3} \implies \lambda \le Q^{1/2+o(1)} < Q^{0.55}$. |
| §4 Opening & Eq. (6): $N = \lceil g(2T^2-1)/2 \rceil$, odd $g > 1$ price $V'' \ge 16T^2/g^3$ | [report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-F/report.md#L116-L134) | **STAND** | Converse $g < T + \sqrt{T^2-1}$, $\gcd(N, g) = 1$, and coprime factorization of $J$ all exact. |
| §4.1 Elementary proof of no Pell parameter switch ($b_l = g b_{2m-l}$, $z \mid l$, $g \ge 2T + 1$) | [report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-F/report.md#L136-L156) | **STAND** | Completely self-contained in $\mathbb Z[\sqrt{d_0}]$, including small heights ($T = 2$). |
| §4.2 Run prices ($16\sqrt T \ge N^{1/5}$, $T^2/3 \ge N^{2/3}/3$, $r \to \infty$), $\le 2$ repeats, $1+1/15$ & $1+2/9$ | [report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-F/report.md#L158-L168) | **STAND** | Uniform $N < E < \frac{3}{2} N$ and $x'' \asymp N^{3/2}$ verified; $J = 2(T+1)$ sharp at $T \equiv 7 \bmod 8$. |
| §4.3 Eq. (7): Pell refill $N = T^3 - (T-1)/2$, $V_{\rm out} = 4T^2 - 3T + 1$, $v_2(M) \ge r' + 2$ | [report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-F/report.md#L169-L178) | **STAND** | Exact ($d^2 = (T+1)/2 = T_{\rm prev}^2$, $T \equiv 1 \bmod 8$); $r \ge 1$ necessity verified. |
| §4.3 Eq. (8): Mod-8 record refill constraint, $\ge 2$ maxima, $\ge 3$ rows strictly after $N$ | [report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-F/report.md#L179-L184) | **STAND** | Exact mod-8 proof; realized on genuine 3-row square-greedy orbit $(50, 34)$. |
| §4.3 Disjoint record intervals wording ("total increase in $w$ is the sum of the increments") | [report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-F/report.md#L184) | **FIXABLE** | Replace "is the sum" with "is at least the sum (with equality when $w$ is constant between intervals, as across pure runs)". |
| §5 Controls (R12-X §4.4, Pell/prefixes, X12, O12, C2, D3–D4 pilots) & external-dependency table | [report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-F/report.md#L188-L208) | **STAND** | All controls independently reproduced (incl. direct brute-force $p = 197 \bmod 197^3$); zero ES usage. |
| §6 6-tier classification & Round 13 question G | [report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-F/report.md#L210-L223) | **STAND** | Fully honest tier boundaries and negative transfer caveats. |
| §7 Verifier coverage of `k == r*v**3` & `R-`, plus L233 phrasing on negative $k$ | [verify_r13_f.py](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-F/verify_r13_f.py#L57-L88), [report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-F/report.md#L233) | **FIXABLE** | Both `k == r*v**3` (for $v \ge 2$) and `k < 0` (always after R) are provably unreachable in `rational_tests()`; add $v = 1$ calls to `edge()` and clarify L233 that only $h < 0$ occurs. |

---

## 6. Independent Verification Reproduction

Command from workspace root (`$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab`):

~~~sh
python3 -B theory-exploration/round13/r13-redteam/verify_r13_rt_f.py
~~~

Observed exit code **0**, stdout:

~~~text
Probe 1A PASS: nonint={'+': 9240, 'D': 11, '-': 214, 'RD': 210, 'R+': 465}, int_sample={'RD': 27, 'D': 53, '+': 53, 'R+': 26}, r13f_dead_exc=0, v1_exc_hits=26 (u+v survives in all)
Probe 1B PASS: exact constants, thresholds (Q*=10^35, 431), 8/5 & 1/20000, dyadic horizon verified
Probe 2A PASS: 8099 integral starts (T0=2..90), max_repeats=2, 2-repeat samples=[(2, 1, 1), (4, 1, 2), (8, 1, 3)], sharp J=2(T+1) samples=[(2, 1, 7, 16), (2, 2, 7, 16), (4, 2, 31, 64)]
Probe 2B PASS: 35 Pell eq.(7) entries (5 Pell pairs incl. r=10..12), r=0 neg control confirmed, genuine 3-row eq.(8) orbit orders=[2, 1, 2]
Probe 3 PASS: separators=[3, 8], other_rows=32, X12 matches=0, O12/C2 ok, p=197 direct ret_p3=88256, joint_lag=121968310254178093655040
[EXACT COMPUTATION] R13-RT-F INDEPENDENT VERIFIER PASS
~~~
