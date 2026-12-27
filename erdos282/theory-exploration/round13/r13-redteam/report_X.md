SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R13-RT-X · Independent Hostile Red-Team Audit of R13-X

## 1. Overall Verdict and Executive Summary

* **Overall verdict:** **`STAND` (with one minor clerical `FIXABLE` line-range typo at L73; zero `BROKEN`, zero `DOWNGRADE`).**
* **Audited artifacts (read-only):**
  * [report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-X/report.md) (465 lines)
  * [verify_r13_x.py](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-X/verify_r13_x.py) (335 lines)
  * Read-only cross-checks: [R12-X report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round12/r12-X/report.md) (L127, L213–354) and the three archive files cited in §3.1.
* **Independent verifier:** [verify_r13_rt_x.py](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-redteam/verify_r13_rt_x.py) (built from scratch, standard library only, exact integer/`Fraction` arithmetic, zero `float` usage, exit code `0` under `python3 -B`).

Every unconditional theorem, quantitative exponent ($\eta = 10^{-12}$, $Q = n^{10^{-10}}$, horizon $i + 100 + 32\lceil\log_2 N\rceil$), local Pell/Hensel construction, ledger identity, counterexample, and the strictly quarantined conditional Vojta deduction in §8 withstood adversarial verification. The single non-`STAND` finding is a clerical 1-line omission in the §2 X1 audit table (`report.md` L73 lists `351` instead of `351–352` for the wrapped dyadic-valuation paragraph of `R12-X`), which has zero mathematical impact. Several numerical bounds in §§4.2, 5.5, 6.1 are strictly conservative (valid with extra slack); they are logged as non-blocking observations below.

## 2. Per-Claim Verdict Table

Line numbers refer to [report.md](file://$HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round13/r13-X/report.md) (SPDX line = 1).

| Claim / Component | `report.md` Lines | Stated Status | Audit Verdict | Audit Summary |
|---|---|---|---|---|
| Main theorem eq. (1) (triggers 1 & 2, $\eta=10^{-12}$, horizon, consequences) | L8–26 | `[PROVED — PAPER]` / `[OPEN]` / `[CONDITIONAL]` | **`STAND`** | Both triggers, $\eta=10^{-12}$, worst-case horizon $i+5.5+4.5\log_2 N < i+100+32\lceil\log_2 N\rceil$, and $\limsup \log M_i/\log n_i \ge 1+\eta/2$ verified. |
| Domain, strict suffix, cleared LCM eq. (2) | L28–45 | `[PROVED — PAPER]` | **`STAND`** | $\Delta(n)<4/n^3$, $n_{i+1}>n_i^{3/2}/2$, $(t,s)=(t,U)=1$, $n\le M<n\sqrt V$, $m\le M'\le n^2\sqrt V$ verified. |
| §2 X1 dependency table (R12-X L213–349, L354; repair L265/L269; L127) | L47–72, L74–76 | `[PROVED — PAPER]` | **`STAND`** | Exact line-by-line match against `R12-X/report.md`; category split (A/B/C/D) and L269 repair accurate. |
| §2 X1 dependency table row `351` | L73 | `[PROVED — PAPER]` | **`FIXABLE`** | Clerical range omission: dyadic-valuation paragraph in `R12-X/report.md` wraps across **L351–352** (L352 contains $w(x_{i+1})=w(x_i)-1-|w(u_i)|/2$, odd-order split, and `This proves (12).`). Change `351` to `351–352`. |
| §3.1 Sharp square burst $U\ge 2n+1$, uniqueness, $\limsup \ge 7/6$ | L80–88 | `[PROVED — PAPER]` | **`STAND`** | $U=k(2s+k)\ge 2n+1$, uniqueness $(t=1,g=n,M=n^2,b=n+1)$, and $B_i\le n_i^{2+o(1)}\implies 7/6$ verified. |
| §3.1 Archive prior-equivalence check | L89–90 | `[EXACT COMPUTATION]` | **`STAND`** | Verified against all three cited archive files and repository-wide grep; none proves the sharp LCM burst + equality characterization. |
| §3.2 Varying squarefree part: spacing + exact Pell enumeration | L92–104 | `[PROVED — PAPER]` | **`STAND`** | Spacing, strict ceiling filter, strip reduction $[\sqrt d,\epsilon_A\sqrt d)$ with $s_0\ge 0$ verified against brute force (246 states across 4 $(A,b,T)$ instances, exact set equality). |
| §4 Local divisor eqs. (3)–(6), valuation & height bounds | L106–140 | `[PROVED — PAPER]` | **`STAND`** | Verified prime-by-prime across 13,321 triples (28,679 ramified checks), including $p=2$ and ramified primes; $h(X)+h(Y)\le 8L+o(L)<16L$. |
| §4.1 Moving same-class 64-interval pigeonhole (zero Subspace Thm) | L142–145 | `[PROVED — PAPER]` | **`STAND`** | $\alpha,\nu\in(L,5L)$, $\theta\in(1/5,1]\implies 1\le a,b\le 64$, $h_\infty(X^a/Y^b)=\frac12|a\alpha-b\nu|\le 5L/128 < 5L/64$, uniform across varying quadratic fields. |
| §4.2 Fixed-menu localization via Evertse–Ferretti Annals 2013 (1.1), eq. (7) | L146–170 | `[PROVED — PAPER]` | **`STAND`** | All & only archimedean places $S$, $N_*=128$, $r=16640$, $|\det|=1$ bases, both $\mathcal L$ margins, $h(\mathbf w)\le 16N_*L+O(1)$ (via $j_\ell,k_\ell\ge 0$), and Galois conjugation verified. |
| §4.3 Moving-field quantitative obstruction & biquadratic height | L171–173 | `[PROVED — PAPER]` | **`STAND`** | Biquadratic archimedean height $=\max(a\alpha,b\nu)/2$, inertia flip, trace finite mass $\gg L$ verified. |
| §5.1 Four-ratio theorem eq. (8), eq. (9), table (D, R, S, T) | L179–219 | `[PROVED — PAPER]` | **`STAND`** | Exhaustive check over $1\le l\le 256, 1\le k\le 128$ yields exactly $\{1,2,3/2,4/3\}$; $0\le C<2$ and all 4 table rows verified symbolically in `Fraction`. |
| §5.2 Divisibility eqs. (10)–(11) & R, S, T polynomial reductions | L220–250 | `[PROVED — PAPER]` | **`STAND`** | $F<2<J_0$ blocks $F=J_0$; $3e^2-F^2\ne 0$ ($\sqrt 3\notin\mathbb Q$); T escape $F=e$ forces S with $a=z$ rational. Verified over 1,809 rational parameter tuples. |
| §5.3 D-string first failure ($H<n^{1/3}$, $C=H=1\implies\text{R}\implies F=1$) | L251–258 | `[PROVED — PAPER]` | **`STAND`** | $H$ even integer, $H\mid n^2$, $r>2H^2$, $n>2H^3-H\ge H^3$, odd $n=r^2/2-1$, $m=n^2$, $n_{\text{next}}=n^3-(n-1)/2$, $F=1$ verified. |
| §5.4 Quantifiers, delay, two-lift trigger ($[Z]=[U(z+2)]$), consequences | L259–269 | `[PROVED — PAPER]` | **`STAND`** | Prime parity of $z\pm 2$ at odd $p\nmid U$ keeps $[Z]$ in finite menu $\mathcal P\cup\{2\}$; exact reduction to Trigger 1 at same start $i$. |
| §5.5 Explicit $\eta=10^{-12}$ exponent check | L271–288 | `[PROVED — PAPER]` | **`STAND`** | Every exponent verified in exact `Fraction`: $27\eta<\tau$, $D_*\le 4Q^{15}<Q^{17}$, $4D_*<Q^{18}$, $Q^{54}$, $G^2\le Q^{120}m\le Q^{237}m\le Q^{240}m$ vs $m^{3/2}Q^{-4}$. |
| §6.1 Bounded run length eqs. (12)–(13), trace squaring & $v_2(z_k)=O_B(1)$ | L292–306 | `[PROVED — PAPER]` | **`STAND`** | $\gcd(p^2-2q^2,q^2)=1$ (including even $q$), $v_2(z_k)$ bounded for both even and odd $z_1$, sharpness family $V=2$ verified. |
| §6.2 Irreversible ledger eqs. (14)–(15) & R12-F X12 mod-5 cross-check | L308–336 | `[PROVED — PAPER]` | **`STAND`** | Dyadic sum $=\lfloor(h-1)^2/4\rfloor$, history monotonicity, exact multiplicative form of (15), $D\mid Q_j$, and X12 mod-5 graph (both signs, max path length 2) verified. |
| §7 One-jump purchase to 7 ($h+1$ outgoing 7-to-7 steps) | L338–350 | `[PROVED — PAPER]` / `[OPEN]` | **`STAND`** | Hensel lift mod $k^2$, $D=7ly$ odd, $n_0=k, U_0=7$, $h+1$ outgoing steps with $g_{1+j}=l\cdot 2^{h-j}$, dyadic price $\binom h2$ verified for $h\in\{3,4,5,6,8\}$. |
| §8 Conditional Vojta Conjecture 9 blowup & curve exclusion, eq. (16) | L352–373 | `[CONDITIONAL]` / `[OPEN]` | **`STAND`** | Strictly quarantined; $K_{Y_0}+D_0\sim E$, $h_E\ge \mathcal G-O(1)$, $N_{\rm fin}(D_0)=\mathcal B+O(1)$, discriminant $o(L)$, graph ampleness, curve normalization, and $(g_0,\deg D_0)=(0,2)$ toric kill all verified. |
| §9.1 Witness propagation, `1/162` refutation, burst-stop $n=2k, m=k^2-1$ | L376–390 | `[PROVED — PAPER]` / `[REFUTED]` | **`STAND`** | Witness propagation, top-two gap test, `1/162` exact trajectory, and burst-stop family ($16\le k\le 100$) verified. |
| §9.2 Broad scan (6,505 seeds) & 24-step replays $(50,50)$, $(144,169)$ | L392–401 | `[EXACT COMPUTATION]` / `[OPEN]` | **`STAND`** | All 6,505 entries, stop histogram, guard misses, class changes, and bit lengths reproduced independently. |
| §9.3 Genuine resets $D=5355, V_0=43$ and $D=472, V_0=38$ | L403–416 | `[EXACT COMPUTATION]` | **`STAND`** | All table entries (including $t_3,t_4,t_5$ and $M_1,g_1,s_1$, not asserted in `verify_r13_x.py`), $K_6$ orders `[1,3,2]`, 24-step bit lengths, and $D=472$ verified. |
| §10–§11 External dependencies, 6-tier honesty, reproduction | L418–465 | Meta / `[EXACT COMPUTATION]` | **`STAND`** | Citations (Evertse–Ferretti Annals 2013; Yasufuku MPCPS 2025 Conjecture 9) verified; 6-tier calibration exact; `verify_r13_x.py` output reproduced verbatim. |

## 3. Detailed Hostile Audit by Probe

### Probe 1: §4.1–4.2 Moving Same-Class Pigeonhole & Fixed-Menu Localization

* **Eqs. (3)–(6) (L108–140):**
  * Eq. (3): From $H^2 = g^2 U/V < 2n$ and $U\ge 1$, $g<\sqrt{2nV}$. Shifted by one step ($Z\ge 1$), $g'<\sqrt{2mU}$, so $s'=x'\sqrt U/g' > (m-1)/\sqrt{2m} = \sqrt{m/2}(1-1/m)$. Since $s'\mid M'=gst$, $(s'/\gcd(st,s'))\mid g$, hence $J=\gcd(st,s')\ge s'/g$.
  * Eq. (4)–(5): Direct expansion gives $(X-1)^2/X = (u+u^{-1})^2-4 = 16V(st)^2/U^2$ and $(Y-1)^2/Y = 4(s')^2/Z$. At any finite place $v\mid p$ (including $p=2$ and ramified primes, using $v^*(p)=1$ and $\sum_{v\mid p}\lambda_v = 1$), $v^*(u+u^{-1})<0\implies |v^*(u)|=-v^*(u+u^{-1})\le v_p(U)$, giving $\mathcal B(X)\le 2\log U$ and $\mathcal B(Y)\le \log Z$. Whenever $v_p(J)-v_p(U)-\frac12 v_p(Z)>0$, both $(X-1)^2/X$ and $(Y-1)^2/Y$ have strictly positive $v^*$-valuation, forcing $v^*(X)=v^*(Y)=0$ and $\min(v^*(X-1),v^*(Y-1)) \ge v_p(J)-v_p(U)-\frac12 v_p(Z)$; summing yields $\mathcal G \ge \log J - \log U - \frac12\log Z > (\frac14-o(1))L$ (and $\ge L/5$ when $V,U,Z\le Q=n^{10^{-10}}$, $Q\ge 100$).
  * Height bound $h(X)+h(Y)\le 16L$: Even without assuming $V,U$ nonsquare, $w<2n\sqrt V$ and $w'<2m\sqrt U\le 2n^2\sqrt{VU}$ yield $h(X)+h(Y)\le 8L+3\log V+3\log U+\log Z+6\log 2 < 9L < 16L$.
  * Eq. (6): For any $a,b\in\mathbb Z$ (including zero or negative) with $T=X^aY^b\ne 1$, $v^*(X-1),v^*(Y-1)\ge c_v>0$ gives $v^*(X)=v^*(Y)=0$, $v^*(X^{-1}-1)=v^*(X-1)$, hence $v^*(X^aY^b-1)\ge c_v$. The product formula on $T-1\ne 0$ gives $h(T)\ge h(T-1)-\log 2\ge \mathcal G-\log 2$.
* **§4.1 Moving same-class pigeonhole (L142–145):**
  * Squares at $V$ or $U$ are excluded by §3.1 ($U\ge 2n+1$ or $Z\ge 2m+1$). Thus $K=\mathbb Q(\sqrt V)=\mathbb Q(\sqrt U)$ is real quadratic and conjugation simultaneously sends $X\mapsto X^{-1}, Y\mapsto Y^{-1}$.
  * Bounds: $\alpha=\log X > 2\log(2n-1)>L$, $\nu=\log Y > \log(2m-1)>L$, and both $<4L+2p_0+4\log 2<5L$. Hence $\theta=\min(\alpha,\nu)/\max(\alpha,\nu)\in(1/5,1]$.
  * Edge cases checked: 64 half-open intervals $[j/64,(j+1)/64)$ for $0,\dots,64$ give $1\le p\le 64$ and $|p\theta-q|<1/64$. Since $p\theta > 1/5 > 1/64$, $q=0$ is impossible ($q\ge 1$); since $p\theta \le 64$, $q\le 64$. If $X^a/Y^b\in\mathbb Q$, conjugation gives $X^a/Y^b = Y^b/X^a \implies X^a=Y^b$ directly. Otherwise the two real places contribute $\frac12|a\alpha-b\nu|\le 5L/128 < 5L/64$ and finite places at most $64\mathcal B$, contradicting $\mathcal G-\log 2 \ge L/5-\log 2$ unless $X^a=Y^b$. Uniform across varying quadratic fields; zero Subspace Theorem used.
* **§4.2 Fixed-menu localization (L146–170):**
  * Evertse–Ferretti, *Annals of Math.* 177 (2013), pp. 513–514, (1.1), over fixed totally real multiquadratic $K$ with $S=$ all and only archimedean places. Eq. (7) is projectively invariant and equivalent to (1.1) after taking logs and adding $rh(\mathbf z)$.
  * First application ($N_*=128$, $r=16640$): Star-difference bases have $|\det|=1$ for every pivot (verified explicitly). Exact rational evaluation gives $16N_* + (2r+1)N_*\cdot 6\cdot 10^{-10} - r/5 \approx -1279.9974 < -1$, and $\epsilon = 1/(32N_*)$ gives $-\epsilon(16N_*L+\log 2) = -L/2 - O(1) > -L$.
  * Second application (shortest recurring relation, $s\ge 3$): Basis matrices have $|\det|=1$. **Conservative slack note:** summing the three bounds on $N_*\mathcal B$ ($s$, $1$, and $s-1$) yields $2s N_*\mathcal B$, so the stated $3sN_*\mathcal B$ is valid with $sN_*\mathcal B$ spare slack; $3(r+1)N_*\cdot 6\cdot 10^{-10} \approx 0.003834 < 1/10$. Height bound $h(\mathbf w)\le 16N_*L+O(1)$ holds cleanly (without a factor of 2) because all grid exponents satisfy $0\le j_\ell,k_\ell\le N_*$, so $\max_\ell |T_\ell|_v \le \max(1,|X|_v)^{N_*}\max(1,|Y|_v)^{N_*}$.
  * Galois conjugation on $u^{2a}=(u')^b>1$ rules out distinct nontrivial classes (biquadratic flip inverting $u$, fixing $u'$) and one trivial class; §3 rules out both trivial. Hence $[R_i]=[R_{i+1}]$.

### Probe 2: §5 Four-Ratio Theorem, Polynomial Reductions, & Explicit $\eta = 10^{-12}$ Exit Cost

* **Eq. (8)–(9) & table (L179–219):** Exhaustive check over $1\le l\le 256, 1\le k\le 128, \gcd(l,k)=1$ confirms $l-\gcd(2k,l)\le \min(k,2l-2k)$ reduces strictly to $l/k\in\{1,2,3/2,4/3\}$ (odd $l$: $2k-1\le l\le k+1 \implies (1,1),(3,2)$; even $l$, odd $k$: $2k-2\le l\le k+2 \implies (2,1),(4,3)$). Eq. (9) ($J_0^2 = Cm + (H^2-C^2)/4$, $0<n^2/H-H/2-x'<n^{-1/2}\implies 0\le C<2$) and all four table rows D, R, S, T (including uniqueness of the reverse map and $\zeta=1\implies \log m/\log n\to 3/2$ in S) are algebraically exact.
* **§5.2 Eqs. (10)–(11) & R, S, T reductions (L220–250):**
  * Eq. (10): $4(M')^2=U\{(2m-C)^2-H^2\}$ reduces mod $g'$ to $g'\mid U d_0^2(C^2-H^2)$; requires no rationality or smallness of $Z$.
  * Eq. (11): After a non-D row with rational $J_0$, $J_0^2\ge m/(2Q)>4 \implies J_0>2>F$, so $F=J_0$ is impossible. $16(M'')^2 = Z J_0^2 T^2(T^2-4)$ is exact, and $T=2m/J_0=2ct'/c_2$ has $\operatorname{den}(T)\mid c_2\le\sqrt Z\le\sqrt Q<Q$.
  * Polynomial reductions:
    * R: $T=2J_0/H$ gives $\operatorname{num}(T)\mid 2\operatorname{den}(H)\operatorname{num}(J_0)$, bounding $\gcd(G,\operatorname{num}T)\le 2Q\cdot 4Q^3=8Q^4<Q^6$.
    * S: $T^2=(z+2)(z-1)^2$, $J_0^2=e^2(z+2)z^2$. Reducing $D_*(F^2-J_0^2)$ mod $p+2q$ gives $D_*F^2\ne 0$; mod $p-q$ gives $D_*(F^2-3e^2)\ne 0$ (nonzero since $\sqrt 3\notin\mathbb Q$, verified via 3-adic valuation parity).
    * T: $T=z^2-2$, $J_0=e(z^2-1)$; mod $p^2-2q^2$ gives $D_*(F^2-e^2)$, vanishing for positive $F,e$ iff $F=e$. When $F=e$, $F=J_0/(T+1)$ triggers Row S at the next step with $\tilde\lambda=\lambda^2$, $\tilde a=z\in\mathbb Q$, $\tilde z=T$, and rational $\tilde J_0=(e/2)z(z^2-2)$, closing cleanly on recentering.
* **§5.3 D-string first failure & §5.4 two-lift trigger (L251–269):**
  * At D, $H^2+2mH-2n^2=0$ forces $H$ an even integer dividing $n^2$. At first failure, $n=r^2/(2H)-H$ and $(2H)^2<2r$ give $n>2H^3-H\ge H^3$ ($H<n^{1/3}$) and $m>n^2/H-H/2\ge n^2/(2H)$, forcing $Z>Q$ via (10) unless $C=H$. Since $H\in\mathbb Z_{>0}$ and $C<2$, $C=H=1$; $r$ even gives $n=r^2/2-1$ odd, R gives $m=n^2$ and $J_0=n$ odd, forcing $n_{\text{next}}=n^3-(n-1)/2$ and $F=1$, excluded by R in (11).
  * Two-lift trigger: In S, $z=2bt/c$ is $p$-integral at every odd $p\nmid U$, $(z+2)(z-2)=4s^2/U$ has even $p$-adic order, and $p$ cannot divide both $z+2$ and $z-2$ (difference $4$). Thus $v_p(z+2)$ is even for all odd $p\nmid U$, keeping $[Z]=[U(z+2)]$ in the fixed finite menu generated by $\mathcal P\cup\{2\}$. Applying §4.2 to $(U,Z,V_{i+3})$ forces $[U]=[Z]$, reducing to Trigger 1 at the exact same start $i$.
  * Horizon check: Worst case reaches D at $b\le i+2$ with $n_b<N^9$, duration $h\le \log_2\sqrt{2n_b}<\frac12+4.5\log_2 N$, plus 3 rows for §5.3: $j\le i+5.5+4.5\log_2 N < i+100+32\lceil\log_2 N\rceil$.
* **§5.5 Explicit $\eta = 10^{-12}$ arithmetic (L271–288):** Every single exponent passes exact `Fraction` checks at $Q=n^{10^{-10}}\ge 100$:
  * $n_{i+3}<n^{27}\implies V_{i+3}\le n_{i+3}^\eta < n^{27\cdot 10^{-12}} < Q$.
  * Bullet 1: $H<w$ holds identically since $H^2=n^2-x^2<n+x\iff n-x<1$; $h(\gamma)\le(T_0+p_0)/k$; $(10k+d)p_0/T_0 \le 2564\cdot 10^{-10} < 1$.
  * Bullet 2: $bc\le Q$, $m/(2Q)\le J_0^2\le 3m$, $g'\le 4Q^3(1+H^2)<Q^4(1+H^2)$, $Z\ge mQ^{-10}/(1+H^2)^2$; first-failure $11\cdot 10^{-10}<1/3$.
  * Bullet 3: $d_1\le Q$, $q\le Q^2$ (in T, $q\le \operatorname{den}(H)\operatorname{num}(C)\le 2Q^{3/2}<Q^2$ for $Q\ge 100$), $D_*\le 4Q^{15}<Q^{17}$, $|D_*\cdot\text{const}|<4D_*<Q^{18}$, $\gcd(G,\operatorname{num}T)\le Q^{18}\cdot(Q^{18})^2=Q^{54}$, $|\operatorname{num}(T^2-4)|\le 8Q^3 m<Q^4 m$. **Conservative slack note:** $\gcd(G^2,P^2)=\gcd(G,P)^2$ directly gives $G^2\le 16Q^{119}m<Q^{120}m$, whereas the report's conservative 4th-power step gives $Q^{1+16+216+4}m=Q^{237}m\le Q^{240}m$ — valid either way, contradicting $G^2\ge m^{3/2}Q^{-4}$ since $244\cdot 10^{-10}<1/2$.

### Probe 3: §6–§7 Bounded Run Length, Irreversible Ledger, & One-Jump Refill

* **Eqs. (12)–(13) (L292–306):**
  * **Conservative slack note on (12):** $b\le a+2$ and $f+3>a+r-1$ actually give $r\le h+5$, so $r\le h+7$ has 2 states of extra margin. Likewise $2^h>\log_2 B+1$ rules out $\operatorname{den}(z_b)\ge 2$ whether evaluated after $h$ or $h-1$ halvings.
  * Trace denominator squaring under $z\mapsto z^2-2$: for any coprime $p/q$ with $q\ge 2$ (including even $q$, where $p$ is odd so $p^2-2q^2$ is odd), $\gcd(p^2-2q^2,q^2)=1$.
  * $v_2(z_k)=O_B(1)$: $v_2(z_{2m})\le 1$; for even $z_1$ and odd $k$, $z_k(t)=tP_{(k-1)/2}(t^2)$ with $P(0)=\pm k$ odd and $4\mid t^2$, giving $v_2(z_k)=v_2(z_1)$ exactly; for odd $z_1$, even traces occur iff $3\mid k$ and $z_1^2\equiv 1\pmod 8\implies v_2(z_3)=1$ always (so in fact $v_2(z_k)\le 1$ for all $k\ge 1$ when $z_1$ is odd).
  * Opening transitions ($j<b$) pull back as totally positive norm-1 units in $\mathbb Q(\sqrt A)$ via $X^l=w_b^{\pm k}$, bounding $v_2(t_j)=O_B(1)$ and proving $r\le v_2(M_a)+O_B(1)$. Sharpness family $V=2,(3+2\sqrt 2)^k$ ($k$ odd) verified ($v_2(y)=1, v_2(M)=h+2$, $\ge h+1$ states).
* **Eqs. (14)–(15) & X12 (L308–336):** Dyadic sum $\sum_{j=2}^{h-1}\lceil(h-j)/2\rceil = \lfloor(h-1)^2/4\rfloor$ verified identically; history monotonicity holds because $m_1+m_2+x_0+x_1\ge\operatorname{top2}(m_1,m_2,x_0,x_1)$; multiplicative exact form of (15) and $D\mid Q_j$ verified on live orbits; X12 mod-5 directed graph ($1\to\{2,3\}\to 4$ and its negative) verified to admit no path of length 3.
* **§7 One-jump refill & §9.3 resets (L338–350, L403–416):** Hensel lift mod $k^2$, $D=7ly$ odd, $V=(D^2+7)/k^2$, $n_0=k, U_0=7$, $h+1$ outgoing 7-to-7 steps, and dyadic price $\binom h2$ verified for $h=3,4,5,6,8$. For $D=5355, V_0=43$, every cell of the §9.3 table (including $t_3,t_4,t_5$ and $M_1=4375035, g_1=6783, s_1=645$ not asserted in `verify_r13_x.py`), $K_6$ orders `[1, 3, 2]`, 24-step bit lengths `(152821, 458268, 458077)`, and $D=472, V_0=38$ (`[38, 2518, 2637414, 38]`, $t_2=1$, $M_3\ne M_0$) all verified identically.

### Probe 4: §3 X3 Square Burst & §9 X4

* **§3.1 Sharp burst:** Uniqueness $U=2n+1\iff (t=1,g=n,M=n^2,b=n+1)$ verified across the cell scan and directly for $8\le n\le 200$; archive comparison verified against all three cited files.
* **§3.2 Pell enumeration:** Tested soundness **and** completeness by comparing §3.2's Pell-strip construction (allowing $s_0=0$ in $[\sqrt d,\epsilon_A\sqrt d)$) against exhaustive brute-force state enumeration up to $n\le 150$ for $(A,b,T)\in\{(2,1,10),(3,2,15),(5,1,12),(7,1,15)\}$ — exact set match across all 246 strict states.
* **§9.1–9.2:** Witness propagation, top-two gap criterion on odd $p\equiv 3\bmod 4$, `1/162` counterexample, burst-stop family ($n=2k, m=k^2-1$ for $16\le k\le 100$), 6,505-entry scan histogram, and 24-step replays $(50,50)$, $(144,169)$ all independently verified.

### Probe 5: §8 Conditional Vojta Conjecture 9, §2 X1 Dissection, & Honesty

* **§8 Quarantine & Geometry (L352–373):** Strictly quarantined as `[CONDITIONAL]` in §§1, 8, and 10; eq. (16) accurately reflects Vojta's bounded-degree proximity conjecture (Conjecture 9 in Yasufuku, *Math. Proc. Cambridge Philos. Soc.* 178(1), 2025, in the weaker nontruncated $N_{\rm fin}$ form with arbitrary $C_\epsilon$).
  * Blowup $Y_0=\operatorname{Bl}_{(1,1)}((\mathbb P^1)^2)$: $K_{(\mathbb P^1)^2}+D_{\rm base}\sim\mathcal O(0,0)\implies K_{Y_0}+D_0\sim E$. The $(1,1)$-bidegree sections $(X_1-X_0)Y_0, X_0(Y_1-Y_0), X_1Y_1-X_0Y_0$ vanish solely at $([1:1],[1:1])$ over every $\mathbb F_p$ (verified for $p=2,3,5,7,11$) and generate the maximal ideal $(X-1,Y-1)$, realizing $Y_0$ as a graph with $h_{A_0}(P)=O(L)$. Effectivity of $E$ gives $h_E(P)\ge \mathcal G-O(1)$, and $N_{\rm fin}(D_0,P)=\mathcal B+O(1)=o(L)$ (invariant under base change to any fixed $k$).
  * Discriminant: $\operatorname{Disc}(\mathbb Z[\sqrt V,\sqrt U]) = 256 V^2 U^2$, tower formula handles subfields and fixed base extension $k$, preserving $\log|\operatorname{Disc}(k(P))|/[k(P):\mathbb Q]=o(L)$.
  * Curve step: Vertical/horizontal/boundary components and points are excluded since $X,Y\to\infty$. On normalization $C_0/k$ of any recurring irreducible component, $D_0=(\phi^*D_{\rm base})_{\rm red}$ satisfies $\phi^*D_{\rm base}-D_0\ge 0\implies N_{\rm fin}(D_0,P)\le\mathcal B+O(1)=o(L)$, $\phi^*\mathcal O(1,1)$ is ample of height $\asymp L$, and $2g_0-2+\deg D_0>0$ contradicts (16) on $C_0$. Since $\deg D_0\ge 2$, only $(g_0,\deg D_0)=(0,2)$ remains, forcing $X^aY^b=c\in k^\times$; eq. (6) forces $c=1$, positivity forces opposite signs, and Galois inversion in $\mathbb Q(\sqrt V,\sqrt U)$ excludes distinct classes. Combining with Trigger 1 of (1) gives the conditional absolute gap $\delta>0$.
* **§2 X1 Line-by-Line Audit (L47–76):** Every row of the table and prose references (`L127`, `L265`, `L269`, `L213–349`, `L354`) match `R12-X/report.md` to the exact line, with the sole clerical exception of **L73** (`351` $\to$ `351–352`, omitting the second line of that paragraph).
* **§10 External Dependencies & 6-Tier Honesty (L418–436):** Accurate and conservative throughout; no hidden uniformity assumptions, no peer-review mischaracterization of Conjecture 9, no overclaiming across the 6 tiers.

## 4. Independent Verification Output

```sh
python3 -B theory-exploration/round13/r13-redteam/verify_r13_rt_x.py
```

Observed exit code `0`:

```text
[Probe 1 PASS] triples=13321, ramified_checks=28679, thetas=4092, coeff1_lt_neg1279=True, coeff2_lt_1_250=True
[Probe 2 PASS] ratios=[(1, 1), (2, 1), (3, 2), (4, 3)], poly_tests=1809, eta_checks=OK
[Probe 3 PASS] refills=5, K6=[1, 3, 2], D=472 verified
[Probe 4 PASS] sq_hits=2205, sharp_hits=4, pell_states_matched=246, scan=6505
[Probe 5 PASS] blowup_base_locus=unique, disc=256V^2U^2, curve=(0,2), L352_catch=confirmed
[EXACT COMPUTATION] R13-RT-X ALL PROBES PASS
```
