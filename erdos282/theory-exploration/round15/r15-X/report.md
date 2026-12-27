SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R15-X — A moving two-class exclusion from simultaneous history charges

**Paper claim.** On any infinite rational square-greedy trajectory, with any fixed history seed, if infinitely many windows of **14 consecutive residuals** use at most two rational square classes (the pair may change completely between windows), then
$$
 \limsup_i \log M_i/\log n_i \ge 1+\delta
$$
for an absolute, explicit $\delta>0$. In particular on a subpower tail every sufficiently late 14-window has at least three classes. This is not the assertion that its rank is at least three. No contradiction is obtained for arbitrary moving classes. No infinite rational example or universal termination is claimed.

## 1. Input and the finite-window core

Use the ordinary strict suffix of [R14-X](../../round14/r14-X/report.md). After a skipped root with sufficiently small positive remainder, the ordinary ceiling persists because the residual after a strict step is less than $4/n^3$. On an infinite trajectory in the original rational windows there are arbitrarily late skips: using all roots from 2 exceeds the available amount (remove 1 first in the upper window), and a last skip $m\ge2$ would leave less than $m^{-2}$ while requiring at least $1/(m+1)$. A fixed finite prefix and the enlargement of a fixed seed by the initial denominator only change LCMs by bounded factors. Work at a cleared scale $D$ with the seed denominator dividing $D^2$.

For residual $R$, set $M=\mathrm{lcm}(D,\text{earlier roots})$, $V=M^2R$, $x=M/\sqrt V$, $n-1<x<n$, $g=(M,n)$, $t=n/g$, $s=M/g$. The exact update is
$$
 M'=Mt=ns,\qquad U=V'=t^2V-s^2>0,\qquad (s,t)=1.
$$
In a window use zero-based indices $0,\ldots,13$, and write $c_i=[V_i]=[R_i]$. Call $i$ a change if $c_{i+1}\ne c_i$.

**Finite-window lemma.** There is no sequence of strict 14-windows, even from different entries, with $n_0\to\infty$, $\log V_i=o(\log n_i)$ for all 14 inputs, at most two classes and no three consecutive equal classes. Only the last no-triple restriction will require a longer time horizon to remove.

Pass to a subsequence fixing the partition of indices by equal classes, not their actual values. Let $L=\log n_0$. Since $n_{i+1}>n_i^{3/2}/2$ and $n_{i+1}\le M_{i+1}\le n_i^2\sqrt{V_i}$, all 14 heights are comparable to $L$ on the log scale. Extract simultaneous limits
$$
 r_i=\lim\log n_i/L=\lim\log M_i/L,\qquad
 a_i=\lim\log t_i/L=\lim\log s_i/L,\quad i\le12
$$
(with $r_{13}$ also defined). Indeed $s_i/t_i=M_i/n_i$, and $g_i^2 U_i/V_i=n_i^2-x_i^2<2n_i$ gives
$$
 r_0=1,\quad r_{i+1}=r_i+a_i,\quad r_i/2\le a_i\le r_i.             \tag{1}
$$
For $i\le12$ the class is nontrivial eventually. If $V_i=b^2$, then $0<n_i b-M_i<b$ is divisible by $g_i$, hence $g_i<b$, $s_i\ge n_i$ and $U_i\ge 2s_i+1$, impossible. We do not need to exclude a square at index 13.

## 2. Same-color directional exclusion

For $h<j\le12$ with $c_h=c_j$ and **outgoing change at j**,
$$
 \log\gcd(t_h,s_j)=o(L).                                            \tag{2}
$$
For two changing starts $i<j\le12$ of the same color define $\theta=\lim\log\gcd(s_i,s_j)/L$ (extract all these limits as well). Either $\theta=0$, or there are fixed coprime positive odd $k,l$ with
$$
                  \theta=a_i/k,\qquad a_j=l a_i/k.                 \tag{3}
$$

Here are details to justify localization for moving fields. For either comparison use the two endpoints $i,j$ in a single sample, put $u=(n+x)/(n-x)>1$, $X=u_i^2,Y=u_j$. Work in their common real quadratic field. Conjugation inverts both. We have
$$
 (u-1)^2/u=4s^2/U,\quad (u+1)^2/u=4t^2V/U,\quad
 (u^2-1)^2/u^2=16V(st)^2/U^2 .
$$
Use additive orders normalized by $v(p)=1$ and weight by local degree over absolute degree times $\log p$. The sum of absolute finite logs of $u$ is at most $\log U=o(L)$: at a nonunit the trace $2+4s^2/U$ has a pole of order $|v(u)|$. Also $\log u_i=2a_i L+o(L)$ by the first identity and $u_i>2n_i-1$.

If $J=\gcd(s_i t_i,s_j)$ has log of positive limiting fraction, then $\mathcal G$, the sum of the weighted positive common orders of $X-1,Y-1$, is at least $\log J-\log U_i-\tfrac12\log U_j$ by the identities (a positive order on the right implies a unit on the left). Choose bounded positive $a,b$ with $|a\log X-b\log Y|$ less than that positive fraction times $L$, using pigeonholing for the limiting ratio and passing to sufficiently large samples. For $T=X^a/Y^b$ its sum of positive logs is $\tfrac12|a\log X-b\log Y|+o(L)$ by simultaneous inversion. If $T\ne1$ the product formula applied to $T-1$ bounds $\mathcal G$ by that sum plus $\log 2$, a contradiction. Hence $u_i=\gamma^k,u_j=\gamma^l$ with coprime fixed positive exponents by Bézout. The quadratic conjugate of $\gamma$ is its reciprocal. Even $l$ would make $(u_j+1)^2/u_j=(\gamma^{l/2}+\gamma^{-l/2})^2$ a rational square, contrary to the change. Similarly $k$ is odd if $i$ changes.

For (2), take $i=h$. At any common positive order of $u_i+1,u_j-1$, the same order lower-bounds that of both $u_i^l+1$ and $u_j^k-1$, hence is at most $v(2)$. By the displayed identities the total common order is at least $\log\gcd(t_i,s_j)-\tfrac12\log(U_i U_j)$. This rules out any positive fraction. For (3), when $\theta>0$, the common positive order of $u_i-1,u_j-1$ is exactly that of $\gamma-1$ by Bézout at units. Its sum is $\log\gcd(s_i,s_j)+o(L)$ by the first identity. On the other hand the two real embeddings give mean log magnitude of $\gamma-1$ equal to $(\log\gamma)/2+\log(1-1/\gamma)$, and the finite pole cost is $o(L)$. The product formula gives (3). This uses ordinary finite-place bookkeeping only, not uniform subspaces in varying fields.

## 3. Charging many old layers at once

Write $H_j=\sum_{h<j,c_h=c_j} a_h$. At every change
$$
                          a_j+H_j\le r_j.                           \tag{4}
$$
Indeed $\prod_{h<j,c_h=c_j} t_h$ divides $M_j$ as a **product**, by the true LCM updates, and its overlap with $s_j$ is subpower by (2) summed over a fixed window. This holds even if many purchases were higher powers of a previously used prime.

For two changes of the same color at $i$ and $j=i+2$ with the other color between, there is a stronger charge:
$$
                  a_j+H_i+2a_i-\theta\le r_j.                      \tag{5}
$$
The divisor $s_i t_i\prod_{h<i,c_h=c_i}t_h$ need not itself divide $M_j$. But $s_i$ overlaps that earlier product only by $\exp(o(L))$ by (2) at $i$. Use their lcm inside $M_i$, then multiply by $t_i$ inside $M_{i+1}$. The overlap of that divisor with $s_j$ costs at most $\theta L+o(L)$ by (2) at $j$. Taking their lcm inside $M_j$ proves (5). This is the extra charge absent from an isolated two-time test.

## 4. Capacity contradiction

If $i-1$ changes, there are only two colors, so (4) there gives $a_{i-1}\le 1+H_i$ (in fact the opposite past mass before $i-1$ is $H_i$). By (1),
$$
                            H_i\ge r_i/3-1.                         \tag{6}
$$
If $i$ is not a change, $i-1$ and $i+1$ must change by no triples, for $1\le i\le11$. Then (4) at $i+1$ implies $H_i+a_i\le (r_i+a_i)/2$, so $H_i\le r_i/4$. This contradicts (6) whenever $r_i>12$. Thus **7 through 11 change**, since $(3/2)^7>12$. No assertion on 12 is needed.

For each $i=8,9$ take $j=i+2$. The intermediate change gives $a_{i+1}\le1+H_i+a_i$. Thus $r_j\le r_i+2a_i+H_i+1$. Combine with (5) and $a_j\ge r_j/2$:
$$
 H_i\le r_i-2a_i+2\theta+1\le2\theta+1,\qquad
 a_j\le r_i+\theta+1.                                              \tag{7}
$$
Since $r_i\ge(3/2)^8>25$, (6) forces $\theta>0$. Also $a_j\ge H_i+2a_i-\theta>2a_i-\theta$ by (5) and $r_j\le2a_j$. Substituting (3), $l>2k-1$ and odd $l$ imply $l\ge2k+1$. Consequently
$$
                 2a_i+\theta\le a_{i+2},\qquad
                 a_i\le(r_i+1)/2 .                                 \tag{8}
$$
Finally use (5) at $i=8,j=10$ and (8) at both starts:
$$
 H_i\le r_i+a_{i+1}-3a_i
      \le (3r_i+1-5a_i)/2\le r_i/4+1/2 .
$$
By (6) this requires $r_i\le18$, the promised contradiction.

## 5. Consequences and scope

By contradiction the finite-window lemma gives absolute $\eta>0,N$ such that in every such no-triple two-color window starting above $N$ at least one input lift exceeds its *own* root to power $\eta$. Otherwise take exponents $1/h$ and starting thresholds $h$ and obtain the excluded sequence. Section 6 gives explicit constants for this elementary result. The constants do not require a finite list of colors across windows.

For the headline implication use additionally [R13-X §1, §§4.1 and 5](../../round13/r13-X/report.md), first trigger (the moving equal-class triple, not the finite-menu trigger). Infinitely many windows containing triples yield infinitely many such starts, hence unboundedly late cuts with $V_j>n_j^{10^{-12}}$. The other case uses the finite-window lemma. Since $M_j>(n_j-1)\sqrt{V_j}$, one can take $\delta=\min(\eta,10^{-12})/2$ conditional only on the cited internal paper lemma, not on Vojta or ES. This consequence does **not** assert the expensive cut is in the same 14-window in the triple case. A single arbitrarily long light Pell prefix, with entry changing with depth, does not contradict it.

The proof permits long absences and does not force a two-color packet to appear. A three-color triangle is outside the argument, as are high-lift counterexamples. This is an exclusion in the subpower branch, not a decision of the square conjecture.

## 6. Quantitative version, without subsequence extraction

One may take **$\eta=10^{-21}$ and $N=\exp(10^{21})$** for the no-triple lemma, and therefore $\delta=5\cdot10^{-22}$ for the headline implication (no explicit global onset is claimed for the imported triple case). The size of $N$ is not a computational proposal.

Assume to the contrary all $V_i\le n_i^{10^{-21}}$ and $L=\log n_0\ge10^{21}$. Now all log sizes in the proof below are divided by $L$, except where indicated by an explicit division. Use $r_i=\log M_i/L$, $a_i=\log t_i/L$, $b_i=\log s_i/L$, $e=10^{-16}$ and $d=10^{-4}$. Since $n_i\le M_i$ and $M_{i+1}\le M_i^2$, $1\le r_0\le1+e$, $r_{13}<8200$. All lifts have normalized log at most $e$, $0\le b_i-a_i\le e$, and $r_{i+1}=r_i+a_i$ exactly. From $g_i^2<2n_i V_i$,
$$
 r_i/2-2e\le a_i\le r_i,\qquad r_i\ge(1.49)^i .
$$
The same square exclusion applies since $U_i\ge 2n_i$ in that case and $\log n_i/L\ge1$. Write $z_i=(\log u_i)/(2L)$. From $4s_i^2/U_i<u_i\le 4t_i^2 V_i/U_i$, $|z_i-a_i|\le2e$.

For $i<j\le12$ of the same color, when $\log J/L\ge d$ the power relation in §2 is exact. Indeed the two ordinary logs of $X,Y$ divided by $L$ are between $0.9$ and $40000$. Among the first $10^9+1$ multiples (including zero) of the smaller/larger ratio modulo 1, two lie in the same one of $10^9$ equal intervals. Their difference gives positive multipliers at most $10^9$ (the nearest integer cannot be zero), and discrepancy at most $40000/10^9$. Hence the product formula upper bound for a nonidentity, divided by $L$, is at most
$$
 40000/(2\cdot10^9)+3\cdot10^9 e+e < d-2e ,
$$
including both finite costs and the triangle constant. Thus (2) holds with normalized overlap **less than $d$**, by the same order-at-2 contradiction. If $\theta=\log\gcd(s_i,s_j)/L\ge d$ at two changes, then
$$
           z_j=l z_i/k,\qquad |\theta-z_i/k|\le 6e.
$$
Indeed the common positive order of $u_i-1,u_j-1$ differs from $\theta$ by at most $2e$ in normalized units (use $v(2s)-v(U)/2$ truncated below at zero). The finite poles of $\gamma-1$ cost at most $e$, and $\gamma=u_i^{1/k}>2$ since $k\le10^9$ from $u_i^{2a}=u_j^b$ with $b\le10^9$. Thus $|\log(1-1/\gamma)|/L\le e$. Both exponents are odd as before.

For clarity set $D=1/100$ here (an error allowance, unrelated to the initial scale). The right sides of (4),(5) may each be increased by $D$, since at most 27 directional overlaps are charged and $b_i\ge a_i$. With the same $H_i$, a preceding change gives $a_{i-1}\le 1+H_i+2D$ and $a_{i-1}\ge r_i/3-2e$, hence $H_i\ge r_i/3-1-3D$. A nonchange surrounded by changes gives $H_i\le r_i/4+2D$ by (4) at $i+1$. These are incompatible for $i=7,\ldots,11$ since $1.49^7>16$.

At $i=8,9$ use $a_{i+1}\le1+H_i+a_i+2D$ and (5) as before:
$$
 H_i\le2\theta+1+5D,\qquad a_j\le r_i+\theta+1+3D,\qquad
 a_j\ge H_i+2a_i-\theta-2D .
$$
Here $r_i>24$, hence $H_i>6$ and $\theta>d$. If $l\le2k-1$ then $z_j\le 2z_i-z_i/k$ would give $a_j\le2a_i-\theta+12e$, impossible. Thus $a_j\ge2a_i+\theta-12e$ and $a_i\le(r_i+1)/2+2D$. Finally (5) at 8 gives
$$
 H_8\le r_8+a_9-3a_8+D+12e\le r_8/4+1/2+4D .
$$
This contradicts $H_8\ge r_8/3-1-3D$. This proof does not take a limit in the class field or in a return distance.
