SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R71-O | Iterating actual first losses instead of extremizing families

Keep [R70](../../round70/r70-O/report.md): a hypothetical infinite unbounded fresh odd trajectory with rises at most three and $g_i^{3/2}\le D a_i$ for some fixed finite D. Use $d_i=P_i u_i$ for every late choice. We do **not** assume $D\le4.55$. For late k let
$$
 P=P_k,\quad Q=P_{k+1},\quad H=P^3,\quad
 r_k=Q/P^2,\qquad \rho_k=h(P,Q)/(PQ).
$$
Here $h(P,Q)\in[P,PQ]$ is the short reflected barrier of [R35 §2](../../round35/r35-O/report.md). Write t for the first loss of P or Q from $b_{k+2}$ onwards. Set
$$
 \lambda_k=g_t/P^2,\quad D_k^*=g_t^{3/2}/a_t,\qquad
 f(k)=\text{last prime-choice index strictly before }t .
$$

**Result.** The loss is at P, $\lambda_k$ is odd integral, $f(k)>k+1$, and for a fixed constant C,
$$
 \boxed{\frac{r_{f(k)}}{r_k}
 \le (1+C/P)\,\frac{2D_k^*}{9}\,
 \frac{\rho_k}{\lambda_k^{3/2}}\ \mu_k .} \tag{1}
$$
Here $\mu_k=1$ only in the case $u_{f(k)+1}=3,\ g_{f(k)+1}=3$; otherwise we may use $\mu_k=9/10$. All the choices from $f(k)+1$ through t are composite, with
$$ t-f(k)\ge k-O(\log\log(k+3)). $$
This controls **every** late input pair, not just a selection witnessing an extremal constant. In particular on the iterated indices $k_{j+1}=f(k_j)$ the geometric mean of the actual $D_{k_j}^*$ has lower limit at least $9/2$ (§4). This is an obstruction on a specified sparse set of times, not an increase of the known global threshold.

## 1. The product over ordinary time

By the [fresh recurrence](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT.md),
$$
 r_k=(1+\epsilon_k)\frac{a_k u_k^2}{a_{k+1}g_k u_{k+1}},
 \qquad -2/d_k\le\epsilon_k<0
$$
at late indices (write $s_i=g_i a_{i+1}/a_i<2$). The errors are absolutely summable. On multiplying over any $[j,n]$ the boundary factor is $a_j u_j/(a_{n+1}u_{n+1})$, and the other product is $\prod u_i/g_i$. By R70 (1), and the linear bound on all heights,
$$ \left|\sum_{i=j}^n\log r_i\right|\ll \log(n+2). \tag{2} $$
In particular $r_k\le(k+2)^{O(1)}$. At cut $k+2$ both primes are present and the height is below P. The short barrier forces t to exist, and all heights through its input are below $h(P,Q)$ (earlier heights are $O(k)$). Losing Q would require $g_t\ge Q^2>PQ$; losing P costs a multiple of $P^2$. Thus
$$
 \frac1D\le\frac{\lambda_k^{3/2}}{D_k^*}=\frac{a_t}H<\rho_k r_k\le r_k . \tag{3}
$$
The step at t uses P, with $t\gg H$ and $P_t>P$, hence $P\mid u_t$. In particular t is composite. As another consequence of (2)–(3), for $R>1/D$ the upper density of indices with $r_k\ge R$ is at most $\log D/\log(DR)$, by averaging the nonnegative $\log(Dr_k)$.

## 2. Locating the last prime

Set $h=h(P,Q)$ and let s begin the final continuous segment through t above $H/(2D)$. Thus $a_s\le H/(2D)+3$. Throughout this segment $a_i\le h\le H(k+2)^{O(1)}$. On every interval of steps $[x,y)$ there with all choices composite, the total net gain is at most $O(\log H)$, uniformly. Indeed every $g=1$ run has length $O(\log h)$ by subtraction in R70 (1), since each cofactor is at least three. Each $g>1$ step sends the height to less than two thirds of its input. Summing the additive rises from the intervening runs with geometric weights bounds $a_y$ by $(2/3)^b a_x+O(\log H)$ if there are b such contracting steps. No bound on their number is needed here. This excludes an entirely composite $[s,t)$ by (3).

Let $l=f(k)\ge s$. The last prime has $g_l=1$. On $[l,t)$ we have
$$ u_{i+1}\le D u_i^2 a_i/(g_i a_{i+1})\le (k+2)^{O(1)} u_i^2 $$
by (3) applied at i and the segment bounds. Since $u_l=1$ and $u_t\ge P$, $\log P\ll 2^{t-l}\log(k+2)$. Now $\log P=\Theta(2^k)$ gives the claimed length; in particular $l+2<t$ for large k.

## 3. The transferred bound

Write $A=a_l,\ B=a_{l+1},\ E=a_{l+2}$ and $v=u_{l+1}$. We have $r_l<A/(v B)$ and $a_t\le B+O(\log H)$ as well as $a_t\le E+O(\log H)$. The following estimates are relative to $h/a_t=\rho_k r_k D_k^*/\lambda_k^{3/2}$.

* If $v\ge5$, then $r_l<(1+O(\log H/H))h/(5a_t)$.
* If $v=3$ and $g_{l+1}\ge3$, then $E<2B/g_{l+1}$, so $r_l\le(1+O(\log H/H))\,2h/(3g_{l+1}a_t)$. This gives the leading $2/9$ or a strictly smaller constant for $g_{l+1}>3$.
* If $v=3$ and $g_{l+1}=1$, then $3\nmid b_{l+1}$ and hence $3\nmid b_l$. In this case $A\le2h/9+O(P)$. To see this, after the last loss of 3 from the denominator the height is below $2h/9$ since erasure requires $g\ge9$. If there was none after cut $k+2$, start at that cut of height below P. In either case a further gain exceeding $O(P)$ without 3 is impossible: cross a multiple of P equal to 7 modulo 15, chosen at least ten above the restart. By the two-rise trigger in R35 §4 the denominator contains 3 at the crossing. The preceding step lies after the restart and P persists. In the absence of a later erasure this contradicts $3\nmid b_l$. Thus $r_l\le(1+O(\log H/H))\,2h/(27a_t)+O(P/H)$.

All errors fit (1), since $h/a_t>1$. In particular no persistence assumption on 3 from a much earlier record is needed.

## 4. Repayment along descendants

For any sufficiently late seed $k_0$ put $k_{j+1}=f(k_j)$. These indices increase strictly. Multiplying (1), using $r_i\ge1/D$ and $\sum_j P_{k_j}^{-1}<\infty$, gives
$$
 \sum_{j<m}\log\frac{2D_{k_j}^*}{9}
 \ \ge\
 \sum_{j<m}\left(\frac32\log\lambda_{k_j}
      +\log\frac1{\rho_{k_j}}+\log\frac1{\mu_{k_j}}\right)-O_{k_0}(1). \tag{4}
$$
Thus, e.g., if a fraction $\alpha$ of the first m events have $\lambda>1$, the left average is at least $(3/2)\alpha\log3-O_{k_0}(1)/m$. A strict global cap below $9/2$ is impossible, recovering that threshold by an alternative route.

If along just this descendant chain $\sum_j\log^+(2D_{k_j}^*/9)<\infty$ (in particular for an eventual exact cap $9/2$), the negative parts are summable too. Eventually $\lambda=1,\ \mu=1$, the normalized CRT deficits $1-\rho$ are summable, and $D_k^*\to9/2$ on the chain. Also $r_{k_j}$ converges to a positive limit c: the positive increments of its log are summable by (1) and its log is bounded below. The surviving case of §3 has $r_l<A/(3B)$, $a_t\le E+O(\log H)$ and $E<2B/3$. Squeezing with $r_l\to c$, $h/H\to c$ and $a_t/H\to2/9$ forces
$$
 A/H\to c,\quad B/H\to1/3,\quad E/H\to2/9,\qquad c\ge1/3
$$
by the rise cap. This gives stability along each such chain rather than a claim of one universal limiting c.

**Uniform floor at the exact cap.** If $g_i^{3/2}\le (9/2)a_i$ eventually then, for every sufficiently late k,
$$
 \frac{h(P_k,P_{k+1})}{P_k^3}\ge \frac13-O(1/P_k).
$$
Indeed start the chain at k, keep the first $\rho_k$ in (1), and bound the remaining overhead product by $1+O(1/P_k)$ since $P_{i+1}>P_i^{1.8}$. Its limit c is at least $1/3$. This improves the direct $2/9$ barrier in (3) for **all** pairs of the consecutive dominant primes under that exact cap.

**Limit.** Summable positive excess is stronger than a limsup at the endpoint. The transfer inequality allows strict surplus at larger D and does not contradict asymptotic saturation. Bounded paths, unrestricted rises and unbounded cancellation ratios remain outside this result.
