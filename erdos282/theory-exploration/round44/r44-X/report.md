SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R44-X | The split part of the last root versus the height of termination

This is an all-height necessary condition for a finite word of the **original square greedy problem**. It gives a lower bound for the last root N even without restricting the cancellation product of [R40](../../round40/r40-X/report.md). It does not rule out arbitrarily late termination.

For an integer t let $s(t)$ denote its part supported on primes $1\bmod4$ and write $b(t)=t/s(t)$ (including 2). Given reduced input $a/q$ and a finite word $n_1,\ldots,n_m=N$, define
$$
 W=\prod_{i<m}n_i,\quad L=\operatorname{lcm}(n_1,\ldots,n_m),\quad
 \kappa=N^2/W,\quad A=b(L)/b(N),\quad h_2=v_2(L).
$$
The following factors use **only q**, except for the displayed power of 2:
$$
 Q_s=\prod_{p\equiv1\ (4),\ p^f\parallel q}p^{\lceil f/2\rceil},\qquad
 Q_0=2^{v_2(q)}
 \prod_{\substack{p^f\parallel q,\ p\equiv1\ (4)\\f>0\ {\rm even}}}p^{f/2}
 \prod_{\substack{p^f\parallel q,\ p\equiv3\ (4)\\f>0\ {\rm even}}}p^{f},
\quad
 T_2=\begin{cases}2^{\max(0,2h_2-1)}&q\text{ odd},\\1&q\text{ even}.\end{cases}
$$

**Paper results.** For every such terminal word,
$$
 Q_s\mid s(L),\qquad
 \boxed{\quad \kappa\,s(L)^2 A^3 T_2\le Q_0\,s(N)^3 .\quad} \tag{1}
$$
In particular for odd squarefree q no $Q_0$ loss occurs. A prime $p\equiv3\bmod4$ whose maximum order exceeds its order in N by j imposes the factor $p^{3j}$, even if it was supplied again earlier. At 2 the extra factor $T_2$ can apply **even if N itself realizes the maximum order**.

Let $u\to0$ with $u\ge(\log\log q)^4/\log q$, $H=\log(1/u)$, $\lambda=\log 2/\log(3/2)$. On the two original windows, apart from at most
$$
 \varphi(q)\exp\left[-\left(\frac{1}{4\log(3/2)}-o(1)\right)H^2\right] \tag{2}
$$
reduced inputs, any finite termination satisfies
$$
 Q_0\, s(N)^3 > \kappa\, Q_s^2 q^{2u} A^3 T_2 . \tag{3}
$$
For starts in the original subwindow $0<a/q<1/16$ or its translate by one, the explicit height consequence on this same good set is
$$
 \boxed{\quad s(N)^3(\log N)^\lambda
 \gg Q_0^{-1}Q_s^2 q^{2u} A^3 T_2 .\quad} \tag{4}
$$
For example take **prime** $q\equiv3\bmod4$. If $q\nmid N$, then $q\mid A$. For these starts either N has a prime factor $1\bmod4$ or $\log N\gg q^{(3+2u)/\lambda}$, in the case $q\nmid N$. More quantitatively if $s(N)\le q^\delta$ with fixed $\delta<1$, one needs $\log N\gg q^{(3-3\delta+2u)/\lambda}$. For prime $q\equiv1\bmod4$ we instead have $Q_s=q$, hence $\log N\gg q^{(2-3\delta+2u)/\lambda}$ when $s(N)\le q^\delta$, $\delta<2/3$. The versions without $q^{2u}$ hold deterministically on the subwindow. These are conditional lower bounds, **not** a growth law for all terminal words.

## 1. The local arithmetic and its dyadic refinement

Write $h=v_p(L)>0$, $f=v_p(q)$, $c_j=\#\{i:v_p(n_i)=j\}$. Since $q\mid L^2$, we have $f\le2h$ and $Q_s\mid s(L)$. In the identity $L^2 a/q=\sum (L/n_i)^2$, if $f<2h$ the maximum must occur at least twice. It must occur at least three times for $p\equiv3\bmod4$ since two unit squares cannot sum to zero modulo p. If $f=2h$, even one maximum suffices for the lower bound, compensated by $p^h$ in $Q_0$ for split primes, $p^{2h}$ for inert primes.

At 2 if $2h-f\ge2$ we have $c_h\equiv0\bmod4$. If $2h-f\ge3$ we have
$$ c_h+4c_{h-1}\equiv0\bmod8 $$
because odd squares are 1 modulo 8. Thus in the latter case either $c_h\ge8$ or $c_h=4$ with at least one order $h-1$. The total order of the product is then at least $5h-1$. For odd q and $h=1$ it is at least four, also $5h-1$. For even q, adding f to the total order gives at least $3h$: for $f=2h$ use one maximum, for $f=2h-1$ use two, and below that use at least four.

Consequently the following stronger divisibility holds:
$$
 s(L)^2 b(L)^3 T_2\mid Q_0 WN . \tag{5}
$$
Insert $WN=N^3/\kappa$ to obtain (1). The argument uses the whole finite sum, not the usability of an intermediate rational state as in [R22](../../round22/r22-X/report.md). In particular a common maximum in several prefixes is not charged repeatedly.

## 2. Lower bound for the extra split part

Use [R40 §§2–4](../../round40/r40-X/report.md) with the primes **1** rather than 3 modulo 4, excluding primes dividing q. The reciprocal sum for split primes through z is $\tfrac12\log\log z+O(1)$: in the two Euler products used there add instead of subtracting their logarithms and remove the single prime 2. The upper bound $O(\log z)$ for the log-weighted reciprocal sum is unchanged. Dropping divisors of q above $q^u$ costs $O(q^{-u}\log q)$.

For clarity, that proof uses the integer sieve on $[T,2T)$ to bound the proportion avoiding all these primes above $q^u$ by $O(\sqrt{u\log q/\log T})$. Neither the weights nor their endpoint errors depend on the sign of the character class. The variable entrance list and clipping bounds in R40 §3 are prime-independent. Starting with full cylinder weights of total $O(1)$, each additional list position $i+1$ restricted to avoidance costs at most a factor $C_0(3/2)^{-i/2}$ by R40 §4. Multiplication for $r=H/\log(3/2)+O(1)$ positions and the same endpoint errors give (2). Thus except on (2) a prime $p>q^u$, $p\equiv1\bmod4$, $p\nmid q$, divides an early chosen root. In any finite continuation $pQ_s\mid s(L)$, proving (3). It is **not** necessary to know whether this prime divides N; it must have a second occurrence but not necessarily at the end.

## 3. Eliminating the length on a concrete subwindow

Remove the first root 1 if present, which changes neither W nor L nor N on this subwindow. Relabel the remaining roots starting at 1. The first root is at least five and all subsequent roots are ordinary by [R38 §1](../../round38/r38-X/report.md). Hence
$$
 \kappa=n_1^2\prod_{i<m}(n_{i+1}^2/n_i^3),\qquad
 n_i^3/n_{i+1}^2 < n_i^3\Delta_{n_i}
 = 2+O(1/n_i),\qquad \Delta_n=(n-1)^{-2}-n^{-2}.
$$
As $n_{i+1}>n_i^{3/2}/2$, $\log(n_i/4)\ge(3/2)^{i-1}\log(5/4)$, so $\sum_i 1/n_i$ is bounded uniformly. Therefore $\kappa\gg n_1^2\,2^{-(m-1)}\gg(\log N)^{-\lambda}$. This proves (4) and the no-exception version from (1). The unrestricted windows in (3) do **not** assume this bound for a long initial run of consecutive roots.

**Escape.** The proof permits a large split component of the last root. Even with a small split component it permits enough near-minimal growth steps, hence an enormous finite height. Neither option has been excluded. We make no inference that the exceptional set in (2) contains all terminations.

[Exploratory triples](budget.py) · [red team](../r44-redteam/report.md)
