SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R66-O | A simultaneous price on step size and all pre-climb losses

Fix fresh numerator $a\ge2$, constants $0<\alpha<1$ and $A,M>0$. Put $T=\min(B,H)$, $Y=\exp((\log T)^\alpha)$, $Z=T^{1/(\log\log T)^2}$. For reduced starts $a/b$ with $b\le B$, outside $O_{a,\alpha,A,M}(B(\log T)^{-A})$ exceptions, the following holds whenever there is a run of H equal positive increments s starting at time i, **without any cap on s, earlier rises or earlier cancellations**:

There is one set of at least $M\log\log T$ distinct primes in $(Y,Z]$ such that for **every** such run, each prime p either divides s or satisfies $p^2\mid g_j$ at some $j<i$. In particular with $x_j$ denoting numerator and $g_j$ cancellation,
$$
 2\log s+\sum_{j<i}\log g_j\ \ge\ 2M(\log T)^\alpha\log\log T . \tag{1}
$$
One also has the geometric price
$$
 \log s+\sum_{j<i}\max(0,\log(x_j/x_{j+1}))
 \ \ge\ M(\log T)^\alpha\log\log T . \tag{2}
$$
For s fixed the right side of (2) can in fact take coefficient $2M-o(1)$ with this same prime count. Neither statement guarantees that an infinite trajectory must make such a run. The threshold on T may depend badly on all fixed constants.

## 1. A lower tail sieve on the actual prefix

Take the fixed first K steps, with K chosen below; if there is a qualifying run they exist for large T. For each possible K-word use f of [R65](../../round65/r65-O/report.md). Let $N(b)$ count its distinct zero primes in $(Y,Z]$. Then for fixed K
$$
 \sum_{b\le B} 2^{-N(b)}
 \ \le B\exp(-\mu/2)+O(B(\log T)^{-A-M-2}+T^{o(1)}),
 \qquad
 \mu=(\kappa(1-\alpha)+o(1))\log\log T ,
$$
where $\kappa\ge K+1$ is the number of irreducible factors. Indeed, independently mark each prime with probability $1/2$. The left side is the expected number of b avoiding all marked zeros. Apply the even inclusion-exclusion bound of R65, then average: each k-fold term gets the factor $2^{-k}$. The rounding bound is unchanged, and the main term is the product of $1-\nu(p)/(2p)$ up to the adjacent truncation error with mean $\mu/2$. Take the even order constant sufficiently large as in R65. This argument does not assert independence of divisibility events over the integers b.

Choose $(K+1)(1-\alpha)/2>A+M\log 2+2$. Markov's inequality applied to $2^{-N(b)}$ bounds $N(b)<M\log\log T$ by the claimed exception count, even after summing over all finitely many K-words. Thus for the actual initial word all these primes divide the actual $b_K$; the set is selected **once**, not anew at each run.

## 2. Spend or avoid

If $p\nmid s$ and no intervening cancellation is divisible by $p^2$, the prime stays in the denominator by the [exact valuation law](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT.md): disappearance requires order at least two in g, not just $g\ge p^2$. The run itself has unit cancellations. Among the remaining $H-K+1$ or more consecutive run heights after both i and K is a multiple of p. Reducedness forbids this. This works even when $i<K$: in that case every prime must divide s, impossible for large T since $s<x_i<2^K a$.

Let R be the product of the selected primes and $R_0$ the product of those not dividing s. Then $R^2\mid s^2\prod_{j<i}g_j$, proving (1). Assign every prime of $R_0$ to one paying step, allowing many at a step, and let $D_j$ be the product assigned there. For $D_j>1$,
$$ x_j/x_{j+1}>g_j/2\ge D_j^2/2 . $$
The sum of positive log drops is therefore at least $(2-\log 2/\log Y)\log R_0$. Since $R/R_0\mid s$, this proves (2) and the fixed-s improvement. Also $x_i>s$ and each positive rise factor is below two. Hence $i\log2\ge M(\log T)^\alpha\log\log T-\log a$, a delay bound even with unrestricted s.

## 3. An attempted stronger step count fails locally

[One-step check](pay.py). For any odd squarefree D greater than one choose odd $x>D^2$ coprime to D and sufficiently large odd m coprime to D. Set $d=Dm,\ b=xd-2D^2$. This is reduced since x is odd and coprime to D, and the smallest eligible odd choice is d because $0<2D^2<2x$. The cancellation is exactly $D^2$ (both b and d are odd multiples of D), giving $2/[m(xm-2D)]$ in reduced form. Every prime of D disappears simultaneously. Consequently no step count proportional to the number of distinct primes follows merely by assigning one payment per prime. This example does not show such a state is reachable from any given small a.
