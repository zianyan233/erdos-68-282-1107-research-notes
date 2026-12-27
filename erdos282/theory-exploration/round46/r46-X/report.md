SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R46-X | The scale of actual denominator drops, and what a terminal tail must repay

**Paper deductions for the original square greedy problem**, with [R37](../../round37/r37-X/report.md) through [R39](../../round39/r39-X/report.md), [R42](../../round42/r42-X/lift.md) and [R45](../../round45/r45-X/report.md) as inputs. Use the reduced denominator-q grid on $[0,\pi^2/6-1)\cup[1,\pi^2/6)$, q tending to infinity through arbitrary integers. Fix $C\ge1$. Stop after all selected roots $n_i\le q^C$, indexing them by $1\le i\le m$. The cut is alive with probability tending to one by R38.

Write $b_i$ for the reduced denominator **after** i subtractions, $b_0=q$. As in [R22](../../round22/r22-X/report.md), define
$$
 k_i=\operatorname{lcm}(b_{i-1},n_i^2)/b_i,\quad
 M_i=\operatorname{lcm}(q,n_1^2,\ldots,n_i^2),\quad
 D_i=M_i/b_i.
$$
All three are integers. Do not confuse $k_i$ with the gross cancellation $b_{i-1}n_i^2/b_i$, which includes the common divisor even without any loss from the one-step lcm.

Put $\ell=\log\log q$ and take r from [R45](../../round45/r45-X/report.md), so $r\sim\ell/\log(3/2)$. Then:

1. **Sum of true log drops.** On the reduced grid,
$$
 \boxed{\displaystyle\sum_{i\le m}\log k_i =
 \sum_{\substack{p\ {\rm prime}\\p^3\nmid q}}\log(p)\big(1-e^{-r/p^2}\big)
 +o_{\Pr}(\sqrt r).} \tag{1}
$$
In particular if q is cube-free, the left side divided by $\sqrt r$ converges in probability to $\sqrt\pi$. The correction for other denominators is substantive: high initial prime powers can suppress the main term.
2. **Loss still visible at the cut.** One has
$$
 \boxed{\log D_m=O_{\Pr}(\log r),\qquad
 \Pr(\exists p>r:\ p\mid D_m)=o(1).} \tag{2}
$$
In fact the prime bound holds for the product of the $k_i$. Tightness means that for every fixed exceptional fraction one can use a fixed multiple of $\log r$ outside that fraction for large q. It is not a uniform deterministic bound. In the cube-free case almost all log loss in (1) is no longer visible in the cumulative lcm deficit.
3. **Any-height consequence.** If the word ever terminates and L is the lcm of the later roots, then $b_m\mid L^2$. In particular the exact ratio
$$
 \frac{\operatorname{lcm}(\prod_{p^e\parallel q}p^{\lceil e/2\rceil},n_1,\ldots,n_m)}
 {\gcd\big(\operatorname{lcm}(\prod_{p^e\parallel q}p^{\lceil e/2\rceil},n_1,\ldots,n_m),L\big)}
$$
divides $D_m$ by taking orders prime by prime. Thus on the typical grid **every prime above r in the entire prefix lcm must be supplied again at least to the required order**; the product of missed powers at smaller primes is at most $r^{O_{\Pr}(1)}$. This is an absolute-count assertion on all inputs, not a proportion conditioned on termination. It sharpens recovery for the lcm; it does not turn an lcm into the product of the roots.

## Proof map

A tie at exponent $2e$ is necessary to lose anything. For $p\asymp\sqrt r$, order-one hits act on a leading residue by independent inverse-square increments in the comparison law, until a root divisible by $p^2$ supersedes them. The mean number of zero landings before this stopping time is $1-\exp(-r/p^2)+O(1/p)$ when the starting denominator order is at most two. [Local calculation](local.md) proves the mean, second-moment bound, the control of higher ties, and the difference between cumulative and final deficit.

[Transfer proof](transfer.md) passes this law from the real initial intervals to the actual reduced grid with its numerator. It controls earlier roots, the gap after the r-th root, and the k fixed sparse choices needed past the first crossing. This last step uses R39 to get a subpower bound for possible common primes and adjusts the R42 tolerance to that scale. The model is not continued indefinitely. For (2), at a prime the deficit after a step is at most the previous deficit plus the new loss: compare $\max(v_p(M_{i-1}),2v_p(n_i))$ with the same maximum formed using $b_{i-1}$. A later root reaching the earlier maximum removes the old component. This explains why the endpoint estimate does not need to sum all previous drops.

For the constant in (1), use the ordinary prime number theorem $\sum_{p\le x}\log p\sim x$ (the fixed-modulus case of the analytic input used in [R27 §1](../../round27/r27-O/report.md)). On each compact positive interval in $p/\sqrt r$, summation gives the integral of $1-e^{-1/t^2}$ there after division by $\sqrt r$. The tails are $O(a+1/b)$ on omitting $t<a$ and $t>b$, by the elementary prime bound. Integration by parts gives $\int_0^\infty(1-e^{-1/t^2})\,dt=2\int_0^\infty e^{-s^2}\,ds=\sqrt\pi$.

**Unresolved.** A finite continuation could resupply the entire lcm, including by very late large roots. There is no upper bound on the available late roots, and no inference of rational nontermination from (1) or (2) alone.

[Exploration](drop.py) · [internal review](../r46-redteam/report.md)
