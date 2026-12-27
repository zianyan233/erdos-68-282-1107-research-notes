SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R42-O | Excess from persistent primes without a clustering hypothesis

Work on a finite segment of the reduced fresh suffix of the original odd greedy algorithm with positive net numerator gain G tending to infinity. Write
$$ E=\sum_i(a_{i+1}-a_i-3)_+,\qquad \delta=(1+E)/G . $$
A persistent prime here divides the reduced denominator at every state in the segment. No upper bound is assumed on rises or cancellations. The following paper bounds use the sign sieve of [R27](../../round27/r27-O/report.md) and [R28](../../round28/r28-O/report.md); the new point is to apply it **on each of many rare classes**, not to subtract its global error from a sparse lower bound.

Fix $0<\rho<1/2$. For any persistent primes $3<p<s$ with $G/(ps)\to\infty$, we have
$$
 \boxed{\quad E\gg_\rho \frac{G}{ps}\min\{s,\big(\log(G/(ps))\big)^\rho\} .\quad} \tag{1}
$$
In particular there is no restriction on $s/p$. For **any set** of persistent primes $3<p\le G^{1/4}$ let $W=\sum 1/p$, $V=\sum_{p<s}1/(ps)$ on that set, and $M=\lfloor(\log G)^\rho\rfloor$. For $9\le m\le M$ and a set consisting of $p>m$,
$$ \delta\gg_\rho \frac{m V}{(1+mW)^2}. \tag{2} $$
Allowing all p above 3, along segments where $\delta\to0$ necessarily
$$ W\ll_\rho \delta+1/M,\qquad V\ll_\rho \delta(\delta+1/M). \tag{3} $$
These are finite-climb costs, not a guarantee the needed primes persist or that $\delta$ tends to zero. Compare the distinct [R41 cost through first erasures](../../round41/r41-O/report.md).

## 1. Localizing the exceptional set on an arithmetic progression

Let m be an integer at least nine, and H the length in **number of levels** of one arithmetic progression of levels X lying between the starting numerator (excluded) and ending numerator (included). Assume its difference has at most three distinct prime factors and $m\le(\log H)^{\rho'}$ for some fixed $\rho'<1/2$. There exists a set of at most $O(m(1+E))$ levels **on the whole climb**, independent of the progression, such that apart from this set only $o(H)$ levels of the progression can fail to have m equal final positive jumps at the first crossing. Uniformity holds in the offset, the prime factors of the difference and the climb.

First remove the initial $10(m+2)$ levels, and charge each jump $D>3$ from a to the levels $(a,a+D+3(m+2)]$. This is the common set of size $O(m(1+E))$. Every remaining level has at least m available jumps ending with its first crossing and none of those jumps exceeds three: otherwise charge the **last** exceptional rise, or the initial levels if the segment has too few jumps. The last m input heights lie in $[X-3m,X)$ by the gain cap and first crossing. Thus $g_i a_{i+1}<2a_i$ implies $g_i=1$ there by oddness; the jumps are odd by the [step laws](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT.md).

We give the details for cap three to avoid dependence on the large-alphabet graph in R28. At center y with preceding and outgoing jumps U,V, eliminating the old denominator gives $U d_{\rm prev}^2\equiv V\bmod y$. If UV is not a rational square, the center cannot be divisible by any good prime at which UV is a nonsquare. It gives sieve weight $1/2$. In general a list of nonzero rationals whose simultaneous nonsquareness would forbid the local configuration has weight $2^{-r}$ if the list has square-class rank r and no odd square relation; otherwise zero. We sum weights only at distinct center offsets.

**Progression version of the R27 §1 sieve.** For any fixed number up to ten of such centers and bounded list lengths as below, total weight w, the count for that pattern is at most
$$ H(\log H)^{-w+o(1)} . \tag{4} $$
In R27's Bonferroni proof replace interval length by H, with $k$ even just above $2000\log\log H$ and sieving primes between $\exp((\log H)^\epsilon)$ and $H^{1/(4k)}$ for arbitrarily small fixed $\epsilon>0$. Drop the at most three prime divisors of the step, at negligible reciprocal cost. Every remaining prime sees the same number of forbidden residues in the progression **index**, since the step is a unit and distinct offsets differ by $O(m)$, less than the prime. For each squarefree product the count per tuple of residues is $H/d+O(1)$ by CRT regardless of the size of the original step. The sign-density estimate of R27 §1 using Siegel–Walfisz applies with H: all test conductors and excluded primes arise from boundedly many rationals of numerator and denominator $(\log H)^{O(1)}$. The reciprocal sum of forbidden counts is $(1-\epsilon)w\log\log H+o(\log\log H)$, at most $20\log\log H$. The truncated-product tail is bounded by $H\sum_{j>k}(20\log\log H)^j/j!$, the CRT errors by $O(10^k H^{1/4})$. Taking $\epsilon$ arbitrarily small gives (4). This argument uses the analytic sieve input of R27, not an inference from the interval frequency alone.

## 2. Why just the last m jumps suffice

If all jumps are positive but change, some adjacent pair has product 3, at one of $O(m)$ possible offsets. Otherwise consider the last negative jump $-d$ to $y=X-j$, followed by positive jumps starting with v. Then $d<j\le3m$. The bottom y gives weight $1/2$ via $-dv$. Bounded d (say $d\le1000$) thus cost $O(m)$ patterns. If d is larger there are at least nine positive jumps after it. Any change in the first nine yields a second, distinct weight $1/2$ at an offset determined by j and that bounded word.

When the first nine are equal, use the eight additional tests from [R28 §3a](../../round28/r28-O/report.md). At $y+rv$, $1\le r\le8$, the list is
$$ -i(3i+4)\ (1\le i<r),\qquad
 A_r=v(r(r+4)v-4d),\qquad B_r=rv(4d-3rv). $$
Indeed at a prime dividing that center the denominator must be $-v$ before the next rise. Reverse the constant rises: after i reversed rows the two surviving possibilities are $-v,iv$, since reversing the positive branch on the next row would require the discriminant $-i(3i+4)v^2$ to be square. Reversing the descent from $-v,rv$ then requires one of $A_r,B_r$ square. Exclude primes of singular rows as in R28; for these d all required nonzero offsets are $O(m)$.

Only $B_r$ is positive. If a test is not lost to an odd square relation it gives at least $2^{-r-1}$ for $r\le7$ and $2^{-8}$ for $r=8$, since $-175$ repeats the class of $-7$. These increments sum to $1/2$. A loss requires either $B_r$ or $A_r B_r$ in one of finitely many fixed square classes. The latter occurs for $O(\log(2m))$ values since the two linear forms have distinct zeros; the former for $O(\sqrt m)$ values, and at two distinct r simultaneously for $O(\log(2m))$ values. For the two-form bound use [R28 §3](../../round28/r28-O/report.md): their gcd divides a fixed determinant after clearing denominators, so the square classes separate into finite lists, and the resulting nonzero fixed difference $a x^2-b y^2=c$ has geometrically spaced positive solutions in $\sqrt a x+\sqrt b y$. Thus the total weight including the bottom is at least 1 except for $O(\sqrt m)$ choices of d, at least $3/4$ except for $O(\log(2m))$ choices, and always at least $1/2$.

With $T=\log H$, summing (4) over offsets and sizes costs at most
$$ H T^{o(1)}(m\log(2m)T^{-1/2}+m^{3/2}T^{-3/4}+m^2T^{-1})=o(H). $$
This proves the progression assertion. In particular we have not charged the global excess error separately to each CRT class.

## 3. A single persistent prime and a pair

If $3<p\le m$ persists, m equal final jumps by 1 or 3 would meet a multiple of p in the m input heights. Using §1 with step one gives $\delta\gg1/m$. Taking $m=\max(9,p)$ gives $\delta\gg1/p$ whenever that m is admitted.

For (1) put $H_0=G/(3ps)$ and $m=\lfloor(\log H_0)^\rho\rfloor$. If $p\le m$ the single-prime bound suffices since $E\gg G/p$. For $p,s>m$, take $X=0\bmod3$, $X=j\bmod p$, $X=k\bmod s$ where $1\le j,k\le m-3$ with $j=1\bmod3$, $k=2\bmod3$. These give $\gg m^2$ **disjoint** classes for the pair. A unit rise run hits both forbidden inputs. A 3-run cannot land at X itself by coprimality. Landing at $X+1$ or $X+2$ forces one of $X-j,X-k$ to be an input among the final m steps. Apply §1 on each class of size $H_0+O(1)$, with $\rho<\rho'<1/2$. All but $o(H_0)$ per class must be in the common exceptional set. Hence $m(1+E)\gg m^2 H_0$ as required.

**Small-prime saturation:** for $s<m$ one can only infer $E\gg G/p$ by this argument. This is why (1) caps the logarithmic multiplier at s. No optimality of the cap is claimed.

## 4. A simultaneous bound

For (2) impose the same assignments on **ordered** pairs of distinct primes. Let $Z(X)$ count satisfied ordered pairs, including the condition modulo 3. The total of Z on the climb is $\asymp G m^2 V$ by CRT. By §1 all but $o(Gm^2V)$ of this mass lies on the common exceptional levels (here $H_0\gg G^{1/2}$). The assertion is trivial if there are no pairs.

The second moment is $O(G m^2 V(1+mW)^2)$. Indeed given any one pair's assignments, a second ordered pair can be identical, share one vertex in the same role, or use two new vertices. Opposite roles on a common prime are incompatible because the two offset sets are disjoint modulo it. New vertices cost at most $O(m/p)$ each after summing over their assignments. This frequency bound is valid in counts: for any tuple of up to four primes, the modulus including 3 is at most $3G$, so the CRT endpoint error is bounded by a constant times the main term. Cauchy's inequality gives at least $\gg Gm^2 V/(1+mW)^2$ exceptional levels, proving (2).

If $W\ge1/36$ then $\delta$ is bounded below: either some $p\le144$ is present, or a subset has reciprocal sum between $1/36$ and $1/36+1/144$; apply (2) with $m=9$ and $2V=W^2-\sum p^{-2}$ on that subset. Thus along $\delta\to0$ we may assume $W<1/36$. If $W\ge1/M$, choose $m=\lfloor1/(2W)\rfloor$, so every p exceeds m. Either the largest reciprocal exceeds $W/2$, in which case the single-prime bound applies at $p<2M$ (use $\rho'>\rho$), or $V\ge W^2/4$. In both cases $\delta\gg W$. If $W<1/M$, apply (2) with $m=M$ directly. This proves (3).

[Residue triggers](phases.py) · [moment test](union.py) · [audit](../r42-redteam/report.md)
