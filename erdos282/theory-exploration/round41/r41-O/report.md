SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R41-O | Cubic total excess before a crowded interval clears

On a reduced fresh suffix of a hypothetical infinite original odd greedy orbit, suppose the denominator contains k distinct primes in $[X,2X]$, $k\ge2$, X sufficiently large, at a numerator below X. Track them only to their **first complete disappearance**. A prime that reappears does not rejoin the list. Write
$$ E=\sum_i(a_{i+1}-a_i-3)_+ $$
from the starting point through the step leaving at most one tracked prime.

**Paper claim.** If such a step exists, $E\gg k^3$ with an absolute constant. No rise or cancellation cap is imposed. If at least two remain forever and the trajectory has unbounded numerators, then the infinite sum diverges. This complements the [R40 bound on the number of exceptional rises](../../round40/r40-O/report.md); the sum here weights their sizes. It does not bound E from above.

## 1. One stage of a shorter band

First use $[X,5X/4]$. Start a stage at height below X with m remaining primes, $m\ge2$, and stop at the input to the next erasure. All m primes divide every denominator through this input. Write B for the largest numerator during this stage including both ends. By the [step and valuation laws](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT.md), if p is erased, $p^2\mid g$, $g<a$ and $g a_{\rm out}<2a$ at its payment. Thus $B>X^2$. We prove
$$
 E_{\rm stage}\gg m^2,\qquad
 B\ge X^3/2\ \Longrightarrow\ E_{\rm stage}\gg X m^2. \tag{1}
$$
The stage sum includes just the steps **up to** the input, not the erasure step, which is a descent. Each rise v exceeding three crosses at most v integer levels, and $v\le3(v-3)$ since $v\ge5$ is odd.

### Pair barriers

For every pair $p<s$ among the m primes use the [short obstruction](../../round35/r35-O/report.md). Namely let x be the smaller reflected solution, congruent to 1 modulo 3, with x and $x+1$ divisible by p and s in either order; the two solutions in $[0,3ps)$ add to $3ps-1$. Use
$$ z=x\quad(x\le ps),\qquad z=3ps-2x-2\quad(x>ps). $$
Then $p\le z\le ps$. Indeed in the second case z is nonnegative by reflection (x is strictly below the midpoint), a multiple of one prime with $z+2$ a multiple of the other; z cannot be zero. In the first case z and $z+1$ are forbidden by reducedness; in the second z and $z+2$ are forbidden. The third landing point in $[z,z+2]$ is a multiple of 3 and can only be reached from below z with a rise at most three via a rise by three between multiples of 3, impossible by adjacent coprimality. This also holds after any translation by $3ps$.

If $B\ge2X^2$, all short levels are crossed, since $ps\le25X^2/16$. A fixed level z is assigned to at most eight pairs: each of $z,z+1,z+2$ has at most two prime divisors at least X in this range and z must supply one endpoint. Thus $\gg m^2$ distinct levels need exceptional rises. Counting first crossings gives (1)'s first bound here.

If $B\ge X^3/2$, for each pair also use $x+3psj$ for $1\le j\le\lfloor X/20\rfloor$. All these levels and their successors are below $X^3/2$ for large X. Multiplicity is at most four since each of the two consecutive integers has at most two such prime factors, and j is determined by the pair and level. This proves the stronger bound.

### Low peak: force many failed opportunities to introduce 3

Suppose $B<2X^2$. At erasure $g=p^2$: g is odd, divisible by $p^2$ and below $2X^2$. Output is less than four. Hence 3 cannot divide the input denominator: it would persist through that payment, making output 3 impossible, and output 2 on an infinite survivor would have to lead immediately to 3 with cancellation one, also impossible.

Take the last stretch strictly above $X^2/2$ through the payment input, **including the step entering the stretch** for counting rises. Strictly within the stretch, before payment, $g_i<8$ by $g_i a_{i+1}<2a_i$; no prime can disappear there. Thus no denominator from the first height in this stretch through the payment input contains 3.

For every remaining s take all levels
$$ 13X^2/20\le T\le17X^2/20,\qquad s\mid T,\qquad T\equiv7\bmod15 . $$
There are $\gg X$ per prime, and they are distinct across primes since $T<X^2$. Each is crossed from the last height at or below $X^2/2$ to the payment input. Take its first crossing on that portion. Either it is an exceptional rise, or as in [R40 §1](../../round40/r40-O/report.md) it must be $T-2\to T+1$. In the latter case it cannot itself be the entry step. The preceding step is present and, unless exceptional, has jump $v\in\{-1,1,3\}$ because its input is below T. Its cancellation is one even for $v=-1$, by the height bound for a change of one. Eliminating the intermediate denominator gives $v d_{\rm prev}^2\equiv3\bmod(T-2)$. As $5\mid T-2$, only $v=3$ works. Two successive rises by three send the denominator to a multiple of 3: modulo 3 the ratio of denominator to numerator evolves by $w\mapsto w(w+1)$ for these unit numerators, and two iterations send every residue to zero. This contradicts absence of 3 in the stretch.

Each exceptional rise therefore pays for at most its length in levels plus one level as a predecessor of $T-2\to T+1$. Since $v+1\le3(v-3)$ for $v\ge5$, this costs $\gg mX\gg m^2$. This completes (1). Omitting the entry step would invalidate this count.

## 2. Sum stages without assuming the size of subsequent jumps

When $B<X^3/2$, the erasure has output below X and cannot erase two primes at once, which would cost at least $X^4$. Restart with one fewer. Among the first $\lfloor k/2\rfloor$ stages either one is tall, and pays $\gg X k^2\gg k^3$ by itself, or there are that many disjoint stages costing $\gg k^2$ each. This uses only $k\ll X$.

For the full dyadic band split into four half-open pieces of width $X/4$, closing the last right endpoint. Each piece lies in a short band with its left endpoint as scale. For $k\ge5$ choose the largest group, which has size at least two and at least $k/4$; it too must have cleared by the stopping time. For $2\le k<5$ even one pair needs an exceptional rise before it breaks by the local (G8) argument of R40, enough after decreasing the absolute constant. With no clearing and an unbounded trajectory, a persistent pair forces crossings of infinitely many translated levels. This proves the claim.

**Limitation.** Neither many clustered primes nor small excess is guaranteed on an arbitrary trajectory. The claim requires infinite survival for the low-output contradiction and cannot be applied to every finite terminating path.

[Exploration](barriers.py) · [adversarial checks](../r41-redteam/audit_o.py)

## 3. The charges can be combined over all bands

At the same starting point select finitely many **disjoint sets of primes**, each group of size $k_j\ge2$ contained in its own interval $[X_j,2X_j]$ with $X_j$ sufficiently large and greater than the starting height. Intervals may overlap. If by the end each group has at most one never-erased prime, the total excess on this common segment satisfies
$$ E\gg\sum_j k_j^3 . \tag{2} $$
To justify summation, retain only the short subgroups chosen above for large groups. For groups of size two to four select a single pair $p<s\le2p$. If its peak through first erasure is at least ps use its short level. Otherwise s cannot be erased, and the low-peak forcing argument applies with scale p, peak below $2p^2$, and just the levels divisible by p. This gives explicit charges even for these small groups.

For each single charged crossing at level z, every contributing prime is a divisor of one of $z,z+1,z+2$ and is at least a fixed positive constant times $z^{1/3}$, by construction of short, translated and forcing levels. Thus there are only absolutely boundedly many such primes, hence groups, per level. Within a group the charged stages are disjoint in steps; multiplicity per level within a stage was bounded above. A given rise v can cross at most v such levels, and can serve as the immediate predecessor for only one further forcing level (the landing height plus two), with the same bounded multiplicity. Summation of all charges now gives (2). This counts **crossings at a given time**, not distinct integer levels over the entire trajectory.
