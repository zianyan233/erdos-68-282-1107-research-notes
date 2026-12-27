SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R39-O | A single budget for all close prime powers

Assume an infinite original odd greedy trajectory, in the reduced fresh suffix, with unbounded reduced numerators and all subsequent rises at most three. **No upper bound on cancellations** other than the ordinary step laws is used. At any time let the reduced numerator be Y and the denominator b. Choose X larger than 30 and the absolute threshold in [(G8)](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/R2_GROWTH.md). Take any divisor $D\mid b$ supported on primes at least X. Call a pair $p<q$ of its prime divisors close if $q\le2p^{v_p(D)}$.

**Claim.** If D has a close pair, there exist a divisor E of D and a prime e of E such that

* every close pair in E contains e (using the exponents in E);
* for $M=D/E$,
$$
 (X-14) M^2/2^{\omega(M)}\le Y. \tag{1}
$$
For D already separated one may simply leave D unchanged, with no condition on Y. There is only **one** exceptional vertex and **one** budget over all scales. In particular for disjoint groups of primes dividing b, each group contained in some $[Z,2Z]$ with $Z\ge X$, set $r=\sum_i(k_i-1)$ for group sizes $k_i\ge1$. If $r\ge1$ then
$$ Y\ge(X-14)(X^2/2)^{r-1}. \tag{2} $$
Indeed among those primes E can keep at most one per group plus one exceptional prime overall. Take D squarefree on the union; every erased prime costs at least $X^2/2$. For example, at any fixed polynomial height $Y\le X^C$ the total excess over **arbitrarily many** disjoint such groups is bounded in terms of C.

## Proof

Use [the step laws](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT.md) and [the shifted obstruction](../../round35/r35-O/report.md) from the original odd problem. A close pair in the current denominator forces the current numerator to be at least the smaller base, by (G8): otherwise the larger base must strictly exceed twice the indicated power. This use of (G8) also works for a tracked divisor with smaller exponents.

Track D downwards, clipping the exponent of each prime to the minimum of its original exponent and all subsequent denominator exponents. Edges between close primes can only disappear. Once a vertex is isolated we freeze its exponent in the accounting copy, ignoring subsequent losses there. This creates no edge and all currently incident powers still divide the real denominator. An event is a step reducing at least one exponent at an incident vertex. While any edge exists there is a next event in finite time: without one the two ends persist, contradicting unboundedness by the shifted obstruction. The number of events is finite by strict descent of the tracked product. Stop at the event destroying the last edges.

Let y be the height just after the previous event (initially Y). Select a paying vertex p of current exponent h and one neighbor s. They persist through the input to the event, so this input a satisfies
$$ a<y+3ps. $$
Indeed in the next $3ps$ places choose a value 1 modulo 3 divisible by one prime with its successor divisible by the other. Neither value is accessible; to land two above the first from below it requires a rise by three between two multiples of three, contrary to adjacent coprimality. This argument includes intervening payments on untracked primes.

If p falls to $h'<h$, its actual exponent before the event was $u\ge h$ and the order of cancellation g at p is $2u-h'\ge h+1$, also at least $2(h-h')$. This follows because for a loss the choice must have order u too. Thus $g\ge p^{h+1}$, and $s\le2p^h$ in either ordering. After this event the height is below
$$
 (2/g)y+12.
$$
Since $g\ge X^2$, before the last event (i.e. just after the penultimate event or at the initial time) the starting height $y_*$ satisfies
$$ X\le y_*\le Y\,2^{\omega(M_0)}/M_0^2+13, \tag{3} $$
where $M_0$ is the total tracked product removed before the last event. The lower bound uses a remaining edge and (G8). For the upper bound sum the geometric series of the additive errors, and note that at a payment with at least one partial decrease the surplus prime factor pays the numerator 2. At all other events charge 2 to one fully removed prime; no prime can be fully removed twice. This is the [R38 accounting](../../round38/r38-O/report.md) with a different choice of pairs.

At the last event retain the old tracked exponent of one paying vertex e (call that exponent h), making all other scheduled decreases. This defines E, since every surviving edge now must contain e. Write w for the product removed at this last event **other than** the change on e. If $w=1$, (3) already proves (1). Otherwise $w\ge X$ and for a neighbor s of e before payment,
$$ e^{h+1} w^2\le g<a< y_*+3es\le y_*+6e^{h+1}. $$
Thus $y_*-13\ge(X-14)w^2$ since $e,w\ge X>30$. Apply (3) and $M=M_0 w$. The factor $2^{\omega(M)}$ only weakens the resulting inequality relative to $2^{\omega(M_0)}$. This proves (1), including simultaneous losses and repeated partial payments.

**Limit.** The argument does not imply that E itself is the denominator at some step; it is a divisor of the initial D. A sparse sequence of very large, well separated prime choices is not ruled out. Neither bounded trajectories nor unbounded rise sizes are covered.

[Trial](candidate.md) · [multiscale checks](../r39-redteam/audit_o.py)
