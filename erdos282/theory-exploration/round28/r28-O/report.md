SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R28-O | A half-logarithmic barrier for typical first crossings

On the reduced suffix of the **original odd greedy iteration**, take any finite segment of net numerator gain $G\to\infty$, starting at index $s$. Fix an integer $1\le J\le1\,002\,000$. Put $E=\sum (a_{i+1}-a_i-J)_+$ on that segment. Fix $0<\rho<1/2$, $9\le m\le(\log G)^\rho$ integral. Among the $G$ levels $a_s<X\le a_{\rm end}$, count failures of the following assertion:

> At the first crossing of $X$ from $s$, the last $m$ jumps, including the crossing, are equal, positive, and cancellation-free.

Writing $T=\log G$, the failure count is
$$
 \ll_{J,\rho} (m+210)(1+E)+G T^{o(1)}
 \left(T^{-1/32}+mT^{-1/2}+m^{3/2}T^{-3/4}+m^2T^{-1}\right).
$$
Thus with $m(1+E)=o(G)$ it is $o(G)$. This replaces the $1/3$ range in [R27](../../round27/r27-O/report.md), for the **entire same cap range**, not just rises 1 and 3. No assertion at the endpoint $1/2$ or of its optimality. The improvement comes from using repeated characters, not assuming independence, and from counting simultaneous failures of the sign tests.

## 1. Sieve interface and imported graph

Use the notation and proof of R27 §§1–2 with window $m+210$. Discard $O_J((m+210)(1+E))$ levels near the start or having a rise larger than $J$ in the window. Remaining input heads are between $X-J(m+210)$ and $X-1$, all steps in the window have $g=1$, and all jumps are odd. Discard also failures of the fixed terminal length 9 by R27 (cost covered by $GT^{-1/32+o(1)}$ and the preceding charge).

At a center $y=X-j$, a test lists rational numbers required to be nonsquares modulo a prime $q$. If those signs make the path impossible at $q\mid y$, the test has weight the density of the prescribed signs among primes: zero for an odd square relation and otherwise $2^{-\mathrm{rank}}$ for rational square-class rank. For a **specified** collection at distinct offsets with weight sum $s_0$, the number of compatible levels in the interval is $\le G T^{-s_0+o(1)}$. R27's proof extends from six to twenty centers: take even $k$ just above $2000\log\log G$, lower prime cutoff $\exp(T^\epsilon)$ for arbitrary fixed $\epsilon>0$, upper $G^{1/(4k)}$. All moduli, exceptional primes and offsets are $T^{O(1)}$ (variable expressions are linear in a bounded-window descent). By [Siegel–Walfisz](https://mathworld.wolfram.com/Siegel-WalfiszTheorem.html) with sufficiently large fixed exponent, reciprocal mass is $(1-\epsilon)s_0\log T+o(\log T)\le 30\log T$; distinct offsets are distinct residues even for identical signs. Bonferroni errors are at most $20^k G^{1/4}$ plus $G\sum_{j>k}(30\log T)^j/j!$. Take arbitrarily small fixed $\epsilon$.

Through a head $y$, successive jumps $U,V$ give $U n_{\rm prev}^2\equiv V\bmod y$. Thus a nonsquare product gives weight $1/2$. In a positive word with all pair products square, write the jumps as $e a^2$ with common squarefree $e$ and odd letters $1\le a\le999$. A triple $a,b,c$ passes if one of $b^4\pm4(a^2+b^2)bc$ is square. Failure gives weight at least $1/4$ before its last letter. The forbidden quadruple $(441,81,63,7)$ gives at least $1/8$ before its last letter. As in R27, a passing word avoiding that quadruple of length at least 86 has five equal consecutive letters: at most 27 nonconstant triples by the [upstream checker](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/verification/experiments/r2_jump_graph.py), and without a constant five at most 28 groups of at most two constant triples. These are inherited facts.

## 2. Last switch: finite bridge certificates

Measure weights in units of $1/256$ here. Suppose $a\ne b$ and letter $a$ is followed by at least nine copies of $b$. At the centers before copies 2 through 9 (indexed $r=1,\dots,8$), use R27 §4 with sign lists
$$
 -i(3i+4)\quad(1\le i<r),\quad
 r(r+4)b^2+4a^2,\quad -r(3rb^2+4a^2).
$$
Write $P$ for their total weight in these units. The last list has nine entries but the seventh fixed sign $-175$ is in the same class as the first $-7$. For an additional earlier letter we may **replace** a zero test at that center by reversing one row farther. For clarity, in a word ending at the tested jump, divide by $e$, start with denominator minus the final squared letter, and traverse previous jumps $v$ (squared letters) backwards. If the already traversed distance is $S$, a predecessor of $w$ solves
$$ Z(S-Z)=(S+v)w. $$
Keep rational branches, record every nonsquare discriminant, and require simultaneous negative signs once no rational branches remain. This is valid outside finitely many primes by reduction, including repeated roots. Never add two weights at the same center.

[Primary computation](bridge.py) and [separate integer traversal](../r28-redteam/cross.py) certify:

1. $P\ge64$ except for reduced ratios $11:3,109:21,29:15$, giving $62,62,63$. Only $4a^2+5b^2$ square needs enumeration since the first list otherwise suffices. For the three dips with preceding letter $u$, extending the first zero test on $u,a,b,b$ gives $\ge64$ in total except $(u,a,b)=(909,109,21)$. This triple fails, and every $(x,909,109)$ fails.
2. For a departure $a^5 b$ passing its final triple, take the five-row inverse weight at the head before $b$. Start each of the 919 scaled pairs with that weight and propagate the minimum along $(a,b)\to(b,c)$ for passing triples, including loops. This reaches 2,123 pairs. At a reached nonconstant pair ending at the last switch, let $D$ be this minimum. In 246 cases $D+P<128$; for **every** passing incoming triple $u,a,b$ in those cases (1,016 checks) a zero test on the second or third copy, extended back through $u$, makes $D+P$ at least 128. This uses the incoming triple even when the last switch is itself the departure. The original departure center precedes all shifted centers.

Consequently if the final constant run has length $<m$ and all jumps in the window are positive, there is total weight at least $1/2$ from a fixed local pattern (200 letters before the last switch and nine after). Indeed a nonsquare pair already suffices. Otherwise a failed triple at or before the switch, or two forbidden quadruples there, pays 64 units; add item 1. In the sole exception of item 1 the two consecutive failed triples themselves pay 128. If no triple fails and at most one forbidden quadruple occurs, split the preceding 200 letters at a cut inside that occurrence if present. A piece of length at least 100 avoids it, hence contains five equal letters. The word from there through the first new letter of the final run has a departure, so item 2 applies. There are $O_J(m)$ choices of offset times a constant number of patterns. This proves the $mT^{-1/2}$ term.

## 3. Counting sign losses as the last descent varies

Take the last descent $-d$ to $y$, followed by at least nine positive jumps. There are $O_J(m)$ choices each for $X-y$ and $d$. The bottom always gives weight $1/2$. Any bounded number of small $d$ values depending on $J$ can use this alone.

We use the following elementary counting fact. For fixed rational linear polynomials with distinct zeros, the product of two different ones has a specified nonzero square class for only $O(\log(2M))$ arguments $d\le M$ in a fixed sign range. Clear denominators. The gcd divides the fixed nonzero determinant, so the two separate square classes lie in finite lists. After signs and elimination, the resulting positive integer square roots satisfy $A x^2-B z^2=C\ne0$ for fixed positive integers $A,B$ and nonzero integer $C$. The values $t=\sqrt A x+\sqrt B z$ are $O(\sqrt M+1)$. For distinct ordered solutions $t_2>t_1$, $|C|(t_2/t_1-t_1/t_2)=2\sqrt{AB}|x_2z_1-x_1z_2|\ge2\sqrt{AB}$. Thus the ratios are uniformly separated from one. The same bound holds for simultaneous specified classes of the two forms. A single form costs $O(\sqrt M+1)$.

### 3a. First nine positive jumps equal

Let the common jump be $v$. At $y+rv$, $1\le r\le8$, use the preceding shifted lists with the last two entries now
$$
 A_r=v(r(r+4)v-4d),\qquad B_r=rv(4d-3rv).
$$
These follow by using $-d$ in place of the preceding positive jump in the inverse equation. For $d$ larger than a fixed multiple of $J$, all $A_r<0$, $B_r>0$. A successful test gives at least $2^{-r-1}$ for $r\le7$ and $2^{-8}$ for $r=8$ by the repeated sign. These lower bounds sum to **exactly $1/2$**.

An odd square relation must include $B_r$, the only positive entry. If it includes $A_r$ too, §3's two-form bound applies since $r(r+4)\ne3r$. Otherwise $B_r$ lies in a fixed finite set of classes. Two losses of this latter type at distinct $r$ again cost $O_J(\log(2m))$, since the zeros $3rv/4$ differ. Thus except for $O_J(\sqrt m)$ sizes, total weight including the bottom is at least 1; except for $O_J(\log(2m))$ sizes it is at least $3/4$ (lose at most the largest guaranteed increment); otherwise it is at least $1/2$.

### 3b. A change among the first nine positive jumps

In the localized case of §3c, inspect only the prefix through the first nine-equal run. If a positive pair in that prefix has nonsquare product, take its center and the bottom, giving 1. Otherwise consider the switch into the **first** nine-equal run after the bottom (localization below). Its shifted centers lie **strictly beyond** the second center $y+v$, where $v,w$ denote the first two positive jumps. At this second center the two demands are
$$ v^2\pm4(d-v)\sqrt{vw}. $$
They pay at least $1/4$ except for $O_J(\sqrt m)$ sizes. The shifted tests add at least $1/4$ by item 1 if they are not a dip or if a preceding positive letter repairs it. In the exception $(909,109,21)$ the failed triple contributes $1/4$ at the switch, distinct from $y+v$, in place of the shifts. These cases give total 1 or at least $3/4$ as required.

Only a dip with **one** positive jump before the switch remains. Here $v:w=a^2:b^2$ is one of the three dip ratios and the first shifted center $y+v+w$ had zero weight. At this center, after the two $w$ jumps in the local word $-d,v,w,w$, the inverse to $y$ has discriminants $w^2\pm4(v+w)w$. The minus is negative, the plus square. Demand nonsquareness of the minus and of
$$ (v+w)^2+4(d-v-w)Z,\qquad
 Z=(w\pm\sqrt{w^2+4(v+w)w})/2 .
$$
This gives an extra $1/8$ when successful. The slopes have opposite signs; the two zeros are distinct and neither equals $v-v^2/(4\sqrt{vw})$, the zero of the eventually positive second-center form. The three direct comparisons in the scripts are unchanged by common scaling. Thus by the same odd-relation and two-form argument, either loss costs $O_J(\sqrt m)$ and simultaneous losses $O_J(\log(2m))$. With the other shifts worth at least $62/256$, both successes give more than 1 including the bottom, one success gives more than $3/4$, and the bottom alone always suffices for the sparse double loss.

### 3c. Localization, essential for the count

There must be a nine-equal run after the descent by our fixed terminal exclusion. If it starts within the first 1,600 jumps after the bottom, its first switch (when present) is within bounded distance, as needed in §3b. If not, partition the first 1,600 jumps into sixteen blocks of 100. Each gives at least $1/32$ at an internal center: a failed pair, triple or quadruple suffices, else the first 86 have five equal letters and there must be a departure before the block ends, detected by the R27 inverse test. These centers are distinct from one another and the bottom by strict increase, so the combined weight is at least 1. No second growing offset or growing menu of positive words has been counted as constant.

Multiplying the size counts by the $O_J(m)$ bottom offsets and applying §1 proves the asserted bound; $\log(2m)$ is absorbed by $T^{o(1)}$. The [modular forward audit](../r28-redteam/audit_turn.py) tests the inverse signs independently on finite fields. The consequence of R27 for persistent small primes at the start of a terminal run now holds for the longer length. This is not a time-density result. Neither exceptional heights nor large excess nor bounded cycles have been eliminated.
