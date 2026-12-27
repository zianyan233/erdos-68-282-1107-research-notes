SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R49-O | Charge prime factors introduced during the climb

Work on any finite segment of the fresh reduced suffix in the [original odd greedy rule](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT.md). Write $a_i/b_i$ for the state, $d_i$ for the choice, $g_i$ for cancellation. Let $E=\sum_i(a_{i+1}-a_i-3)_+$. We count a level as charged if a rise greater than three crosses it upwards (input excluded, output included). Let H count distinct charged levels. Since such rises are odd and at least five, $H\le3E$.

## 1. A dynamic bound

Suppose the entire segment has heights in $[m,M]$ with $m\ge 20$, $M/m<9/2$, and the **last** denominator is not divisible by 3. Let B be the last height, possibly below a previous peak. No prime can disappear on the segment, since $g_i<2M/m<9$ but erasure costs at least a prime square. In particular 3 is absent throughout. Every prime divisor of a choice is present in the next denominator: new divisors enter, old ones persist. For each prime p in the final denominator put
$$
 D_p=B-\min_{i:p\mid b_i}a_i .
$$
This uses the **lowest** height after entry, so drops and revisits are allowed. Retain $p\le D_p/1000$. Assign the weight
$$
 w_p=\begin{cases}1/p,&p\le\sqrt{D_p},\\
 \log p/(p\log M),&p>\sqrt{D_p}.\end{cases}
$$
Then with an absolute implicit constant,
$$
 \boxed{\quad H\gg\int_0^B \min\left(1,\sum_{p:\ D_p\ge t}w_p\right)\,dt.\quad} \tag{1}
$$
All sums use the retained primes. If only primes with $D_p\ge M^\delta$ are used, for fixed $0<\delta\le1$, the weight may be replaced by $1/p$ at cost depending on $\delta$. If their reciprocal sum is at most 1 this gives $E\gg_\delta\sum D_p/p$. No lower bound on prime density is needed.

## 2. The forced level is local in height

Fix a retained p. Choose a time attaining its minimum, and work from that time forward. Put $l=5$ unless $p=5$, in which case put $l=17$. For any integer T with
$$
 B-D_p+4\le T\le B,\qquad p\mid T,\qquad T\equiv1\bmod3,\qquad T\equiv2\bmod l,
$$
one of $T,T-2$ must be charged. Indeed, consider its first upcrossing on this subsegment. The level itself is forbidden. With no excess it must be $T-2\to T+1$ by 3: $T-1\to T+2$ joins multiples of 3. There is a preceding step because of the four-level margin. If exceptional it charges $T-2$. Otherwise its jump v is in $\{-1,1,3\}$ by first crossing and parity. Both steps have cancellation one by $g_i a_{i+1}<2a_i$ and their small changes. At center $T-2$,
$$ v d_{\rm prev}^2\equiv 3\pmod{T-2} $$
as in [R41 §1](../../round41/r41-O/report.md). Modulo either l, $-1$ is square and 3 nonsquare, so only $v=3$ works. Two successive rises of three on these unit heights modulo 3 force the denominator to be divisible by 3: its ratio to the numerator evolves by $x\mapsto x(x+1)$, whose second iterate is zero modulo 3. This contradicts persistence and the final condition. The alternate modulus is needed for the prime 5 itself.

## 3. Group primes by remaining height, not by prime size

For dyadic g group together $g\le D_p<2g$, and use only the levels in
$$ B-7g/8\le T\le B-5g/8 . $$
The strips enlarged by two below are disjoint for these g, all of which exceed 2000 since $D_p\ge1000p$. Each p supplies $\gg g/p$ levels by the progression modulo $3lp\le51p$, with the rounding error absorbed by $p<2g/1000$.

Among the small primes in this group ($p\le\sqrt{D_p}$), set $W=\sum1/p$. The number of incidences is $\gg gW$ and the second moment of the number of labels per level is $O(g(W+W^2))$: for distinct p,r even ignoring the auxiliary congruences the overlap is at most $g/(pr)+1$, and $pr\le2g$. Thus $\gg g\min(1,W)$ distinct levels occur. For the remaining primes count each incidence with weight $\log p/\log M$. The sum per level is at most one since their product divides T. This gives $\gg g\sum_{\rm large} w_p$ levels. Take the greater lower bound, losing at most a factor two relative to their sum. Passing to the charged levels costs at most another factor two by §2. Sum over the disjoint strips. For the integral in (1), subadditivity of $\min(1,\cdot)$ bounds each group's contribution by $2g\min(1,\sum_{\rm group} w_p)$. This proves the assertion. The logarithmic weight at very short remaining heights is deliberate: there is no uniform bound on the number of large divisors at levels much higher than the strip width.

## 4. Consequences at low payments

Let an infinite survivor start at height $\le F/2$ with $p^e\mid b$, $p>3$, $F=p^{e+1}$ sufficiently large. Suppose the first fall below that exponent occurs **before** any height reaches $2F$. Its input B and cancellation satisfy
$$ F\mid g,\quad g<B<2F,\quad g=F,\quad a_{\rm out}<4. $$
Thus 3 cannot divide the input denominator. Otherwise it survives this cancellation, excluding output 3, and output 2 must immediately move to 3 on an infinite survivor by parity and the step law, again impossible. Take the last entry above $F/2$ through this input. The part from the landing through B has ratio below 4, so (1) applies. Include the entry rise in the following cost E.

Let $\mathcal P$ collect the primes $s\le F/5000$ dividing a denominator **at some height $\le 3F/4$ on the final stretch**, whether initially present or introduced later. In particular count all primes of choices on this stretch whose output is $\le3F/4$ and $s\le F/5000$. We have
$$ E\gg F\min(1,\sum_{s\in\mathcal P}1/s),\qquad
 \boxed{E\gg F/p=p^e.} \tag{2} $$
Indeed $D_s\ge F/4$ for the displayed set. If entry lands at most $3F/4$, p is in the set for large F; otherwise the entry alone costs $\gg F$. This includes **one isolated power** and charges later arrivals, unlike the pair requirement of [R43](../../round43/r43-O/report.md); it is restricted to low payments.

There is also a restriction on the actual choices. For $11\le Y\le F/5000$, if $E=o(F)$, the number of steps after entry and before payment with output $\le3F/4$ and a prime factor $\le Y$ of the choice is $O(Y E/F)$, provided the stretch has such an output. Indeed §1 prevents 3, and (2) excludes 5 and 7 in that set for sufficiently large F. A prime at least 11 cannot divide two choices on the stretch: at the second one it divides both the input denominator and the choice, hence divides $g_i<8$. Count the remaining primes using (2). For example if $E=O(F/p)$, all but a bounded number of those choices have **no prime factor at most p**. They need not be prime.

The cost bounds do not compel low payment: a first decrease may occur above $2F$, or no decrease may occur. Nor is there a general upper bound on E.

[Level test](dynamic.py) · [Internal review](../r49-redteam/report.md)
