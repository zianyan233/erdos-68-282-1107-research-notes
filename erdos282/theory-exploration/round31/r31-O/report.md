SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R31-O | A finite bad-prime test covering every bounded candidate word

Use [R30 §1](../../round30/r30-O/report.md) and its definitions of $D_i(t)$ and private primes. Words and phases are numbered from zero, in the upstream [order](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/updates/2026-12-21/atg-witt-jets-and-carries/experiments/residues.py). On an ordinary no-cancellation survivor of **any** of the five words, at least one pair (phase, modulus) in its row must have infinitely many cuts, **each with infinitely many private primes not congruent to 1 modulo that modulus**.

|word|pairs|
|---|---|
|0|(6,121)|
|1|(5,361)|
|2|(6,361) or (4,841)|
|3|(7,37)|
|4|(4,1369) or (0,1369)|

This complements R30: e.g. the fixed phase on word 0 costs a weaker prime condition. Private primes at distinct cuts are disjoint. We do not force odd multiplicity, a specified lag, or the impossibility of this supply.

## 1. Observing two digits

At the chosen phase write $c=A_{i+1}$ and $D_i(t)=b_i+b_{i+8t}+c$. Call the phase clean at $p$ if these sums, from sufficiently late cuts, are units at all other head primes (including 2). Write $C_i(t)=D_i(t)/p^{v_p(D_i(t))}$ modulo $p^h$, with $h=2$ except $h=1$ on word 3. Suppose the conclusion fails. At every sufficiently late indicated clean cut the two conclusions of R30 §1 hold with this modulus: local repetition at any positive lag, and full periodicity if constant on all multiples of some spacing. Indeed ignore factors 1 modulo $p^h$; at the remaining finite support, bounded orders require finitely many period tests and unbounded orders would change the product by a factor $q\ne1\bmod p^h$ upon comparing $L,Lq$ after simultaneous multiplier normalization. All primes in this support are odd and different from $p$.

A letter is the starting residue $x=b_i\bmod p$. A block goes through the next division by $p$, ending just after it; $F$ denotes this map. In all cases used here there is one factor $p$ in that divisor. The next letter is $u=F(b_i)\bmod p$. On a regular branch $e_x=pF'(x)\ne0\bmod p$, the pair $(x,u)$ determines $b_i\bmod p^2$ and conversely: the integral polynomial $pF$ over the local ring has unit secant on equal residues. Thus agreement loses exactly one digit across a block. We use pairs as symbols, except on word 3 where one letter suffices.

If finitely many earlier probes (values of $C$ from fixed cuts to the target) distinguish all late symbols, and such probes can be chosen arbitrarily late, the symbols are eventually periodic. Indeed each target symbol then repeats from itself on some progression by local repetition. All self-sums are units at $p$, so on those multiples from that target its own angular component is constant modulo $p^h$. Thus each sufficiently late probe is fully periodic; use a second determining set of such probes. Periodicity is impossible: for two blocks per lap it gives agreement of all subsequent letters for two distinct inputs a period apart, hence arbitrarily deep initial agreement by the digit loss. Word 3 has one block per lap; on word 2 at phase 6 for 19 the second letter is at phase 2, and from phase 2 full laps each lose one digit. Strict increase excludes equality.

## 2. A directed collision rule

Keep only recurrent symbols, taking one late probe for each. If two target symbols have the same first letter but differ, a probe with this letter distinguishes their residues modulo $p^2$ since both sums are units. If two letters differ, any probe opposite to neither distinguishes them modulo $p$; opposite means $x+y+c=0\bmod p$. This settles alphabets of size at least three, and pairs not opposite.

Only the recurrent alphabet $\{x,y\}$ of opposite letters remains. If targets $(x,u),(y,v)$ were indistinguishable, compare a probe $(x,a)$ to both. For $a\ne v$, reflect the probe input about $-c/2$; its image is unchanged. The mixed sum has order exactly one with angular component $(v-a)/e_y$, so equality with the self-sum requires
$$ v-a=r=e_y(2x+c)\ne0\pmod p. $$
For probes $(y,b)$ similarly $u-b=r$ if $b\ne u$, since $e_x=-e_y$. Taking probes of the two target types shows $u=v$ (otherwise both signs equal the same nonzero $r$). Hence **all next letters are in $\{u,u-r\}$**. If no such nonzero difference is possible, the next letter is constant.

With constant next letter $u$, if the first letters are not eventually periodic, some first letter has two recurrent distinct one-lap successors. Take these two probes. For an opposite target, one probe must disagree at the next lap. For two regular blocks per lap, the mixed sum then has order two and its angular component is $\pm(x-y)/(e_y e'_u)$, up to interchange of x,y. It cannot mimic the self-sum $\pm(x-y)$ if $e_y e'_u\ne\pm1$. This distinguishes the targets. In the one-block word 3 use the same argument at distance one with just $e_y$. Here the successors lie in the binary alphabet, not the whole menu of ten letters. If the first letters already repeat periodically with constant next letter, digit loss is itself a contradiction.

## 3. Finite inputs to the argument

The [table check](force.py) uses the [residue graph](scan.py). At a nondividing row take $b\mapsto b(b+c)/A_i$ modulo the prime, forbidding zero, and at a dividing row require $b=-c$ and allow every nonzero output. Trim both directions (only late visits matter). For a block with a single dividing factor evaluate $pF'$ by the chain rule, and evaluate singular branches on all lifts, equivalently using constancy modulo $p$ of their output. The [separate lift check](../r31-redteam/audit_o.py) tests these conditions directly. The following are starting letters:slopes, then the next menu.

* 0, phase 6 at 11: $1:10,3:3,6:8,8:1$ then $4:5,5:6$. Singular 10 outputs 7 and cannot continue.
* 1, phase 5 at 19: $3:4,4:5,9:14,10:15,14:14,18:5$ then $1:3,8:16,13:6,15:13$.
* 2, phase 6 at 19: $4:5,5:14$ then $3:3,6:16,11:13,12:3,13:5,15:14,16:16,17:6$. The first menu needs the predecessor restriction.
* 2, phase 4 at 29: $9:21,26:8$ then $14:14,25:15$. Singular 5 outputs 14, outside the first menu.
* 3, phase 7 at 37: $1:6,3:19,11:18,13:31,19:27,21:24,25:30,26:7,30:13,32:10$; one lap.
* 4, phase 4 at 37: $4:27,6:10,13:31,34:6$ then $17:31,22:6$ at phase 0, then back.

All listed tests are clean except that word 2 at 29 needs the additional condition below. For cleanliness two singular collapses are useful: on word 2 at 23 every admissible phase-6 input gives 19 after a lap; on word 4 at 7 every admissible phase-2 input gives 6 after a lap. Propagate the latter two rows to test phase 4.

On words 0,1 and word 2 at 29, the directed difference is impossible and the two-slope products avoid $\pm1$. Word 3 has no slope $\pm1$. For word 4 at phase 4 the directed difference is impossible, but a two-slope product **can** be $-1$. In that remaining case phase 0 is constant modulo 37. Its probes are clean with unit self-sums, so they read phase 0 modulo $37^2$ directly, giving periodicity and the same contradiction.

Finally on word 2 at 19, if the probes do not distinguish then $r=5$. Phase-2 letters thus belong to a singleton or one of the unordered pairs $(6,11),(11,16),(12,17),(17,3)$. Under two steps to phase 4, letters $3,6,11,17$ map to 3, $12,16$ to 7 and $13,15$ to 12. No allowed set admits two images summing to $-23$ modulo 19, including equal images. Thus the test at 29 is clean, completing the proof.

The result concerns the five words only. No coverage of the high-numerator branch or proof of termination follows.
