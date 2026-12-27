SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R50-O | Beyond exponent 1/2 for the three-rise cost

Use the original odd greedy rule on a finite segment of the fresh reduced suffix. Let $G>0$ be the net numerator gain and $E=\sum(\Delta a-3)_+$. No cap on the actual rises, no restriction on the presence of 3. Set
$$ \eta=1/512,\qquad \rho_*=(1+\eta)/2=513/1024. $$

**Claim.** All results of [R42 §§1,3,4](../../round42/r42-O/report.md) hold with $0<\rho<\rho_*$ instead of $0<\rho<1/2$. In particular for a prime $3<p\le(\log G)^\rho$ present in every reduced denominator,
$$ E\gg_\rho G/p\quad(G\to\infty). $$
This is a small strict exponent gain, specific to costing rises above three, not the full alphabet of R28. It applies also to a **high** first loss: start with $p^e\mid b$, $F=p^{e+1}\to\infty$, numerator at most $F/2$, and $p\le(\log F)^\rho$. If the numerator ever reaches F, cumulative E through its first such crossing is $\gg_\rho p^e$. Indeed before F the power cannot be lost: a first loss requires $p^{e+1}\mid g$ and $g<a$ by the [step laws](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT.md). Apply the bound to the climb through the crossing using an exponent strictly between $\rho$ and $\rho_*$. This does not remove the small-prime condition except in the [R49 low case](../../round49/r49-O/report.md).

## 1. Use the terminal run itself

Take H levels in a progression as in R42 §1, H tending to infinity, $9\le m\le(\log H)^\rho$. Remove the same common $O(m(1+E))$ charged levels. At a remaining first crossing of X the last m jumps are odd, uncancelled, at most three and all input heights lie in $[X-3m,X)$. For a failure, the final run consists of $1\le k<m$ copies of $v\in\{1,3\}$. It follows a different jump $-d$ landing at $y=X-j$, where $1\le j\le kv$ and $d<j$. Thus d is positive odd or $-1,-3$ with $-d\ne v$. At y the pair test has weight $1/2$ since $-dv$ is nonsquare. If $k<10$ both j and d are bounded: only a constant number of patterns, costing $O(H(\log H)^{-1/2+o(1)})$.

If $k\ge10$, for each $1\le r\le9$ test at the distinct center $y+rv$ the list
$$
 -i(3i+4)\quad(1\le i<r),\qquad
 A_r=v(r(r+4)v-4d),\quad B_r=rv(4d-3rv).
$$
Skip $d=rv$ or a zero entry. As in [R27 §4](../../round27/r27-O/report.md), modulo a good prime dividing the center the denominator there is $-v$. Reverse the regular steps, scaled by v. At row i the map is $T\mapsto T(i-1-T)/i$; the inverse of $-1$ is $-1,i$, and the positive value i cannot continue back if $-i(3i+4)$ is nonsquare. At y the remaining possibilities are $-v,rv$. Reversing the preceding jump requires $Z(Z-rv)=(d-rv)b_y$, with discriminants $A_r,B_r$. Thus simultaneous nonsquare signs forbid this center.

The sieve estimate of R42 §1 applies without changing its proof: at most ten centers including y, list lengths at most ten, offsets and conductor data polylogarithmic in H. Its analytic input permits any fixed logarithmic power for m. The weight of each successful test (no odd square relation) is $2^{-\mathrm{rank}}$. The repeated class $-175\sim-7$ gives the following lower weights on success:
$$ 1/4,1/8,1/16,1/32,1/64,1/128,1/256,1/256,1/512 . $$
Their sum is $1/2+\eta$. It is essential to improve the worst case too.

## 2. No d can lose all nine tests

A positive switch ($v,d$ equal to $(1,-3)$ or $(3,-1)$) passes at 1 with pairs $(17,-15),(57,-39)$ respectively. For a descent put $t=d/v$. Divide the last two entries by $v^2$. At $r=1$ they are $5-4t,4t-3$. For $v=3,d=1$ the unscaled pair is $(33,-15)$, so this passes. At $t=1$ use r=2 with $(-7,8,-4)$; at $t=3$ use r=5 with $(-7,-20,-39,-64,33,-15)$: the only positive entry 33 has a private factor 11. Both tests pass.

In all remaining cases $t>5/4$. Loss at 1 requires $4t-3$ square. This forces t an odd integer (a reduced denominator 3 is impossible), and $4t-3=u^2$. Now $t>3$. At r=2 the list is
$$ -7,\quad -4(t-3),\quad 4(2t-3). $$
The positive entry cannot be square since $2t-3=3\bmod4$. Loss would require $7(t-3)(2t-3)$ square. Modulo 3 this implies $3\mid t$; at 7 we need $t=3$ or $5\bmod7$, and 5 contradicts $4t-3=u^2$. Hence $7\nmid 2t-3$. As $\gcd(t-3,2t-3)\mid 3$, the squarefree part of $2t-3$ divides 3, so is 3. Thus $t-3=21w^2$ for some positive integer w.

Use r=4. The list up to squares is
$$ -7,\ -5,\ -39,\ -(t-8),\ 21 . $$
An odd square relation must include 21. Without the fourth entry the possible even products of the first three have classes $1,35,273,195$, not 21. With it, $t-8$ must have class $3,105,91$ or $65$. But $t-8=21w^2-5$ is 1 modulo 3, excluding the first two and 65, and nonzero modulo 7, excluding 91. This proves the uniform gain. None of these chosen centers has $d=rv$.

## 3. Three exceptional-size scales

For $d>1000$ all $A_r$ are negative, all $B_r$ positive. Failure requires $B_r$ or $A_r B_r$ in a fixed finite set of square classes. As in [R28 §3](../../round28/r28-O/report.md), up to $3m$ the former costs $O(\sqrt m)$ sizes; the latter, or two former failures at different r, cost $O(\log(2m))$. Indeed the two linear forms have distinct roots, so their gcd divides a fixed determinant, their square classes separately belong to finite lists, and the fixed nonzero difference of scaled squares gives geometric spacing. Bounded d are included in the rarest group. Combining §2 with the nine weights and the pair at y, the three lower bounds are respectively $1/2+\eta$ for every d, $3/4+\eta$ outside the rarest group and $1+\eta$ outside both groups. The count, with $T=\log H$, is at most
$$
 H T^{o(1)}\left(T^{-1/2}+m\log(2m)T^{-1/2-\eta}
  +m^{3/2}T^{-3/4-\eta}+m^2T^{-1-\eta}\right)=o(H).
$$
Here we count j and d, not k independently: the centers and all their tests are determined by $(j,d,v)$. This proves the progression statement. The single-prime application takes $m=\max(9,p)$ since m equal unit or three jumps encounter a forbidden input. R42's pair and simultaneous proofs now use an intermediate exponent below $\rho_*$; nothing else changes.

**Boundary.** These are necessary climb costs, not a general upper bound on E. They do not exclude all high losses, nor force any specific prime to persist, nor address bounded cycles. The [isolated-switch transfer](bridge.py) is exploratory and was not used.

[Exact sign tests](weights.py) · [Audit](../r50-redteam/report.md)
