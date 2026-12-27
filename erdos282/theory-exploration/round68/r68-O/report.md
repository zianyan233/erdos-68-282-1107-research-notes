SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R68-O | Entire prime stretches outside sparse record scales

Assume a fresh infinite odd greedy suffix with **unbounded numerators**, rises at most three, and
$$
 g_i^{3/2}\le D a_i
$$
for a finite constant $D\ge1$ (enlarge it for bounded heights). No upper restriction such as $D\le4.55$ is needed. This argument uses the [fresh laws and uniform regularity estimate §3.1](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT.md). Compare the [bounded-composite theorem](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/updates/2026-12-22/global-prime-inventory-and-attacks/prime-factorization-rigidity.md), which allows a wider range of cancellation exponents.

For large integer H take t the first reach of H, and s the first state in the final stretch above $3H/4$ through t. Let u and v be the first reaches on that stretch of $4H/5$ and $19H/20$, respectively. Then
$$
 \boxed{\text{every }d_j,\quad u\le j<v,\quad\text{is prime}}
$$
outside an exceptional set of H described below. The indices need not be consecutive rises; **every choice** on this interval is counted, including at reversals. Its net numerator gain is at least $3H/20-3$. The exceptional set has density zero in the **log-log coordinate**, not asserted to have zero natural density: it is contained in intervals of bounded width in $\log_2\log H$ whose centers separate by gaps tending to infinity. Even at exceptional H there is a prime-only interval with gain $\gg H$ in this stretch (§4).

## 1. Packing at a cut

For a cut at height A take any finite list of powers $p^e$ dividing its denominator with distinct primes $p>3$ and $p^e>(2A+10)^2$. Put $l_p=\log p,\ L_p=(e+1)l_p/2$. For any two entries, with $L_p\le L_r$,
$$ 3 L_p\le l_p+l_r+K,\qquad K=\log(6D). \tag{1} $$
Indeed the first loss of one of the specified exponents has input below $A+3pr$ by the shifted obstruction of [R35 §2](../../round35/r35-O/report.md): if both persisted, a forbidden adjacent pair with lower level 1 modulo 3 would have to be crossed. At loss $g\ge\exp(2L_p)$, whence $\exp(3L_p)\le D(A+3pr)$. For large A the A term alone is smaller than half the left side, and the finitely many low A can instead use a fixed larger cutoff on the powers. Below we always take cutoffs tending to infinity and dominating A and D.

Sorted by L, successive entries satisfy $L_r\ge2L_p-K$ and
$$ e l_p=2L_p-l_p\le l_r-L_p+K\le l_r-l_p+K . $$
Thus **all except the last** have total log mass at most $l_{\rm last}+K m$ for m entries. Also $m=O(1+\log L_{\rm last})$ once the minimum weight exceeds $K+1$. These deductions apply equally to selected powers, not just exact valuations.

## 2. A medium prime for most H

Index the suffix from 0. Write $B_i=\log d_i=\Theta(2^i)$, $B_{i+1}=2 B_i+O(\log(i+2))$ and $\log b_i=B_i+O(\log(i+2))$ by the choice recurrence and $a_i\le a_0+3i$. Choose the first i with
$$ B_i\ge .46\log H,\qquad B_i\le (.92+o(1))\log H . $$
Thus $i=\log_2\log H+O(1)$. At $b_{i+1}=b_i d_i/g_i$ discard 3 and all exact prime powers at most $(10(a_0+3i+10))^2$. The latter cost $O((i+1)^2\log(i+2))=o(\log H)$, and $\log g_i=O(\log(i+2))$. Suppose
$$
 v_3(b_{i+1})\log3\le .05\log H. \tag{2}
$$
A shared base with unequal orders must be handled carefully. Discard the smaller of the two orders for each shared base; the sum of these discarded log masses is at most $\log g_i$ by the valuation law. At an unequal-order base its surviving exact power is the larger one, while equal orders imply both powers are at most $g_i$ and cannot be retained. Consequently each of the two sources separately contributes at least $(.41-o(1))\log H$ of disjoint retained powers. Formula (1) applies with $m=O(i+1)$; whichever source supplies the last entry, the *other* source is in the preceding mass. Thus the base P of the last entry satisfies
$$ H^{.40}<P<H^{.94}. \tag{3} $$
The upper bound uses that a retained power comes from a single source. This prime remains present to the first reach of H since any erasure would need $g\ge P^2$ while $g^{3/2}\le D H$ before that reach.

Here is the scale of possible failure of (2). Some $j\le i$ must have $v_3(d_j)\log3>.05\log H$, as denominator orders never exceed the maximum of the old order and the choice order, and the initial order is fixed. Hence $i-j=O(1)$ and $v_3(d_j)\log3\ge .05 B_j$ for large H. The set of large j with the latter property has gaps tending to infinity. Indeed a 3-power of log size at least $.05B_j$ in a choice exceeds every $g_k<a_k$ through $k=j+C$ for any fixed C and large j. It must enter at full order, persist, and cannot recur in any choice there, since the common part would divide $g_k$. Another such j in this interval would give a common 3-power greater than every one of these cancellations. This proves the asserted sparse cover. It does not presume the 3-parts are uniformly bounded.

## 3. Propagation on a protected stretch

Throughout $[s,t)$ we have $g_j<2(H+3)/(3H/4)<3$, hence $g_j=1$. All choice prime factors persist and no two choices share a factor. With P as in (3), cross a multiple of P congruent to 7 modulo 15 near $.76H$ (error $O(P)=o(H)$). By the [two-rise argument in R35 §4](../../round35/r35-O/report.md) this forces 3 into the denominator before first reaching $.77H$: crossing a level T of this form requires $T-2\to T+1$ and the preceding rise must be three by reduction at 5. In particular 3 cannot divide a choice after that crossing.

No fixed prime $r>3$ can enter in a choice before v: together with P it would forbid a further gain of $3Pr=o(H)$ while both persist, by the same shifted obstruction. This works simultaneously for all $r\le 10D+10$, for sufficiently large H. Between first reaching $.77H$ and u there are $\gg H$ choices. By the cited uniform regularity at horizon t and cutoff $2H$, all but $o(H)$ indices through t have a factorization $d=p u'$ with p prime above $2H$ and all prime powers of $u'$ at most $2H$. On our stretch at most $\pi(2H)=o(H)$ distinct choices have any such small factor. Thus there is a prime choice after 3 is forced and before u.

Suppose $d_j=p$ is such a prime and $j+1<v$. Then $d_{j+1}<(4/3+o(1))p^2$ by the recurrence, and $\log d_{j+1}=(2+o(1))\log p$. At cut $j+2$, keep p and all powers above $(10H)^2$ in $d_{j+1}$. They all persist there. There is no factor 3 and omitted mass is $O(H^2\log H)=o(\log p)$ since $j\gg H$. By §1 p cannot be the last weight: otherwise the other mass is at most $\log p+O(j)$, too small. A higher weight is at least $2\log p-K$, so its exponent is one (at exponent at least two the weight is at most $3\log d_{j+1}/4$). Its base r therefore exceeds p. Apply the short two-prime obstruction at cut $j+2$ below p; before first loss the height is below pr, and $\min(p,r)^3\le Dpr$. Hence $r\ge p^2/D$, so $d_{j+1}/r<2D$. The small-factor exclusion forces equality $d_{j+1}=r$. Induction proves the claimed prime stretch.

## 4. What survives without (3)

Even without P, the [fixed-prime obstruction](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/R2_AUDIT.md) §2 precludes the same fixed primes $3<r\le10D+10$ from choices before v, because they would have to persist through a further gain at least $.05H-O(1)$. At most one choice on the stretch contains 3. Divide the interval from first reach of $.77H$ to v at this possible choice, omitting that step. One remaining interval has net gain at least $.08H$ since the omitted step gains at most three. In its first $.02H$ net gain there is a prime by the same regularity count. Propagate to the end of this interval as above. This last conclusion is included to specify the scope, not as a new improvement on the archived existence of macroscopic prime runs.

**Limit.** No contradiction is known here from primality of every choice on the specified interior. The proof does not cover unbounded $g_i^{3/2}/a_i$ or unrestricted rises.
