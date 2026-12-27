SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R35-O | A forced composite chain at a near-critical first loss

Work on the original odd greedy reduced fresh suffix. Write $a_i/b_i$ for the remainder, $d_i$ for the odd choice and $g_i$ for cancellation. Assume infinite survival, unbounded numerators, eventual rises at most three and
$$
 \limsup_{a_i\to\infty} g_i^{3/2}/a_i \le D,\qquad 9/2\le D\le91/20 .
$$
The [earlier first-loss argument](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/R2_GROWTH.md) §1 rules out a limsup below $9/2$. It stops at a cofactor 3. Here we obtain a necessary chain **after** that cofactor, including the extremal case. This is not an improvement to the limsup constant.

## 1. Result

Along a sequence of prime pairs $P<Q$ in the evolving denominator with $P\to\infty$, set $H=P^3$ and let t be the first loss of either starting exponent. There are indices k before t and a single constant c such that, writing $A_j=a_{k+j}/H$,
$$
 \frac{3}{2D}\le c\le\frac D5,\qquad
 \frac1D-o(1)\le a_t/H,\qquad \max_{i\le t}a_i/H\le c+o(1),\qquad g_t=P^2 ,
$$
$$
 \frac{9c}{2D}-o(1)\le A_0\le c+o(1),\quad
 \frac{3}{2D}-o(1)\le A_1\le 1/3+o(1),\quad
 \frac1D-o(1)\le A_j\le 2/9+o(1)\quad(2\le j\le t-k).
$$
All choices from $k+1$ through t are composite. More precisely
$$
 d_{k+j}=u_j p_j,\quad u_0=1,\quad u_1=3,\quad u_2\in\{5,7,11,13\},\qquad c u_2\le D
$$
through a first index $l$ with $u_l>P^{1/3}$, where
$$
 \log_2\log P-O(1)\le l<t-k,\quad p_j\ \text{prime},\qquad
 p_{j+1}/p_j^2\ge c-o(1),\quad u_{j+1}<25u_j^2\quad(0\le j<l).
$$
The cofactors from $u_2$ through $u_l$ are pairwise coprime odd integers larger than 3 and prime to 3. Cancellations at $k,k+1$ are 1 and 3; all subsequent ones **before t** are 1. For $k+2\le i\le t$ we even have $a_i>a_t-26370$. In particular if $D=9/2$, then $A_0\to c$, $A_1\to1/3$, and **the entire remaining chain** has heights $(2/9+o(1))H$. Also $p_1/p_0^2\to c$ and the short two-prime CRT obstruction for $p_0,p_1$ must asymptotically attain its maximal normalized height 1.

## 2. Extremizing the actual barrier

Use the [original valuation law and crossing lemma](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT.md) §§1,3.1,4. In particular $g_i a_{i+1}<2a_i$, $g_i<a_i$, $\log d_i=\Theta(2^i)$ and
$$ d_i^2/2-d_i<d_{i+1}<d_i^2 a_i/(g_i a_{i+1}) $$
at late times. Losing a copy from exponent h costs at least the prime to power $h+1$.

For $3<P<Q$ let X be the smaller of the two reflected CRT solutions between 0 and $3PQ$ with $X\equiv1\bmod3$ and $X,X+1$ divisible by the two primes in either order. Put $h(P,Q)=X$ if $X\le PQ$, and $3PQ-2X-2$ otherwise. Then $P\le h\le PQ$; the first arrangement forbids h and $h+1$, the second h and $h+2$. The remaining landing site in $[h,h+2]$ is a multiple of 3 and cannot be reached from below h by an odd rise at most three with adjacent numerators coprime. The shifted version from any height a costs at most $a+3PQ$ by moving the first arrangement by a period.

Call z feasible if for **every fixed width M** there are families as in (G1) of the earlier first-loss argument, replacing $Q\le zP^2$ by $h(P,Q)\le zP^3$. Explicitly, the pairs are present at a common N, $P_1\to\infty$, successive H ratios tend to infinity, $\max_{i\le N}a_i=o(P_1)$, and $\log H_M=O(2^N)$ for each fixed family. Initialization at 1 follows verbatim from that argument: among late rises through N, all but $o(N)$ indices have regular adjacent choices at cutoff $a_0+3N+6$, and at most $(3R+a_0)/7+o(N)$ of R rises introduce small primes by the erasure charge. Here $4R\ge N-a_0$. Take finitely many prime rises after $\sqrt N$ with the next choice regular; its large prime lies strictly between the choice and its square, and both persist.

Write c for the infimum of positive feasible z. Fix any $D'>D$ sufficiently close, using $g_i^{3/2}\le D'a_i$ at large heights. For a family with $z\le1$, the first loss t occurs with all heights through t below $h(P,Q)\le zH$; it cannot be at Q since $g_t<a_t<PQ$. Thus $P\mid d_t$, $P^2\mid g_t$ and $a_t\ge H/D'$. If a prime's exponent increased since N it must return below its starting value at this loss, so the same cost applies. In fact $g_t=P^2$ since $(D')^{2/3}<3$ and g is odd. In particular $1/D\le c\le1$.

Take z feasible arbitrarily close above or equal to c, $z\le1$, and $w<c$ arbitrarily close below it. Let $\eta<1/D'$ be close to $1/D$, so $\eta>.218$, $w>.218$, $z/w<1.01$, $2z/\eta<10$. For each pair use the last contiguous segment $[s,t]$ with $a_i>\eta H$. Its start is at most $\eta H+3$. These segments are separated by gaps tending to infinity, with $s_1-N\gg H_1$, by the rise cap and separated scales. As in (G3) discard at most one segment containing a choice with a 3-power above $4H_M$: such a power persists and cannot occur twice. Then on all retained segments the log of any 3-part is $O(2^N)=o(\log d_{i-1})$.

Here is the precise use of the infimum. If on a segment we can produce a pair of consecutive large prime factors $p,r$ as below with $h(p,r)\le w p^3$, mark that segment. If arbitrarily wide families of marked segments exist asymptotically, these new pairs witness feasibility of w: take horizon $t_M+1$, since $\log p\gg 2^{s_1-1}\gg\log H_M$ and hence both primes persist; separation and the log upper bound follow from $\log p\asymp2^i$ for the producing index i. More formally, choose a fixed width for which w has no witnessing family, take the z-family one wider and discard the possible exceptional segment. Along an unbounded subsequence at least one retained segment must be unmarked, else that fixed width witnesses w. On such a segment every tested pair has
$$ r/p^2\ge h(p,r)/p^3>w .\tag{1}$$
All fixed-constant arguments below precede a diagonal choice $D'\downarrow D,\ \eta\to1/D,\ z,w\to c$. No uniform bound on the widths or implied constants across this diagonal is used.

## 3. Repeatable large-prime test

If $s\le i<t$, $d_i=u p$ with p prime and $u\le P^{1/3}$, then $d_{i+1}$ has a prime $r>p$ to exponent one. To check this extension of (G4), $\log p=\log d_i-O(\log P)$ and $\log d_{i+1}=(2+o(1))\log p$. In $b_{i+2}$ keep p and every exact power $v^e\parallel d_{i+1}$ with $v>3$ and $v^e>(4H)^2$. The powers pass intact by the valuation law since $g_{i+1}<H$, and p cannot recur. For weights $L_v=(e+1)\log v/2$ (p has weight $\log p$), successive increasing weights satisfy
$$ 3L_v\le\log v+\log y+K,\quad
 L_y\ge2L_v-K,\quad e\log v\le L_y-L_v+K .$$
Indeed first loss of either power from this horizon costs at least $\exp(2L_v)$ before crossing $H+3+3vy$. Since $L_v>\log(4H)$ the shift is absorbed, with fixed $K=\log(6D')$. If p were last, telescoping gives retained mass of $d_{i+1}$ at most $\log p+O(i)$ since shifted weights double. The omitted log mass is $O(H^2\log H+2^N)=o(\log p)$ uniformly, impossible. A weight above p is at least $2\log p-K$ and therefore has exponent one (higher powers have weight at most $3\log d_{i+1}/4$). This proves the test. On an unmarked segment, writing $d_{i+1}=u' r$ gives
$$ u'<\frac{u^2 a_i}{w g_i a_{i+1}}<25u^2 . \tag{2}$$
The coarse constant follows from $w,\eta>.218$.

## 4. Handle an erasure before choosing the suffix

Force a 3 in the denominator by crossing $L=(\eta+1/D')H/2+O(P)$ divisible by P, equal to 1 modulo 3 and 2 modulo 5. P persists through t. The only possible crossing is $L-2\to L+1$ (the alternative from $L-1$ to $L+2$ shares 3). The preceding jump $v\in\{-1,1,3\}$ has cancellation one, and $v d_{\rm prev}^2\equiv3\bmod(L-2)$ by elimination. Reduction modulo 5 forces $v=3$. Two rises of 3 send $b/a\bmod3$ to zero by twice applying $x\mapsto x(x+1)$, since the heads are units there.

Stop at e, the first subsequent step erasing 3 before t, or t if none. Before t, $g_i<2z/\eta<10$ on the segment; no other prime can disappear. An erasure requires $g_e=9$ and $a_e>(9/2)\eta H$. There are $\gg H$ rises after forcing and before e in either case. All but $o(H)$ of those rises have prime choices: use the uniform regularity estimate of §3.1 at cutoff $4H$ and charge at most $\pi(4H)$ small-prime arrivals since none disappears up to $b_e$. Both potential endpoints are composite: $P\mid d_t$, or $3\mid d_e$ respectively.

Let k be the last prime choice before e in this stretch. Set $j=k+1$. By (2) and the sharper numerator bound $u_1<z/(w\eta)<5$, so $u_1=3$ and $a_j<zH/(3w)$. Hence $j\ne t$ by P, and it cannot be the erasure since $z/(3w)<(9/2)\eta$. As $3\mid b_j,d_j$, the only possible cancellation is 3 (9 would fall below the floor). Now $a_{j+1}<2zH/(9w)$. If e were an erasure, climbing from this height to $a_e$ would need $\gg H$ rises with no prime choice, contradicting the same regularity and arrival count. Thus $e=t$.

## 5. The whole remaining chain

For all indices from $k+2$ through t, there are only $o(H)$ rises in total since all choices are composite and no prime disappears before t. Therefore
$$ H/D'-o(H)\le a_i\le2zH/(9w)+o(H). $$
This strip precludes $g_i\ge3$ for $i<t$ there. Also $a_{k+1}>3a_{k+2}/2$ and $a_k>3w a_{k+1}$ by (2). Taking limits gives the height bounds and $c\ge3/(2D)$.

Repeat (2) until the first $u_l>P^{1/3}$. This occurs strictly before t: otherwise the first step reaching t would have cofactor $<25P^{2/3}<P$, impossible because P divides that choice and its large prime exceeds P. Iterating $u_{j+1}<25u_j^2$ gives the length bound. Since $g_i=1$ there, every prime in the cofactors from $u_2$ onward is newly arriving and persists through t, hence avoids 3 and all previous cofactors in this range. In particular
$$ 5\le u_2<\frac{3a_{k+1}}{w a_{k+2}}\le D/c+o(1)\le 2D^2/3+o(1)<14. $$
Pass to a subsequence with fixed $u_2$. This gives the list and $c\le D/5$. By (2) and the height strip, $u_3/u_2^2\le 2D/(9c)+o(1)\le 4D^2/27+o(1)<4$. After $u_3$ has entered, any two prime divisors, one from each of $u_2,u_3$, are distinct, exceed 3 and persist. Their product is less than $13\cdot4\cdot13^2$. The shifted obstruction starting at any $i\in[k+4,t]$ gives $a_i>a_t-26364$. Going back two more steps costs at most six by the rise cap. Finally $h(p_0,p_1)/p_0^3>w$ and $p_1/p_0^2<A_0/(3A_1)$ squeeze both to c at $D=9/2$. This proves the CRT assertion.

The chain is a necessary configuration, not an exclusion: no contradiction to integrality of its incoming or outgoing states has been established. [Initial relaxation](suffix.py) · [finite audit](../r35-redteam/audit_o.py)
