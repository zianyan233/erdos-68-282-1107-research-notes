SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R80-O | The actual pre-loss maximum and a pair of asymmetric gap costs

Assume an infinite **unbounded** fresh odd greedy suffix, rises at most three, and eventually
$g_i^{3/2}\le 9a_i/2$, as in [R71](../../round71/r71-O/report.md) and [R72](../../round72/r72-O/report.md). The exact eventual inequality is important. Keep the dominant primes $P_i$ of [R69](../../round69/r69-O/report.md).

* For **every** sufficiently late consecutive dominant pair $P,Q$, the actual maximum before the first loss, including its input, is at least $P^3/3+(P^3/144)^{1/5}-O(1)$ (§5). This strengthens the reflected barrier floor as well.
* At every sufficiently late prime choice followed by a composite choice the numerator falls by **at least five**, including at bounded heights. This removes both unit-drop branches of R72.
* In [R73 §2](../../round73/r73-O/report.md), the short fall before two rises must have
  $d=3(h^2+h+1)$ with $h\le-13$ or $h\ge41$, in particular **$d\ge471$**. If the peak was itself reached by a rise, the stronger alternatives are **$h\le-29$ or $h\ge42$**, giving **$d\ge2439$**. The lower bounds are not existence claims.
* Thus the genuine [R76](../../round76/r76-O/report.md) finite words with drop 63 cannot model this late transition under the hypotheses. There is no contradiction with their finite construction or assertion that their displayed factors are prime.

## 1. A height actually attained, to bounded absolute error

Fix any sufficiently late k. Set $P=P_k$, $Q=P_{k+1}$, $M=PQ$, $H=P^3$. Let t be the first loss of P or Q from the denominator at cut $k+2$ onwards. By R71 it exists, is a loss of P, and $a_t\ge 2H/9$. We claim
$$
 \boxed{\max_{k+2\le i\le t} a_i\ \ge\ H/3-O(1).} \tag{1}
$$

We need only consider the case this maximum is at most $H/3$. Take $l=f(k)$, the last prime choice before t, as in R71. Write $A_0,B_0,E_0$ for the numerators at $l,l+1,l+2$ and $v=u_{l+1}$ for the cofactor at entry into the composite run. By R71 §2 we have $t-l\to\infty$, and all heights from $l+1$ to t are at least $a_t-O(\log H)$: the net gain bound there works on every subinterval of the final stretch above $H/9$. R72 (1) gives $r_l=P_{l+1}/P_l^2\ge1/3-o(1)$; also $r_l<A_0/(vB_0)$. Thus $v\ge5$ is impossible since $5(2/9)/3>1/3$.

For $v=3$, cancellation one would require 3 absent from the denominator at l. As in R71 §3, after the last erasure of 3 since cut $k+2$ the height is below $2H/27$ because such an erasure costs at least 9. If there was no erasure start at the cut, of height below P. A gain of more than $O(P)$ without 3 is impossible by the two-rise trigger at a multiple of P equal to 7 modulo 15, with P persistent. Thus $A_0\le2H/27+O(P)$, contradicting $B_0\le A_0+3$. It follows that $g_{l+1}=3$: higher cancellation would put $E_0<2H/15$.

Consequently $B_0=H/3+O(\log H)$ and $E_0=2H/9+O(\log H)$. Every height from $l+2$ to t is $2H/9+O(\log H)$ by the same net gain bound; hence every cancellation from $l+2$ to $t-1$ is one. Moreover 3 remains in the denominator after cancellation 3. From
$$
 r_i<\frac{u_i^2 a_i}{u_{i+1}g_i a_{i+1}},\qquad r_i\ge1/3-o(1)
$$
we get $u_{l+2}\le14$ and $u_{l+3}\le4\cdot14^2$. These are composite-choice cofactors greater than one. They are coprime to 3 and to each other, and each supplies a prime to the denominator from $l+4$ through t. Hence the shifted two-prime obstruction of [R35 §2](../../round35/r35-O/report.md) gives
$$
 a_t\le E_0+6+3\cdot14\cdot(4\cdot14^2).
$$
Now $B_0>3E_0/2$ proves (1). This uses the earlier $1/3-o(1)$ floor, not the stronger result being proved.

## 2. Transferring other forbidden gaps

For a fixed positive integer c not divisible by 3, consider two forbidden levels $T,T+c$, multiples of P and Q in either order, with $T\equiv c\bmod3$. If the last-entry graph below does not pass at $(T,c)$, then
$$
 \boxed{T\ge H/3-O_c(1).} \tag{2}
$$
Only $c\le26$ is used here. Indeed, otherwise we need only show that a first reach of $T+500$ from the cut through t would imply a graph path; then (1) gives (2). The cut height is below $P\le T$. Both primes persist through this first reach, even if it is the input of the loss itself.

Take the last contiguous stretch above $T/2$ ending at that reach. Its entry is at most $T/2+3$; throughout, heights are at most $T+502$. All steps before the reach within the stretch have $g<5$, so no prime can disappear. Force 3 into the denominator by crossing a multiple of a persistent prime R equal to 7 modulo 15 near $3T/4$. For $T>P^{6/5}$ use $R=P$; otherwise take $R=P_{k-1}=P^{1/2+o(1)}$ by R69. In the latter case it has been present since its introduction: a loss would require $a_i\ge2R^3/9>T+502$ up to that reach, and the few earlier heights are $O(k)$. In both cases $R=o(T)$, so the trigger fits. Explicitly, at level N of this form the crossing is $N-2\to N+1$ by adjacent coprimality. The preceding jump is $-1,1$ or 3 by first crossing. The doubled congruence of [R58 (2)](../../round58/r58-O/report.md) modulo 5 forces 3. Both steps have unit cancellation by size; two such rises send the ratio of denominator to numerator modulo 3 twice through $x\mapsto x(x+1)$, giving zero.

No state after this trigger and of height at most $T+400$ on the stretch can have 5 in its denominator. Otherwise cross a level $N\equiv10\bmod60$ between 5 and 65 higher. Again the crossing is $N-2\to N+1$; as $4\mid N-2$, the doubled congruence modulo 8 forces the preceding jump to be 3, putting the forbidden multiple $N-5$ of 5 on the path. Similarly 7 is absent through height $T+300$: if present, take an odd multiple $N\equiv1\bmod3$ of 7 between 5 and 47 higher. The gap $N,N+7$ would have to pass the 5-only graph just below. It has no odd start. The margins allow this use of the graph before testing 7 jointly with 5.

Here are the exact graph rules of [verify.py](verify.py), following R58 and [R59](../../round59/r59-O/report.md). Use the last crossing of T before the first crossing of $T+c$ on the stretch after the trigger. With $j=c\bmod3\in\{1,2\}$, entry and exit in offsets are $j-3\to j$ and $c-j\to c-j+3$. The other crossings meet multiples of three. Internal offsets lie strictly between 0 and c, and returns are allowed. Every step has cancellation one by size, so signed changes are odd. The state holds the offset, incoming change U and denominator residue b, a unit modulo $m=5$ or 35. At height Y try every allowed next change $V\le3$ and unit output residue $b'$ satisfying
$$
 Y b'\equiv b(b+Y+V)\pmod m .
$$
At all internal centers require $U\equiv V\bmod\gcd(2Y,8)$ and, if $|UV|$ has only prime factors dividing $3m$, require Jacobi symbol $(UV/Y_{\rm odd})=1$. These are necessary by the doubled congruence and adjacent coprimality. As in R58, reciprocity makes these tests depend only on $Y\bmod24m$: at an even center $UV\equiv1\bmod4$, and if $8\mid Y$ the factor from 2 is trivial. Close reachable states until exit or exhaustion. The 5-only graph gives no start residues for $c=1,2,4,5,8,11$; for 7 only $34,58,94,118\bmod120$; for 14 only $50,110\bmod120$. Thus (2) applies at either orientation of all six universally missing gaps, and also at every odd start for 14.

## 3. The orientation inequality does not require a vanishing relative drop

Now specialize to a prime $P$ followed by a composite choice $vQ$. Let A, B, C be the three numerators, b the initial denominator, g the second cancellation, $U=gC$, $d=A-B$. Then
$$
 b=AP-B,\quad 3\le v,\quad vBQ=bP+U,\quad (U,B)=1,\qquad
 \zeta=\frac{vB}{3A}\le1
$$
by R72. In particular $d>0$. Suppose $\zeta>1/2$. Use $Y=Qj\in[0,3M)$ with $Y\equiv-1\bmod P,\ Y\equiv1\bmod3$, and set $Z=\min(Y,3M-1-Y)$, $x=Z/M$. Put $\delta=1$ when $Z=Y$, 2 otherwise, $e=j-\delta P$. Thus $x-1=e/P$ or $-e/P-1/M$, respectively.

For any of the six universally missing gaps take **both** starts
$$
 T=cZ\bmod 3M,\qquad T=-c(Z+1)\bmod 3M
$$
in $[0,3M)$. They have the required forbidden endpoints and are nonzero. Since $Q/P^2<A/(vB)$, (2) gives
$$
 \operatorname{dist}(cx,3\mathbb Z)\ \ge\ \zeta-O(1/M).
$$
In the reverse orientation there is a subtraction of c, which only strengthens the bound; there is no wrap at zero since the reflected residue before subtracting c is a positive multiple of a prime larger than c.

Write $\eta=\zeta-O(1/M)>1/2$ with the constant chosen simultaneously; the strict half-gap is at least $1/(6A)$ before errors and $A=O(k+1)$. From 1 and 2, $\eta\le x\le(3-\eta)/2$. Gap 4 gives $x\ge(3+\eta)/4$ or $x\le(3-\eta)/4$; the latter would give $1/2<x<5/8$ and $|5x-3|<1/2$, impossible. Gaps 5, 8 and 11 now give successively
$$
 x\le(6-\eta)/5,\qquad x\le(9-\eta)/8,\qquad x\le(12-\eta)/11.
$$
Thus $15M-14Z-14$ is positive, odd and below $3M$. Gap 14 improves the last bound to $x\le(15-\eta)/14$ after enlarging the harmless error. In particular the negative-side gap is $4Z-3M$, the positive-side gap is $15M-14Z-14$, not merely the candidate gap 11.

Define $f=(eU+vB)/P$. This is integral since $U\equiv vBQ\bmod P$ and $eQ\equiv-1\bmod P$. It cannot vanish: otherwise $U\mid v$ by coprimality, so the reduced denominator at C would be $bP(v/U)CQ$, divisible by $C\ge2$. We have proved
$$
 \boxed{3c A |f|\ \le\ (3A-vB)U,\quad
 c=\begin{cases}4&Z<M,\\14&Z>M.\end{cases}} \tag{3}
$$
Indeed $|f|\le U|x-1|+O(U/M+vB/P)$; after multiplying through the error is $O(A^2/P)=o(1)$ between integers. The two sides of M cannot coincide since $Z,Z+1$ are multiples in opposite prime orientations.

For $d=1$, $\zeta\ge2/3$ and (3) implies $4A\le U<2B$, impossible. For $d=3$, the only case $\zeta\le1/2$ has $v=3,B=2$ (use $(A,B)=1$ and $B\ge2$). Then $U=3$ by $(B,U)=1$ and $2\le U<4$, impossible since $g=1,C=3$ and the denominator at C contains 3. Otherwise for $v\ge5$ we have $3A-vB\le9-2B\le5$, contradicting $12A\le5U<10B$. For $v=3$, (3) forces $|f|=1$ by $U<2B$. If $g>1$ then $3\mid g$ since $g<Q$ and all its prime factors divide $3Q$; hence $3\mid f$, impossible. If $g=1$ then $U=C\le B+3=A$, contradicting $4A\le3U$. This proves the first claim by parity.

## 4. Two rises, and the stronger two-sided peak cost

In R73 §2 the short drop $d\le A^{1/4}/3$ at sufficiently large A followed by two rises gives
$$
 v=3,\quad g=1,\quad C=B+3,\quad d=3s,\quad s=h^2+h+1,\quad f=9h,\quad
 P\equiv Q\equiv-1\bmod3,\quad B\equiv s+1\bmod3,\quad Z=Y .
$$
In particular $C<A$ and $Z-M=eQ$ has the sign of h. Thus (3) gives $d>c|f|$ strictly, so $h\le-13$ or $h\ge41$. To get more information write $z=eQ$. For each fixed h in the table below the following gaps must **pass** the joint graph:
$$
 \begin{array}{c|c|c}
   &T&\text{required }q\\ \hline
 h<0&M+qz&q\equiv1\bmod3,\quad q|f|\ge d\\
 h>0&M-q(z+1)&q\equiv2\bmod3,\quad q|f|\ge d .
 \end{array}
$$
Here $q|f|$ denotes multiplication, and q ranges only over the finite lists below. In fact $T/M=1-q|f|/C+O(1/P)$ for these fixed h, so T is positive for sufficiently large A. If it failed, (2) and the rounding of (3) would yield $q A |f|\le d C$, impossible. All tests on the same initial pair must hold at once; different crossing words need not be connected by any chosen residue trajectory in this necessary test.

|h range|gaps tested|joint $(M,z)\bmod840$ before substitution|after substitution|also a preceding rise|
|---|---|---:|---|---|
|$-13$ through $-21$|7,10,13,16,19|16|$-13,-17,-19$|none|
|$-22$ through $-30$|10,13,16,19|136|$-23,-27,-29,-30$|$-23,-29,-30$|
|41 through 49|17,20,23,26|560|41,42,45,49|42|

For reproducibility, [verify.py](verify.py) starts with $(M,210)=1$, $M+z\equiv1\bmod3$, first projects modulo 120 then lifts modulo 840 and uses $m=35$. In the first row the joint count through each successive gap after the 5-only filters is $168,96,48,24,16$; at the end $z\equiv-1\bmod140$ and $M\equiv41,121\bmod140$. [sift.py](sift.py) imposes $M\equiv1\bmod3$ and separately at $m=8,5,7$ tries all unit P with $Q=M/P,\ e=z/Q\bmod m$ and all B. It checks
$$
 eC+3B=9hP,\qquad 3BQ=(AP-B)P+C
$$
locally, lifting the second equation at 8 to 16, with both lifts of Q. For a preceding rise it uses [R75](../../round75/r75-O/report.md) to require $(A-1)L^2-AL=AP-B$ at the same modulus as the second equation for some L (odd at 16), and the necessary $(s\bmod8,B\bmod8,B\bmod3)$ table in R76 §1. This filters necessary conditions, not actual greedy sequences. As a sensitivity test [padded.py](padded.py) allows a larger last-passage word on both sides; fixed padding through 20 at the indicated test values did not reduce the first or third joint counts.

One more exclusion is exact. At $h=-23$, $s=507=3\cdot13^2$ and $B\equiv1\bmod3$. R76 gives $2\parallel B$ and $sP^2\equiv-1\bmod 2B$. Hence every odd prime divisor of B is different from 3 and 13 and has $-3$ as a square, so is 1 modulo 3. But then $B\equiv2\bmod3$, a contradiction. This proves the stronger peak cost.

## 5. An explicit positive power beyond the $1/3$ floor

Return to §1, with $m=\max_{k+2\le i\le t}a_i$. We now obtain
$$
 \boxed{m\ge H/3+(H/144)^{1/5}-O(1).} \tag{4}
$$
Thus the same bound holds for the short reflected barrier and, with gap-dependent additive constant, for each failed gap in (2). We first used (1) to prove (3), so there is no dependence of that argument on (4).

We can assume $m\le H/3+H^{1/5}$. The strict leading-constant comparisons in §1 apply unchanged, giving $v=g_{l+1}=3$, $B_0=H/3+O(H^{1/5})$, and all heights from $l+2$ to t equal to $2H/9+O(H^{1/5})$. Again $u_{l+2},u_{l+3}$ are bounded and supply the two persistent primes. Thus, writing $A,B,E,D$ for the four numerators starting at l, we have $E,D\ge2H/9-O(1)$: from either state the further gain to $l+4$ is at most 6, and thereafter use the shifted barrier. Also $3\nmid E$, since the denominator retains 3.

Take $p=P_l$, $q=P_{l+1}$, the orientation e of §3 **at l**, and
$$
 d=A-B,\quad s=2B-3E,\quad r=D-E,\quad F=(eE+B)/p .
$$
Here $s>0$ by strict raw output, $d>0$, $r$ is odd, and $F$ is integral as $Bq\equiv E\bmod p$. Since $f=3F$ in (3) and $B/A\to1$, we have $4A|F|\le dE$, hence $|F|\le d/6$ by $3E<2B<2A$.

The following is the denominator-two nonvanishing argument of [R79](../../round79/r79-O/report.md) in this notation:
$$
 E\mid K=s^3(2d+s-2F)^2+96rF^4,\qquad K\ne0 . \tag{5}
$$
Indeed $b=Ap-B$, $3Bq=bp+3E$, and $E L=bpq+D$ for the next choice L since its cancellation is one. Then $(bp)^2\equiv-3BD\bmod E$. Multiplying by $F^4$, using $pF\equiv B\bmod E$ and cancelling the unit B gives
$$
 B^3(A-F)^2+3r F^4\equiv0\bmod E. \tag{6}
$$
Multiply by 32 and use $s=2B-3E$ to get the divisibility. If E is odd, K is odd. If E is even then B and F are odd and A is even. Write $t_2=v_2(E)$, $S=B-3E/2$, $V=A-F-3E/2$. If $K=0$, then $S^3 V^2+3rF^4=0$. At $t_2=1$, S is even, impossible. Otherwise $V$ and $A-F$ are odd and their squares agree modulo $2^{t_2}$; however $B^3-S^3$ has order exactly $t_2-1$, contradicting (6).

Choose an absolute constant $K_0$ large enough for the preceding bounded losses of precision and put $W=m-H/3+K_0$. Then
$$
 0<d+s/2=A-3E/2\le W,\qquad |r|\le 2W/3
$$
using $D\ge 2H/9-O(1)$, $E<2m/3$ and $r\le3$. For $x=d/W\in(0,1)$ this implies
$$
 \begin{aligned}
 E\le |K|
 &\le 32W^5(1-x)^3(1+x/6)^2 + (64/1296) W^5 x^4\\
 &\le 32W^5 .
 \end{aligned}
$$
The last step uses $(1-x)(1+x/6)\le1$ and $x^4\le x$. Now $E\ge2H/9-O(1)$ proves (4). This is a bound on an attained numerator of the original trajectory, not on the solution of an independent local menu. A relative $o(1)$ approach to the endpoint is still possible under this estimate. [power.py](power.py) replays (5) on 138 finite triples with cancellations $1,3,1$ (not requiring q prime), including all three 2-adic cases for E, and checks 77,616 instances of the envelope; the proof above does not rely on those samples.

**Boundary.** The argument concerns a conditional unbounded branch of the original process. It does not force such short falls to occur, exclude larger falls or bounded survivors, remove the rise/cancellation hypotheses, or prove termination. The computations are finite checks of necessary conditions. No Lean verification is claimed.

## Separate, cap-free cell investigation

[Long residence in the 60-cells](cell.md) works under a different hypothesis (retention of 15, no cancellation cap). It gives an inverse-forest sieve with exponent 3.15128998926 and a finite reduction to one possible cell through one million. It does not assume or imply the critical first-loss hypotheses above.

[Exact lifting](lift.md) proves that the remaining cell has genuine ordinary trajectories for every prescribed finite number of laps, with explicit seed counts and a 130-digit lower threshold for four laps. Neither conclusion settles infinite survival.

[Turning returns](return.md) removes retention of 15 for a separate denominator-counting result. Arbitrary mixtures of bounded turning excursions through high H admit at most $O_W(B^{O_{W,K}(1/\log\log H)})$ indefinitely continuing seeds in an interval of length B. This includes prime powers without a smoothness exception.

[Four-periodic heads](four.md) counts possible ordinary denominators through a ceiling of 4000, allowing changing fees. Both full censuses and the residual prime-square tests run with `./four_check.sh` (C++17 and Python 3.9+). No conclusion about an individual infinite start follows.
