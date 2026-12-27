SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R81-O | Almost-sure relative precision and the three-prime strip

**Result (paper plus exact finite computation).** Fix a reduced numerator $x$ at a fresh cut. Among odd positive denominators $b>3x$ with $(x,b)=1$, the starts which never terminate, keep *every* reduced numerator at most 400 and use at most three distinct odd primes in the union of those numerators have **upper Banach density zero**: their number in an integer interval of length $B$ is $o(B)$ uniformly in the position of the interval. No restriction on switching, fees, rise ratios, return times or period is imposed. One may exempt a fixed finite initial transient.

For profinite initial denominators the Haar-null result permits **any** finite transient. This excludes a positive-density trap in the stated strip. It does not exclude an isolated ordinary seed.

## 1. A stochastic relative precision budget

A reduced fresh row at head $x>1$ has
$$
 r\equiv x-b\pmod {2x},\quad 0<r<2x,\quad g=(r,b^2),\quad
 y=r/g,\quad b'=F(b)=b(b+r)/(xg).
$$
Indeed $n=(b+r)/x$ is the least eligible odd digit and $(r,x)=1$, so $(r,bn)=(r,b^2)$. Consecutive heads are coprime and of opposite parity. Head one terminates. Freshness persists since $b>3x$ gives $n\ge5$ and the next reciprocal threshold exceeds $n(n-2)/2>n$. See [R2-O, §1](../../round2/r2-O/report.md).

Give the initial denominator product Haar law on the prime coordinates, conditioned on parity and reducedness. Every finite itinerary is a union of congruence classes: the gap and fee decisions are finite, and each division costs only finitely many input digits. Thus the same equations define a process on this compact space, killed at termination. At an odd prime write
$$
 E=v_p(b),\quad D=v_p(b+r),\quad W=v_p(2b+r),\quad
 q=v_p(x),\quad \lambda=v_p(g),\quad E'=E+D-q-\lambda.
$$
A row is **critical at p** when $W>E$. The following version of [R9-O, §1](../../round9/r9-O/report.md) applies to almost every path rather than one adversarially selected path.

**Lemma.** For almost every infinite path, every odd prime p which occurs in infinitely many heads and has eventually bounded $\lambda$ must have infinitely many critical rows. In fact, with $C(i)$ counting critical rows before time i,
$$
 \sum_{i\ge0}\frac{(D_i-E_i)_+}{2^{C(i)}}<\infty,\qquad
 \sum_{i\ge0}\frac{q_i}{2^{C(i)}}<\infty.
$$
There is no head ceiling in this lemma.

**Proof.** Fix p and a positive integer L bounding $\lambda$ from some specified time onward. If $E\ge L$, then $q=0$ and $\lambda=\min(v_p(r),2E)\le L<2E$, so $v_p(r)=\lambda\le E$ and $D\ge\lambda$. Thus $E'\ge E$. Recurrence requires $E<L$ throughout the suffix.

Fix all other initial prime coordinates and retain only the random p-coordinate. Their later values are known given the row decisions. Maintain the current p-coordinate conditional on the observations as uniform on a full ball of depth h. Initially split into allowed residue classes if needed for reducedness. Before each row, if the ball contains zero, read E by partitioning into balls of depth $E+1$; otherwise $E<h$ is already known. For the gap read to depth q if necessary. This determines the entire gap and fee since the other coordinates are fixed and E known.

After the decisions let j be the resulting depth. If $W\ge j$ refine further by partitioning into depth $W+1$ balls with W fixed, otherwise keep the depth j. At any finite stage points of exact zero, exact derivative zero or $b=-r$ can be ignored as null. On the resulting ball of depth k,
$$
 F(z+p^k u)-F(z)=p^k u(2z+r+p^k u)/(xg).
$$
After scaling the linear coefficient is a unit and the quadratic coefficient vanishes modulo p. Successive digit lifting maps uniform measure to uniform measure on the full ball of depth
$$
 h'=\max(j,W+1)+W-q-\lambda .
$$
It is nonnegative by integrality on this ball.

At a pre-row p-ball containing zero the conditional chance of $E\ge L$ is at least $p^{-L}$. Infinitely many trials without that outcome have probability zero: avoidance through m trials has probability at most $(1-p^{-L})^m$, counting only histories reaching all the trials. We never condition this estimate on future success. Thus almost surely on the paths under consideration, eventually $h>E$ at every row. Also $h>q$: otherwise the p-head gap read would give $j=q$, $W=\lambda=0$ and $h'=0$, another zero trial. Eventually j equals h.

Set $t=h-E$, $T=t+1$. Off critical rows either $W=D<E$ or $W=E\le D$, hence $t'=t-(D-E)_+$. On critical rows $D=E$. If $W<h$ then $t'=t+W-E<2t$; if $W\ge h$ then $t'=2t+1+2J$ with $J=W-h$. In the latter case the conditional tail of J given the decision ball is $p^{-k}$ for $J\ge k$ ($k\ge0$), since 2 is a unit. Consequently
$$
 T'\le 2^{\mathbf1_{W>E}}T-(D-E)_++2J
$$
with J zero outside the latter case. The J terms discounted by $2^{-C(i)}$ sum to a finite quantity almost surely: at all times (including before the final good suffix) count trials with $h>E,\ h>q,\ W\ge h$ at the decision stage. These are recognizable trials, each a critical row, and the mean of J on each is $1/(p-1)$. Their discounted expectations sum to at most $2/(p-1)$. Earlier critical indicators are known by the refinements. Divide by $2^{C(i+1)}$ and telescope, noting that losses vanish at critical rows. Every p-head has $E=0$, $D\ge q$, giving the second sum and forcing infinitely many critical rows. Integrate over the other coordinates and take the countable union over primes, bounds and cutoffs. $\square$

**Sharpened unit test.** Suppose on a suffix $E=0$ always, every critical row has $W=1$, and between successive critical rows there are at least two p-heads. Such a suffix has probability zero when p recurs. Indeed eventually $h>E,\ h>q$ as above. Infinitely many trials with $h=1,\ W\ge1$ would almost surely have infinitely many $W\ge2$ since the conditional chance at each is $1/p$; take a countable union over avoidance cutoffs. Thus eventually the derivative consumes no refinement, and $t'=t+W-D$ throughout. A gain of one followed by losses of at least two cannot sustain positive t.

## 2. Exhaustive finite relaxation

Let $N=400$ and S be the **exact** set of recurrent odd head primes. It is nonempty since every other head is odd and exceeds one. Eventually all heads factor over $\{2\}\cup S$. For $p\in S$ put $L=\max(1,\lfloor\log_p(N-1)\rfloor)$ and $m_0=p^L$. Since $y\ge2$, $g<N$, so the preceding argument gives $E<L$ throughout the suffix. If $p^2\ge N$ then p is always a denominator unit and cannot divide a fee.

Vertices initially are rows $e=(x,y,g)$ with $2\le x,y\le N$, opposite parities, $(x,gy)=1$, $gy<2x$, g odd, $(\mathrm{sf}(g),y)=1$ and the preceding fee restriction. Here $\mathrm{sf}$ is the squarefree part modulo squares. A fee sharing a prime with y must have even order there. At consecutive rows $e,(y,z,f)$ require
$$
 -xz\,\mathrm{sf}(g)\mathrm{sf}(f)
 \quad\text{a unit square modulo }y\text{ for odd }y,\text{ or }2y\text{ for even }y.
$$
Indeed $x n^2/g+fz=y(n+n')$ with odd digits. The fee divides $n^2$ (at a common prime of b and n their orders are either equal, or the smaller is the fee order). Thus $n^2/g$ is its squarefree part times a square. Reduction modulo $2y$ and coprimality give the test; cf. [R80-O](../../round80/r80-O/four.md).

Every infinite path in a finite directed graph eventually stays in a strongly connected component (SCC) containing a cycle. Discard components not containing a head multiple of every p in S. At each observed odd prime also require at least one potentially critical row in the component, by §1. These are necessary tests, not sufficiency. After lifting, project components to their sets of directed arcs on the row labels; discard contained subsets and repeat any strict reduction. If an arc set does not shrink, that test makes no cut. Every path meeting the almost-sure conditions has a suffix in at least one retained graph. Strict recursion decreases the finite arc count.

* **Compressed prefilter.** Use square classes at each head. A row contributes the arc from the class of $yg$ at x to the class of $-x\,\mathrm{sf}(g)$ at y. At x one can replace g by its squarefree part. Enumerate $77+2926+73150=76153$ possible nonempty supports of size at most three. [mask.cpp](mask.cpp) uses Legendre symbols and residues modulo $\gcd(8,2x)$ at even x, and enumerates only squarefree fees. [audit_mask.cpp](audit_mask.cpp) independently uses literal unit squares, all fees, and a different SCC algorithm. Their complete retained support lists agree byte for byte.
* **Fixed precision.** At modulus $m=p^a$ observe $b\bmod m$. Impose the gap congruence modulo $\gcd(m,2x)$, local reducedness and parity, $xg b'=b(b+r)\bmod m$, and the bound on E whenever visible. For nonzero residues enforce $\lambda=\min(v_p(r),2E)$ at odd p. For zero retain the necessary $\gcd(g,m^2)=\gcd(r,m^2)$ and allow a critical mark. For a nonzero residue the mark is $2b+r=0\bmod p^{E+1}$. Use successively 8, each p, each larger $m_0$, then 64, repeating after a strict cut. No critical mark is required at two.
* **Adaptive precision.** For one prime at a time start with all allowed residues at the base $m_0$ (2 at two). At current modulus M set $Q=p^{v_p(xg)}$, $U=xg/Q$, $s=\gcd(2b+r,M)$. At two double s when $2b+r=M\bmod 2M$. Indeed the change in $b(b+r)$ under $b\mapsto b+Mz$ is $Mz(2b+r+Mz)$, divisible by $Ms$ including this extra factor by parity. Reject if $\min(Q,Ms)$ does not divide $b(b+r)$. The output is prescribed modulo $K=\min(p m_0,\max(1,Ms/Q))$ by division by Q and multiplication by $U^{-1}$ when $K>1$; when $K=1$ there is no output restriction. Take next modulus $\max(K,m_0)$ using every extension. Carry that modulus along each edge. Reproject and iterate as above.
* **Paired precision.** Combine 16 and then 64 with each p, and when 3 is in S combine 3 with each other p. Impose the fixed tests simultaneously, with a common row label.

The [certificate](certificate.py) retains these counts in order of support sizes 1, 2, 3: compressed $(0,216,10269)$, fixed $(0,0,58)$, adaptive $(0,0,5)$. There is one graph per remaining support. Sizes count row vertices and directed arcs.

|S|adaptive|paired|last test|
|---|---:|---:|---|
|3,53,67|26 / 41|26 / 41|53, row $(36,67,1)$|
|3,89,103|36 / 60|36 / 60|89, row $(72,103,1)$|
|3,163,173|36 / 79|36 / 79|163, row $(216,173,1)$|
|67,79,241|12 / 22|10 / 19|67 with 241|
|181,193,229|10 / 18|10 / 18|229 critical center in product|

## 3. Why the five remaining graphs fail

For each of the first three graphs use the indicated p. It is a denominator and fee unit; no head contains $p^2$. Start each possible critical row at the exact center $-r/2$ modulo $p^{2w}$, for $w=1,2$. If $W\ge w$, the first output agrees with that of this center to precision $2w$ by completing the square. Every nonhit keeps this precision or more; every p-head must satisfy $b+r=0\bmod p$ and costs one digit. Reject nonunit outputs while at least one digit remains. Check through the $2w$-th hit, including its input congruence. No cycle avoids p in these graphs.

At $w=2$ no center reaches the fourth hit. At $w=1$ only the displayed row reaches the second, and no further critical residue occurs on such a path before that second hit. These statements are rechecked with exact rational center iteration, without modular precision propagation, in [audit.py](audit.py). By the sharpened test of §1 all three graphs have probability zero.

For the fourth graph, simultaneously observing residues at 67 and 241 leaves no admissible SCC. For the fifth use moduli $193,229,181,128$ together. One component remains with 9529 vertices and 51192 arcs. The six vertices critical at 229 prescribe their next denominator modulo $229^2$ by the same square completion. Propagate this value through the projected graph up to the next 229-head and require the resulting post-hit residue modulo 229 in a successor. Among 86 visited (vertex, residue) pairs no such step succeeds. An infinite walk avoiding a later 229-head cannot witness the prescribed recurrence. This eliminates the last component.

## 4. Return to ordinary starts and reproducibility

The profinite event with an eventual ceiling and eventual support restriction is null by the lemma and computation, taking the countable union over start times and finite union over recurrent supports. For the ordinary assertion let $A_k$ require the restrictions and survival through k rows. Each is periodic as a condition on the initial b on the fresh half-line. Its upper Banach density is its Haar measure with parity and coprimality imposed (using unconditioned Haar for this equality). The $A_k$ decrease to a null set, so the upper Banach density of the intersection is at most $\inf_k\mu(A_k)=0$. The same works after a fixed number of exempt rows. A countable union over arbitrary transient lengths does **not** give the ordinary density conclusion.

Run [full_check.sh](full_check.sh) with C++17 and Python 3.9+ (assertions enabled). It compiles both prefilters, compares the full lists, runs the rational tests plus original-fraction samples against both local relaxations, then runs the exhaustive projections and final checks. Sample tests are diagnostic, not the proof of coverage. No nonstandard packages or external data are needed.

**Scope.** This is a paper argument with finite computation, not kernel verification. No infinite integer trajectory is inferred from a local graph or finite rational simulation. The original problem still requires handling isolated ordinary seeds, larger or changing supports, and unbounded heights.

