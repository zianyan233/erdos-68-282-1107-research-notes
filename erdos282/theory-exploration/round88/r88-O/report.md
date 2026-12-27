SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R88-O | Three odd primes: a height bound and a genuine finite escape family

**Scope.** Work on finite segments of the original fresh reduced odd greedy iteration, with heads (reduced numerators) above one. Assume:

* all cancellation factors on the segment are odd squares (in particular, they may all be one);
* at most three distinct odd primes occur in the heads in total;
* every odd head contains **at least two distinct** primes.

There is no period, denominator bound, head ceiling or assumption of monotonicity. Write $S$ for the actual union of odd head primes.

**Upper bound (paper plus finite check).** Every head is $<2^{72}$ times the first unless all three of the following hold:

1. $S$ has exactly three primes, one each in the classes $1,3,5\bmod8$;
2. neither 3 nor 5 itself belongs to S;
3. a denominator divisible by three occurs in the segment.

**Lower construction (paper plus finite check).** For the fixed $S=\{11,13,17\}$ and the fixed first head $2^{80}$ there is one infinite prescribed head word, reaching $2^{80+L}$ after $4L$ rows for every $L\ge1$, for which **every finite prefix** is realized by an ordinary positive odd denominator, with no cancellation and with both required odd primes present in every odd head. The denominator for $4L$ rows can be chosen of bit length at most $2L^2+O(L)$. Thus a uniform finite excursion bound, even one depending on S and the initial head, is impossible in the exceptional regime. The construction also gives an unbounded profinite path.

**This does not give one ordinary denominator for the infinite word.** Neither the upper bound nor the finite construction settles universal termination. The two-prime result [R83-O](../../round83/r83-O/report.md) had no square-fee or mixed-head hypothesis; those are substantial restrictions here.

## 1. A four-head support obstruction

Write $A,B,C,D$ for four consecutive heads with A,C even and B,D odd. Either temporal orientation is allowed. At every interior head y the negative product of its neighbors is a unit square at all odd primes dividing y. At an even y the negative product is also 1 modulo 4, and modulo eight if $4\mid y$. These are [R82-O §1](../../round82/r82-O/report.md) with square fees; adjacent heads are coprime. Write $\mathrm{sf}$ for squarefree part modulo squares.

**Lemma.** The following three conditions cannot hold together:

* Every prime of $\mathrm{sf}(D)$ divides B.
* Every odd prime of $\mathrm{sf}(A)$ divides C.
* $v_2(A)\equiv v_2(C)\bmod2$ or $4\mid C$.

Indeed put $U=\mathrm{sf}(BD)$. The test at B gives $(-AC/U)=1$ in Jacobi notation: every prime of U divides B. One must not use the unsimplified denominator BD since D could share a prime with A. By the test at C, $U=3\bmod4$. For every odd prime t of $\mathrm{sf}(AC)$ one has $(-U/t)=1$, hence $(t/U)=1$ by reciprocity. If 2 occurs in $\mathrm{sf}(AC)$ then $4\mid C$, so $U=7\bmod8$ and $(2/U)=1$. This gives $(AC/U)=1$ but $(-AC/U)=1$, impossible since $(-1/U)=-1$.

The lemma uses **both** local tests at once. It is not an assertion that the two prime supports must change at every step.

## 2. Pure and nonpure even heads

Call an even head pure if it is a power of two. Consider even heads flanked on both sides by odd heads in the segment. At a nonpure even head each odd neighbor must have exactly two of the three primes, the same two, and the even head must have the remaining prime r as its only odd prime. Two consecutive such flanked even heads cannot both be nonpure. Indeed they would have the same odd prime, since they share an odd neighbor. Take for C either one divisible by four if possible, otherwise either one. The preceding lemma applies to A the other, B the shared neighbor, and D the other neighbor of C, a contradiction.

Thus between consecutive flanked pure heads there are two possible bridges:

* a single bridge $2^u,X,2^v$;
* an extended bridge $2^u,X,Y,X',2^v$ with Y nonpure.

For an extended bridge, use the lemma with $A=2^u,C=Y$ and then with $A=2^v,C=Y$ in reverse. The odd supports agree and A is pure. Hence necessarily
$$
                  Y=2r^b,\quad b\ge1,\qquad u,v\ \text{even}.          \tag{1}
$$
At X and $X'$ it follows that $-2r^b$ is square at each of the other two primes p,q. Also
$$
                             XX'=3\bmod8.                              \tag{2}
$$
Indeed the test at Y gives $XX'=3\bmod4$ and $(-XX'/r)=1$, so $(r/XX')=1$ by reciprocity. Multiplying the two odd-center tests against X and $X'$ gives $(-2/XX')=1$, proving (2). Thus the two contacts are either both in $A_*=\{1,3\}$ or both in $B_*=\{5,7\}$ modulo eight. The same assertion is automatic for a single bridge.

For a single bridge, if $u,v$ have the same parity, every prime of X is $1\bmod4$, so $X=1$ or 5 modulo eight. If their parities differ, every prime of X is 1 or 3 modulo eight by the $-2$ test, so $X=1$ or 3 modulo eight. The growth per row is strictly less than two, more precisely the ratio multiplied by the fee is below two. Consequently a single bridge has $v-u\le1$, and on an extended bridge $v-u\le2$ by (1).

At an interior flanked pure head (another flanked pure head on either side) the exponent is at least three, since the next odd head is at least 15 and less than twice the pure head. Thus the two incident odd contacts have product 7 modulo eight. In particular the two bridge classes $A_*,B_*$ alternate.

## 3. Crossing a level

Number the flanked pure heads in order; discard the first and last, leaving the interior list. If an exponent in this list is odd, both incident bridges are single by (1), and the two contacts must be 3 and 5 modulo eight, since 7 is unavailable on a single bridge. The 3-contact uses only primes 1 or 3 modulo eight with at least one 3-class prime. The 5-contact uses only 1 or 5 with at least one 5-class prime. Each uses at least two primes and there are at most three, so the overlap forces precisely $S\bmod8=\{1,3,5\}$ with three distinct primes. Each contact uses its two allowed primes.

Consider a level h for which the first exponent of the interior list is at most $2h$ and the last at least $2h+2$. Take the first passage to exponent $\ge 2h+2$ and the last exponent $\le2h$ before it. If the intervening passage is not a single extended bridge increasing from $2h$ to $2h+2$, it must go through exponent $2h+1$. All incident bridges there are single. Hence, writing $D=2^{2h+1}$, the passage must be
$$
                 D/2,\ X_3,\ D,\ X_5,\ D,\ X'_3,\ 2D .                 \tag{3}
$$
Indeed the rising bridges are parity-changing and give residue 3 at the odd contacts, the flat ones require residue 5, and two consecutive flats are impossible. All six fees are one because every single bridge in (3) is nondecreasing and its fee product is a square below four.

The middle two rows force the denominator into zero modulo three. Both D and $X_5$ are units there. Divide both head and denominator by D in the residue field. For $1,t,1$ with $t\ne0$, an initial s goes to $w=s(s+t)$ and then $w(w+1)/t$, which is always zero modulo three. Thus a denominator multiple of three occurs. If $3\in S$, then $3\mid X'_3$, impossible by reduction after the next unit-fee row.

If $5\in S$, then $5\mid X_5$. Work modulo five dividing by $D/2$. The first five heads in (3) reduce to $1,t,2,0,2$, with $t\ne0$. For an initial denominator s the first two successors are $w=s(s+t)$ and $z=w(w+2)/t$. The next denominator is $z^2/2$, which must be $-2$ at the zero head. No $s,t\bmod5$ with $t\ne0$ give $z^2=-4$ (twenty cases in [audit.py](audit.py)). These maps follow from $x n=b+y,\ b'=bn$ before division in a residue field; no division at the zero head was used.

Consequently, if **any** of the three escape conditions in the theorem fails, every indicated level h has a crossing by an extended bridge with a marker satisfying
$$
                             4^h<2r^b<4^{h+1}.                        \tag{4}
$$
Both bounds follow from the two-row size bounds on each side of Y. It remains to show that such markers cannot fill 28 consecutive bins.

## 4. The finite marker count

Assume 28 consecutive bins must be filled. Extended bridges exist, so S has three primes. For each r in S, write p,q for the others. Permit parity e of b in (4) only if
$$
 \begin{split}
  3&\in G_r=\{1,p,q,pq\}\pmod8,\\
  (r/p)^e&=(-2/p),\qquad (r/q)^e=(-2/q).
 \end{split}                                                         \tag{5}
$$
These are necessary by (1),(2); $G_r$ is the group of possible odd contact residues. For a $B_*$ extended bridge also $5\in G_r$, since its two contacts have product 3 and both are in $\{5,7\}$.

First suppose no r permitting any e also has $5\in G_r$. If the classes of S are not $\{1,3,5\}$, all interior pure exponents are even by §3. There can be at most one single bridge among them: its odd contact is 1 modulo four, and after it the first contact of the next bridge is 3 modulo four. Each extended bridge has opposite contacts modulo four by (2), so every successive extended bridge preserves this starting residue 3 until the next single, which is therefore impossible. But with no $B_*$ extended bridge, no two extended bridges can be consecutive by class alternation. This cannot fill 28 bins. For classes $\{1,3,5\}$, (5) and absence of an eligible $B_*$ slot leave only r of class 5: for class 1 the other two generate the whole group, and for class 3 the others do not generate 3. A single progression of ratio at least five cannot fill 28 bins since $5^{27}>4^{28}$.

In all other cases we use the following small finite check.

1. Enumerate the twenty multisets of three classes modulo eight and all eight choices of the three Legendre signs in one orientation. Fill the reverse directions by reciprocity and use (5). Keep assignments admitting some r with a permitted parity and $5\in G_r$. There are at most two active slots, and a slot permitting both parities has class 7. See [profiles.py](profiles.py). One allowed parity gives a geometric progression of ratio $r^2$; two give one of ratio r. Thus all ratios are at least seven.
2. If one ratio is at least 256 it accounts for at most seven points in 28 consecutive half-open bins (ratio $4^{28}$ overall), since $256^7=4^{28}$. The other contributes at most twenty since $7^{20}>4^{28}$. If both ratios are below 256 enumerate the actual primes in the active slots. For a slot with an allowed odd exponent also check that $-2r$ is square at the other assigned prime. No restrictions on a remaining inactive prime are needed. The overcount [bins.py](bins.py) leaves 22 unordered pairs of ratios.
3. For each ratio g, extend its geometric progression in both directions and scale the first tested lower endpoint to one. The first point in $[1,\infty)$ lies at some $x\in[1,g)$. The occupied bins of $xg^j$ for $j\ge0$ change only when x reaches a rational threshold $4^h/g^j$. [exact_bins.py](exact_bins.py) sweeps those thresholds in exact order, including all bins up to the first 28. Each change removes one occupied bin and adds the next since $g>4$. There are no simultaneous changes for the same progression since g is odd. Testing all pairs of masks, even allowing independent phases, gives at most 23 consecutive covered bins, attained in this relaxation by the ratios 7 and 9. [audit.py](audit.py) separately enumerates the signed classes and enlarges possible masks on a grid of spacing $1/256$ in $\log_4 x$, with exact integer powers. It too excludes coverage of all 28 bins.

This proves the marker claim. If the first and last interior exponents are u,v, at most 27 complete levels lie between them. Hence $\lfloor v/2\rfloor-\lceil u/2\rceil\le27$, so $v-u\le56$. At each end of the full segment it costs at most two rows to reach a flanked even head, at most two more to reach a flanked pure head, and at most four more to reach the next flanked pure head. If there are fewer than three flanked pure heads the entire segment has at most twelve rows, by isolation of nonpure heads. Otherwise the endpoint ratio is strictly below $2^{8+56+8}$. Applying this to prefixes gives the stated uniform upper bound: failure of any escape condition on the whole segment persists on every prefix, since a three-prime subset equal in size to S must be S.

## 5. A single infinite word with all finite prefixes realized

For each integer $u\ge80$, put $D=2^u$ and prescribe the four-row passage
$$
           D,\ P=17^a11^b,\ 2D,\ Q=17^c13^d,\ 2D ,                    \tag{6}
$$
with $a,c\ge1$, $b,d$ positive odd. Require
$$
 \begin{array}{lll}
 D<P<2D, & P/D\bmod13\in\{3,5,8,10\},\\
 D<Q<4D, & Q/(2D)\bmod11\in\{2,3,8,9\}.
 \end{array}                                                         \tag{7}
$$
These give the exact raw-gap inequalities and the two finite-field tests below. The residue classes of P,Q modulo eight are 3,5 respectively.

**Every level is available.** [witness.py](witness.py) finds allowed exponents by scanning the finite ranges $1\le a,c<50,\ 1\le b,d\le59$ (b,d odd) for P at $80\le u\le149$ and Q at $80\le u\le175$. Continue independently by these two multiplier pairs:
$$
\begin{array}{c|c|cc}
 &K&L&H\\ \hline
 P&70&17^{17}&17^2 11^{18}\\
 Q&96&17^{14}13^{10}&13^{26}
\end{array}
$$
In each line $L<2^K<H<wL$ for the interval width $w=2,4$ respectively, and $L,H$ are both $2^K$ modulo the tested prime. These are integer comparisons. For a point at ratio $z\in(1,w)$ to D, at least one of $zL/2^K,zH/2^K$ remains in $(1,w)$ since $H<wL$. This proves (7) by induction, preserving the parities. Fix one such choice at each level.

### Local inverse construction

At a prime from $\{2,11,13,17\}$ seek unit denominators in its integer ring, going backwards on each row $x\to y$ by
$$
                         b(b+y)=x b'.                                \tag{8}
$$
At an odd prime dividing x the unit root $b=-y$ modulo that prime is simple. Thus every prescribed unit output admits a unit input with that residue, by successive lifting. On intermediate rows with x a unit we exhibit chains of unit residues with all inverse roots simple; hence the chain lifts backwards for any endpoint with the prescribed residue.

* At 17 every odd head is divisible by 17, with a single power of two between such heads. At that power $D_0$, the unit b must solve $b^2=-D_0D_1\bmod17$ where $D_1$ follows the next odd head. Since $D_1/D_0=1$ or 2 and $-1,-2$ are squares modulo 17, a simple root exists.
* At 11 and 13 the respective zero heads are P and Q. Divide heads and denominators by the initial power of two of a gap, so the residue pattern reads $1,t,k,0,ak$ at that prime. For 11 use $(a,k)=(2,1)$ and $t=Q/(2D)$; for 13 use $(a,k)=(1,2)$ and $t=P/D$. The use of a here is local and distinct from the exponent in (6). Seek
$$
      s\ne0,\quad w=s(s+t)\ne0,\quad z=w(w+k)/t,\quad
      z^2=-a k^2,\quad (2s+t)(2w+k)\ne0 .
$$
Then the denominator at the zero head is $z^2/k=-ak$ as required. The allowed t's in (7) have these explicit witnesses $(s,w,z)$ in increasing order of t:
$$
 \begin{array}{c|cccc}
 11 &(7,8,3)&(10,9,8)&(10,4,8)&(9,8,8)\\
 13 &(7,5,3)&(11,7,10)&(3,7,3)&(10,5,10).
 \end{array}
$$
The partial gap at the left endpoint just uses a suffix of one of these chains, or at 11 starts at $1,0,2$ and uses $s^2=-2$. A partial right gap may be completed through the next zero head and its successor before restricting back.
* At two, an even-to-odd row has a simple odd input root in (8). If an odd-to-even row $X\to D_0$ precedes $D_0\to X'$, then $b'\equiv-X'\bmod8$. Completing the square on the first row gives
$$
               (b+D_0/2)^2=X b'+D_0^2/4=1\bmod8
$$
because $XX'=7\bmod8$. Every such dyadic unit has an odd square root by successive lifting (at precision $2^h$, $h\ge3$, adding $2^{h-1}$ toggles the next square bit). The last row can again be extended or an odd input chosen directly.

Thus every finite word (6) has local unit solutions simultaneously at all four primes. This uses the actual denominator equations, not just the turn signs.

### Ordinary realization and its limit

For a finite word $x_0,\ldots,x_n$, choose an ordinary b agreeing with the four initial local denominators by CRT modulo
$$
                   M=8\cdot11\cdot13\cdot17\prod_{i<n}x_i.
$$
Take $3x_0<b\le 3x_0+M$. Inductively at row i the congruence is still available modulo $M/\prod_{j<i}x_j$ at the four primes, since (8) loses at most the input order of $x_i$. Thus $n_i=(b_i+x_{i+1})/x_i$ is an **odd integer** and the denominators $b_{i+1}=b_i n_i$ remain units at all four primes. There is no reduction since every prime of $x_{i+1}$ is in this set. The raw gap lies strictly between zero and $2x_i$, so this is exactly the least admissible odd digit. Freshness persists by the usual row inequality. Summing the four input bit sizes in each level gives $\log_2 M=2L^2+O(L)$ for L levels.

By compactness at the four primes the nested nonempty closed sets of initial coordinates realizing prefixes have an intersection. At other primes arbitrary integral coordinates suffice, since no other prime divides a head. This is the claimed profinite path, not an ordinary positive integer. [witness.py](witness.py) builds a two-level ordinary start and checks all eight rows by exact integer arithmetic (last denominator: 149008 bits). It also constructs the 16-level CRT seed (5647 bits) without expanding its full orbit. [audit.py](audit.py) verifies the two levels by rational subtraction and checks all 64 rows of the latter via forward finite precision.

Run `python3 -B exact_bins.py`, `python3 -B witness.py`, `python3 -B audit.py` in this directory. The finite tests enter at the exact points identified above; all remaining arguments are elementary. The ability to vary the input denominator with the requested length is exactly why this is not a counterexample to the original question.

