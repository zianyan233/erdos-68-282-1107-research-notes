SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R80-O | Long residence in the 60-cells: the exact six words and inverse forests

This is separate from [the first-loss calculation](report.md). Work on **any** segment of the original fresh reduced odd greedy trajectory, all rises $\le3$, all numerators $a_i\ge128$, all denominators $b_i$ divisible by 15. **No cancellation cap or unboundedness assumption.** Write N for the number of states, not jumps.

Group consecutive states by
$$
 T=60\left\lfloor\frac{\mu_i-8}{60}\right\rfloor,
 \qquad \mu_i=\min_{s\le j\le i}a_j
$$
where s starts the segment. The following are necessary conditions, not constructions.

* Except for at most $X(\log X)^{-w+o(1)}$ possible T in **any interval of length X**, each group has at most 76 states. Here
  $w=3.15128998926\ldots$ is the explicit rational in §4.
* For $120\le T\le10^6$, every group has at most **124** states, with the sole possible exception $T=684060$. In that cell every sufficiently interior lap of a group of at least 141 states has the word
  $53,56,59,62,61,62,59,56,53$ after subtracting T. Thus an infinite such segment with first numerator below 684068 is impossible; with first numerator $\le10^6$ it would eventually use this one word in this one cell.
* In particular on a segment of the stated kind avoiding the exceptional cells the numerator falls at least $(60/76)N-179$, or $(60/124)N-179$ in the explicit finite test excluding 684060.

These are not bounds on time spent inside an exceptional cell. Nor do the hypotheses justify assuming 15 stays in the denominator on an arbitrary survivor.

## 1. Width and graph

Every group has $T\ge120$ and lies in $[T+8,T+68]$. The lower bound is immediate. At entry $\mu_i=a_i\le T+67$. To first exceed $T+68$ one must cross $R=T+70$ and $R-1$, both forbidden, hence jump $R-2\to R+1$. The preceding row exists, and the prior jump must be $-1,1$ or 3: these short steps have cancellation one by $g_i a_{i+1}<2a_i$ and odd $g_i$, so their signed changes are odd. The levels $R-1,R-5$ are forbidden; incoming $+1$ is impossible at $4\mid R-2$ by the doubled congruence below. This proves the width assertion. Within the group **all** steps are uncancelled since $3(T+8)>2(T+68)$. As T decreases by at least 60 between groups and the last running minimum is at least $a_{\rm end}-60$, the number of groups is at most $(a_s-a_{\rm end}+179)/60$.

At center Y with incoming and outgoing jumps U,V and previous choice d use [R58 (2)](../../round58/r58-O/report.md):
$$
 V\equiv U d^2\pmod{2Y}.
$$
Both jumps are units at Y by adjacent coprimality. On the offsets 8 through 68 coprime to 15, take the 308 ordered pairs $(x,y)$ of odd difference $y-x\le3$. Link $(x,y)\to(y,z)$ when $U=y-x,V=z-y$ satisfy
$U\equiv V\bmod\gcd(2Y,8)$, and, when $|UV|$ is supported on $3,5,7$, the Jacobi symbol $(UV/Y_{\rm odd})$ is one. Here $Y=T+y$. As in [the gap test](report.md), the tests depend only on $T\bmod840$: when Y is even the product is 1 modulo 4, and if $8\mid Y$ it is 1 modulo 8. No test is imposed on other prime factors at this stage.

Delete vertices without predecessor or successor simultaneously. In at most 26 rounds all fourteen classes give the same 15 vertices, with exactly the two-jump edges of the six periodic continuations below. In fact 53 occurs as first coordinate once every eight vertices and on returning to 53 **any** of the six may be tried in this graph:
$$
 W_j=(53,56,59,62,61,a,b,c,53).
$$

|j|$(a,b,c)$|centers with nonsquare $UV$ (offsets)|
|---|---|---|
|0|62,59,56|53,61,62|
|1|62,59,58|53,58,59,61,62|
|2|64,59,56|53,59,61,62,64|
|3|64,59,58|53,58,59,61,62,64|
|4|64,67,56|53,56,61,62,67|
|5|64,67,58|53,58,61,62,67|

A group of n states has $n-1$ pair vertices. Remove 26 at either end, skip at most seven vertices to a first coordinate 53. There are at least L full laps **plus the following $53\to56$** whenever $n\ge61+8L$. This is a guarantee on one actual path; the pruning need not identify all feasible finite extensions. [Graph computation](cell.py) and [independent direction-by-direction reconstruction](cell_reverse.py).

## 2. Movable denominator and explicit range

For modulus m record the actual denominator residue b at a 53 boundary, **not** a free choice of separate row residues. For a step between actual heights x and y try
$$
 x d=b+y,\qquad b'=bd\pmod m,\qquad (x,b,m)=(y,b',m)=1 .
$$
No division by a nonunit is allowed. Compose through each lap to make labelled arcs $b\to b'$. For $m=7,49,11,13$, three rounds deleting arcs without an incoming or outgoing continuation suffice. An arc at least three other laps from either end survives. Include bridges, not just recurrent arcs. The numbers of completely dead classes of $T\bmod m$ are $2,28,4,2$, respectively. For $m=7$ the retained alphabets, in order from 0 through 6, are
$$
 0,\quad 04,\quad \varnothing,\quad \varnothing,\quad 45,\quad 024,\quad 01.
$$
In particular label 3 never occurs this far inside a group. [Forward calculation](cycle_probe.py), [backward lifting plus closure](cell_reverse.py).

Apply the last three moduli to $T=120,180,\ldots,\le10^6$. Also at each center test that $UV$ is a nonzero square at **every odd prime** dividing $T+y$. This leaves 836 nonempty menus. For an ordered pair of labels concatenate the two words with the common 53 written only once. For every two consecutive visits to the same offset h with both outgoing steps given, and each $p>13$ dividing $T+h$, compute backwards between visits. At the later visit $b$ is forced to be minus the next offset relative to h. If x and y are two successive heights **relative to h** then the previous denominator v obeys
$$
 v^2+yv-x b=0\pmod p.
$$
Work back to the state *after* the earlier visit. Intermediate x are nonzero since $p>14$; every intervening denominator must be nonzero since it divides the later one. The remaining pairs are:

|T|pairs|
|---:|---|
|56040|40, 00|
|482040|01, 00|
|684060|01, 00|
|786000|00|

Lifting the entire pair by the displayed row equations modulo 128 with **odd denominators throughout** leaves only 00 and 01 at 684060. Furthermore 0001 there fails: $684060+58=2\cdot342059$, and the same backwards test from its sole 58 to the initial 53 has no solution at 342059. This time include the first 53 in the inverse calculation.

Thus eight full laps guarantee at least two consecutive interior labels, giving the cutoff $61+8\cdot8=125$. Ten guarantee four interior labels, therefore only zeros throughout those interior laps: only the last could be 1, and its three predecessors then give 0001. We discard **three full laps from each end** for the denominator menus. On an infinite segment the running minimum, a positive integer, eventually stabilizes, so arbitrarily long prefixes give the infinite assertion. [Forward modular search](cell_search.py) and [independent finite audit](index_audit.py), the latter checking depth three directly, using a factor sieve, solving for the *choices* backwards via quadratic-extension arithmetic, and lifting parity backwards.

## 3. A fixed inverse-forest test

For the interval estimate use an actual complete word or two, not a hypothetical periodic orbit. At $p\mid T+h$ write a branch $(z;a_0,\ldots,a_d)$ for prescribed denominator z at relative height $a_0$, with successive earlier heights $a_1,\ldots,a_d$ all nonzero. Inverting one step from a parent b requires a child v with
$$
 v(v+a_{i-1})=a_i b.
$$
At a hit of h we start with $a_0=0$ and z equal to minus the following displacement. Rational splits can be expanded before the test, leaving a forest of possible branches. A required inverse is possible only when at least one branch has a leaf over $\mathbb F_p$. Bad primes of each fixed tree are always omitted.

**Full-tree criterion.** For every branch take the d rational numbers
$$
 D_i=\prod_{b\ {\rm at\ depth}\ i-1}(a_{i-1}^2+4a_i b),\qquad 1\le i\le d .
$$
If all these numbers for a forest are jointly independent modulo rational squares then its splitting field has the full direct product of binary-tree automorphism groups.

Indeed, adjoining one layer of one tree at a time, suppose the previously built trees have their full groups. A relation among the new discriminants modulo squares of the preceding field would give a nonzero invariant subspace of the binary permutation module on the parents. A finite 2-group acting on a nonzero binary vector space has a nonzero fixed vector (count the orbits), and its action here is transitive on the parents of the active tree. Thus the all-ones vector would be a relation and $D_i$ a square in the preceding field. But the only rational classes becoming squares there are generated by the earlier D's. They are independent, have square roots already there, and exhaust the possible quadratic characters: each bottom layer adds at most one binary character, since on the kernel of independent bottom flips a character must be invariant under the transitive parent permutations. This proves the exhaustion by induction on the sum of depths. The new discriminants are therefore independent, so adjoining their square roots has full degree and gives all bottom flips. This proves the criterion, including absence of collapsed branches.

For a uniform automorphism of a full depth-d tree let $q_d$ be the probability of **no fixed leaf**. Then
$$
 q_0=0,\qquad q_{d+1}=(1+q_d^2)/2
$$
by the root swap. Different trees of a full forest give independent tests. At all primes of good reduction, existence of a leaf is the presence of a Frobenius-fixed leaf. The [Chebotarev density theorem, MIT 18.785 Theorem 28.9](https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf#page=6) therefore gives the calculated forbidden prime density. Only **fixed** fields occur. Dirichlet density suffices: in the reciprocal sum through z replace $1/p$ by $p^{-1-1/\log z}$ and extend to all primes, with $O(1)$ error by the Chebyshev bound on $\pi(t)$ on both sides of z.

## 4. The exponent

A group of at least 77 states supplies two full laps with the following 53 departure. If either lap is nonzero, number its positions 0 through 8 and use the preceding three steps at the following positions:
$$
 1:\{3,4,6,7,8\},\quad 2:\{3,4,5,6,8\},\quad 3:\{3,4,5,6,7,8\},
 \qquad 4,5:\{3,4,6,7,8\}.
$$
In each row the centers are distinct and every individual depth-three tree has independent $D_1,D_2,D_3$. This gives weight at least $5q_3=445/128$.

Otherwise the two laps are 00. Number the positions 0 to 16, with the following 56 also given. In each table row **one** listed branch must work. For 59 both rows are required, and the independence criterion is checked on their union. No independence between different centers is assumed.

|offset|position|branches $(z;a_0,\ldots,a_d)$|joint rank at offset|
|---|---:|---|---:|
|53|16|$(-3;0,3,6,9,8,9,6,3)$|7|
|56|15|$(-3;3,6,5,6),\ (-6;6,5,6),\ (3;6,5,6,3)$|8|
|59|10|$(-3;-6,-3),\ (6;-6,-3),\ (3;-3,-6)$|7|
|59|14|$(-3;3,2,3),\ (3;3,2,3)$|same|
|61|12|$(-1;0,1,-2,-5,-8,-5,-2,1)$|7|
|62|11|$(1;0,-3,-6,-9,-6)$|4|

For example, at 56 the forced denominator 3 has predecessors $\pm3$ at relative 3. The positive predecessor gives $-6,3$ at relative 6, while the negative one begins the first branch. The depths in the table can stop early; no independence is asserted at the next layer. [Exact rational-product tests](cell_tree.py) check every nonempty subproduct. [Independent polynomial audit](tree_audit.py) expands monic parent polynomials over the integers, obtains full binary sign rank at primes through 53 and checks the split branches. Thus the total is at least
$$
 \boxed{w=2q_7+q_4+q_3^2 q_2+1-(1-q_1^3)(1-q_2^2)
       =3.15128998926\ldots.}
$$

Finally fix one pattern. At a good prime $p>14$ each failed center h prohibits $T\equiv-h\bmod p$; these are distinct even if the corresponding fields are the same. With $f(p)\le6$ their number, the sum $S=\sum_{p\le z} f(p)/p$ is at least $(w+o(1))\log\log z$. Take the next even K above $100\log\log X$ and $z=X^{1/(4K)}$. Upper Bonferroni through K, counting squarefree CRT intersections in an arbitrary interval of length X, gives at most
$$
 X\left(e^{-S}+\sum_{j>K}S^j/j!\right)+O(6^K z^K).
$$
The tail is negligible by $S\le(6+o(1))\log\log X$ and the error is $X^{1/4+o(1)}$. There are finitely many patterns, proving the stated bound. The stronger nonzero-lap exponent holds whenever such a full lap and its next departure are present in the core.

**Boundary.** The explicit survivor of the necessary tests is not known to have a positive integer denominator surviving indefinitely. The sieve counts cell addresses, not visits with multiplicity. It gives no contradiction for a trajectory remaining indefinitely in a single exceptional cell.

[Exact lifting sequel](lift.md): the exception actually has genuine finite words of all lengths. The marked three-lap minimum is a 130-digit integer. Infinite continuation remains unresolved.
