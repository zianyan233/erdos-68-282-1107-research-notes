SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R94-O | Two odd primes and square fees force a single eight-row form

**Theorem.** Consider an infinite fresh reduced odd greedy tail on which the reduced numerators (heads) exceed one, at most two different odd primes occur in all heads together, and every fee (cancellation factor) is a square. No ceiling, monotonicity or period is assumed. Then from some cut onwards the word is, up to cyclic shift,
$$
             \boxed{D,\ P,\ 2D,\ Q,\ 2D,\ P,\ D,\ Q\quad\text{repeated}}           \tag{1}
$$
with all fees one, where
$$
 \begin{gathered}
 D=2^u,\quad u\ge3,\qquad D<P,Q<2D,\\
 P=p^a,\quad Q=q^b,\quad a,b\text{ odd positive},\\
 p\equiv3\bmod8,\quad p\ge11,\qquad q\equiv5\bmod8,\quad q\ge13 .
 \end{gathered}                                                                    \tag{2}
$$
This is a necessary form, not a claim that all of these words admit even a profinite path. The qualitative conclusion also applies after discarding any finite initial transient if the hypotheses hold from then onwards.

**Quantitative consequence.** For a fixed initial head A require the hypotheses from the start. In **any B consecutive integers**, at most
$$
                                      O_A(B^{2/5})                                  \tag{3}
$$
ordinary initial denominators can survive forever under these restrictions. The implied constant is uniform over all prime pairs, all lengths of the transient before (1), and the position of the interval. No minimum time before orbit regularization is assumed. If the support $\{11,13\}$ is excluded, $2/5$ may be replaced by $2/7$.

The proof uses the [two-level bound of R83-O](../../round83/r83-O/report.md), the [four-head test of R88-O](../../round88/r88-O/report.md), and a local covering estimate that permits critical rows during a transient. It does not depend on finite graph computations. Word (1) includes the old low word with $D=8,P=11,Q=13$. No individual infinite ordinary denominator is settled.

## 1. Local tests and a recurrent strip

Write $x\xrightarrow{g}y$ for a row. With input denominator b,
$$
 0<gy<2x,\qquad b'=\frac{b(b+gy)}{gx}.
$$
Neighboring heads are coprime and of opposite parity. Since the fees are odd squares, at every interior head y the negative product of its neighbors is a unit square at all odd primes dividing y. If y is even, that product (with the minus sign) is $1\bmod4$, and $1\bmod8$ when $4\mid y$. These are [R82-O §1](../../round82/r82-O/report.md). We call $2^v$ pure.

By R83-O heights are bounded by $576A$ and pure exponents can gain at most two between any two pure positions in order. We show below that pure heads occur with bounded gaps. Thereafter, on discarding finitely many positions, every remaining pure exponent recurs infinitely often and their spread is at most two. In particular if pure D and $D'$ occur there then
$$
                                1/4\le D'/D\le4 .                              \tag{4}
$$

Here is the form of the four-head test we need. For even, odd, even, odd consecutive heads $U,X,V,Z$ in **either** temporal orientation, suppose the prime support of Z is contained in that of X, and the odd support of U is contained in that of V. Then $v_2(V)=1$ and $v_2(U)$ is even. Indeed the contrary is exactly the obstruction of R88-O §1, whose weaker squarefree-support hypotheses are then satisfied.

Every nonpure even head has form $V=2^c q^d$ and its two odd neighbors are powers of the other prime p, by coprimality. Two successive even heads cannot both be nonpure: the shared odd neighbor forces the same q, and we can orient the test to put a multiple of four at V if there is one, otherwise both have order one. This proves the asserted frequency of pure heads. It also shows that between two successive pure heads there is either a **single bridge** $D,X,D'$ or an **extended bridge**
$$
                    D,\ X=p^a,\ V=2q^d,\ Z=p^{a'},\ D'.                      \tag{5}
$$
In (5) the four-head test in both directions forces the displayed order one and even exponents of both pure endpoints.

At V in (5) we have $XZ\equiv3\bmod4$ and $(-p/q)=1$, so $a+a'$ is odd and $p\equiv3\bmod4$. By reciprocity $(q/p)=1$. At X the negative product test says $(-2q^d/p)=1$ since D is a square. Thus $p\equiv3\bmod8$. In particular the two odd contacts of (5) have residues 1 and 3 modulo eight in some order.

## 2. Elimination of recurrent extended bridges

Work on the recurrent strip (4).

Suppose (5) occurs with $p>3$. Then $p\ge11$, and the two-row bound $Z<4X$ with the distinct powers implies $Z\le X/p$. Hence $D'/D<4/p$. By (4) this requires $p=11$ and $D'=D/4$. If q is 1 or 3 modulo eight, **all** odd heads have residues 1 or 3, impossible at either pure endpoint of (5), each divisible by four. Thus q is 5 or 7 modulo eight. Any extended bridge then goes down by the same argument as above. To return from $D/4$ to D needs upward single bridges across both bins $(D/4,D/2)$ and $(D/2,D)$. Each such bridge gains just one level by the raw bound. Its odd head lies in its bin, and every prime there must have $-2$ square by the sign test. Thus both bins must contain powers of 11, impossible since the ratio would be less than four.

It remains to consider (5) with $p=3$. Again q must be 5 or 7 modulo eight by looking at a pure endpoint. At each endpoint the neighboring bridge on the other side has to supply a contact of residue 5 or 7, since the two contacts at a multiple of four multiply to 7 modulo eight. Another extended bridge cannot do this, as its odd contacts are 1 and 3. A single bridge containing q requires the pure exponents to have the same parity ($-2$ is not square modulo q), and hence every odd prime in that bridge must have $-1$ square. This excludes 3 and requires $q\equiv5\bmod8$. Its only possible contact of residue 5 or 7 is therefore 5. At **both** ends of (5) the inside contact must now be 3, contradicting their distinct residues. This excludes (5) from the recurrent strip after the first boundary.

## 3. The remaining singles

We may henceforth assume all even heads pure. First, 2 cannot occur on this suffix. Its next head would be 3 and then 4: returning to 2 fails the odd-center sign at 3. At 4 the other odd contact is 5 modulo eight and below eight, so is 5. The next pure exponent must be even by the test at 5; the pure head is below ten so is 4. Its next neighbor must again be 3. All these fees are one, since $gy<2x$ and $g=1$ or $g\ge9$. But a unit-fee passage
$$
                              H,\ X,\ H
$$
with H and X both units modulo three makes the denominator zero modulo three by its end. Divide heads and denominators by H and write $t=X/H$ there. The maps are $s\mapsto w=s(s+t)$ followed by $w\mapsto w(w+1)/t$; for $t=\pm1$ each s gives zero at the end. This forbids the indicated $4,5,4,3$ with unit fees.

At a single bridge the odd head has prime factors all in $\{1,3\}\bmod8$ for a parity-changing bridge, or all in $\{1,5\}\bmod8$ when the endpoint exponents agree in parity. The possible head residues are only 1,3,5, never 7. Since opposite contacts multiply to 7 modulo eight, the residue 1 is absent and the contacts alternate 3 and 5. Both corresponding prime classes must occur. With at most two primes the heads are therefore precisely alternating odd positive powers of a fixed $p\equiv3\bmod8$ and a fixed $q\equiv5\bmod8$. The p-bridges change exponent parity; the q-bridges preserve it.

Let H be the smallest recurrent pure power. All odd contacts lie in $(H/2,8H)$ by (4) and the row inequalities. Each base supplies at most one odd power there except possibly $p=3$. In particular all q-heads coincide. The pure exponents cannot be constant because the p-bridges change parity. Thus there are upward passages. A rise is by just one level, and can only use p. At an upward crossing from T to $2T$ the p-head must lie in $(T,2T)$. To span two levels would require odd powers of p in consecutive such bins, impossible even for $p=3$ since $p^2\ge9$. Thus the recurrent pure powers are H and $2H$, and all odd contacts now lie in $(H/2,4H)$, forcing uniqueness even for the odd powers of 3. Call the two fixed contacts P and Q.

Every p-bridge switches between H and $2H$, every q-bridge stays flat, and the bridge types alternate. This gives (1) with $D=H$. All fees are one: on a single bridge the product of the two fees is strictly less than $4D_{\rm start}/D_{\rm end}\le8$. The rise places P in $(D,2D)$ and the two different flat bridges place Q in the same interval.

Finally $p=3$ is impossible by the preceding mod-three obstruction on the flat bridge followed by P. If $q=5$, use $D,P,2D,Q,2D$ modulo five, dividing by D to get $1,t,2,0,2$ with $t\ne0$. A starting denominator s gives successive residues $w=s(s+t)$, $z=w(w+2)/t$, then $z^2/2$. At the zero head this must be $-2$, so $z^2=-4$. Directly for $t=1,2,3,4$ the sets of $z^2$ lie in $\{0,4\}$, not 1 (or use the twenty substitutions of R88-O §3). This excludes q of value five. Now $p\ge11,q\ge13$ gives $u\ge3$, proving all of (2).

## 4. A finite graph without a transient-length cap

We prove (3). For A fixed, every head and fee of an infinite path under consideration is at most $576A$ by R83-O and the row inequalities. Hence the actual two-prime support can be selected in finitely many ways. By (2) we need only consider a **fixed** pair $p,q$ in the indicated residue classes and size ranges. In particular 3 is absent.

Use vertices $(x,y,g)$ for all potential rows with these bounds, oppositely even and odd coprime heads above one supported on $2,p,q$, positive odd square fee, and $gy<2x$. Join consecutive rows when the local signs in §1 hold at the common head. This is only a relaxation, with no assumption that arbitrary graph walks lift to an orbit. We will additionally require the actual dyadic denominator equations along a walk.

**Every directed cycle of the graph is a repetition of (1).** To check this without imposing the history-dependent bound (4) on the graph, repeat a closed walk periodically. The four-head test uses only the graph signs, so (5) and its conclusions apply. In particular every extended bridge drops by at least two levels, since its odd contact prime must be $p\ge11$. Every rise is a single bridge of one level using a power of p alone. Two consecutive dyadic bins cannot both contain a power of p. Therefore a cyclic walk can span at most one level, by considering its upward crossings from its smallest to its largest pure head. Extended bridges are impossible. Head 2 is absent since 3 is absent. The single-bridge argument of §3 now gives (1), with no need for any congruences outside the graph.

For a given u at most one such cycle is possible, by uniqueness of the two prime powers in its bin. Distinct cycles share no vertex: the bins for the odd contacts are disjoint. Every edge inside a cyclic strongly connected component belongs to a closed walk. It follows that each such component consists of a single eight-cycle, with no internal branching. Moreover a path from one cycle to another must go to strictly **smaller** u. Indeed on a finite path between them any extended bridge still drops, and a rise still requires a power of p in its bin. To reach a larger cycle requires rising also across the bin immediately above the first one, which cannot contain another power of p. We may extend the path along whole laps at both ends when using the local tests. This proves the assertions about the graph.

## 5. Dyadic similarities and a local covering estimate

A depth-k ball in $\mathbb Z_2$ means one class modulo $2^k$. We use the following property of a set T of possible odd denominators, for $0<\alpha<1$ and a nonnegative integer d:
$$
 \begin{array}{l}
 \text{Inside every depth-k ball, the set meets at most}\\
 \qquad\qquad C(1+k)^d\,2^{\alpha m}
       \text{ balls of depth }k+m,\ \text{for all } k,m\ge0 .
 \end{array}                                                               \tag{5a}
$$
A polynomial in **starting** depth k is intentional. Only $k=0$ is ultimately needed; during the proof it absorbs early exits from a cycle before a queried ball separates different paths.

### Fixed rows, including critical ones

Finite unions and subsets preserve (5a), taking the largest d in a finite union. Pulling back through any fixed number of prescribed rows also preserves (5a). To prove this on one row restrict to odd b with odd integral output
$$
                        F(b)=b(b+gy)/(gx) .
$$
If x is even, this domain is a single ball of depth $v_2(x)+1$ since $v_2(b+gy)=v_2(x)$. On that ball the map reduces the valuation of differences by exactly $v_2(x)$, using the odd factor $b+\tilde b+gy$. Thus counts in deeper balls transfer directly, and shallower queries are handled by intersecting with the domain first.

If x is odd, put $c=gy/2$, so $F(b)=((b+c)^2-c^2)/(gx)$. On a depth-k ball not containing $-c$, let $w=v_2(b+c)<k$. For $k\ge w+2$ the valuation of differences increases exactly by $w+1$. Thus apply (5a) in an image ball of depth $k+w+1\le 2k+1$, with the same m. If $k=w+1$ split once more first (the case $m=0$ needs no estimate). On a ball containing $-c$, group the inputs by $w=k,k+1,\ldots,k+m-2$. Each such group splits into two balls of depth $w+2$, and the image of each is contained in a ball of depth $2w+3$ with the same exact shift of difference valuations. The resulting count is at most
$$
          2+\sum_{w=k}^{k+m-2}2C(2w+4)^d\,2^{\alpha(k+m-w-2)}
                         \ll (1+k)^d\,2^{\alpha m} .
$$
The initial two cover all the deeper inputs, including the critical point. This estimate, rather than simply halving inverse depth, preserves the exponent even when transient rows have high dyadic derivative order.

### Exactly sixteen inverse branches in one lap

Start at a vertex $D\to P$ of (1). For an even-to-odd row $2^v\to X$, the input ball $b=2^v-X\bmod 2^{v+1}$ maps bijectively to the odd ball, losing v digits. On the following $X\to2^{v'}$, each of the two odd classes modulo four maps bijectively to the ball $X^{-1}\bmod8$, gaining one digit of precision, since $v'\ge3$. These assertions follow directly from the above difference formulas: the finite residue maps at the corresponding depths are injective between sets of the same size. The ball $X^{-1}\bmod8$ agrees with the required $-Z\bmod8$ at the next even position because $XZ=7\bmod8$ for consecutive odd contacts.

Hence the two-row inverse has exactly two similarity branches from the next depth-three ball into disjoint subballs of the current one, each increasing depth by $v-1$. The four pairs therefore give 16 disjoint similarity branches on the ball $B_0=\{b=-P\bmod8\}$ increasing depth by
$$
                               L=4u-2.                                      \tag{6}
$$
Inside the dyadic relaxation, continuing the cycle forever gives exactly the nested union/intersection of these balls, with $16^t$ disjoint balls of depth $3+tL$ at t laps, each admitting continuations. No ordinary seed is inferred from this exact dyadic count.

## 6. Passing through all cycle components

For each vertex let T comprise dyadic inputs giving some infinite walk satisfying all the dyadic equations (not the other local equations). Set $\alpha=2/5$, or $2/7$ if the pair $\{11,13\}$ is excluded. Then every cyclic component has $4/L\le\alpha$, since $u=3$ is possible only with $P=11,Q=13$. In a component with equality, no exit permits an infinite walk: a smaller exponent would violate the bound.

Work backwards through the finite acyclic graph of components. A noncyclic vertex takes finite unions of single-row pullbacks, already handled. In a cycle take the starting vertex above; the other vertices follow by going to that vertex or exiting first, in at most eight rows. Let E consist of inputs for infinite walks exiting before a complete return to the starting vertex (including an exit choice on the last transition). This is covered by finitely many fixed-row pullbacks of downstream sets, so satisfies (5a) with some d. We have $T\subseteq B_0$ and
$$
                       T\subseteq E\ \cup\ \bigcup_{i=1}^{16}\phi_i(T)
$$
for the inverse similarities of (6). If equality $4/L=\alpha$ holds, E is empty and (5a) follows with $d=0$: within any depth-k ball, complete laps through depth k select at most one ancestor, and m more digits meet at most $16^{\lceil m/L\rceil+1}$ descendants.

Suppose $4/L<\alpha$. For a query in a depth-k ball take $k\ge3$ first, and put $j_0=\lceil(k-3)/L\rceil$. At any level $0\le j<j_0$ at most one of the disjoint depth-$(3+jL)$ ancestor balls meets this query ball. Paths exiting there contribute at most $C(1+k)^d2^{\alpha m}$ by (5a) for E with starting depth $k-jL$. Summing over these early levels costs one additional power of $1+k$.

At level $j_0$ at most 16 ancestor balls meet the query ball. At level $j=j_0+r$, $r\ge0$, there are at most $16^{r+1}$. For levels with $3+jL<k+m$ apply (5a) to E within the whole depth-three ball at the end of j laps. The summed cost of these exits is at most
$$
                 C'2^{\alpha m}\sum_{r\ge0}(16\cdot 2^{-\alpha L})^r
                          \ll 2^{\alpha m}.
$$
Those staying to the first of these levels with $3+jL\ge k+m$ cost at most $16^{1+\lceil m/L\rceil}=O(2^{\alpha m})$. For $k<3$ begin with the fixed ball $B_0$. This proves (5a) for the cycle with degree at most $d+1$. The induction is complete.

At $k=0$ use $m=\lceil\log_2 B\rceil$: each class of that depth contains at most one integer in any interval of B consecutive integers. Summing over the finite initial vertices and supports proves (3).


## 7. An unbounded family of genuinely realizable finite repetitions

The two-prime theorem does not reduce the unrestricted initial-head question to a finite list of low cycles. For the **one fixed pair** $p=59,q=61$ there is a relatively dense set of positive integers u (bounded gaps) with exponents a,b satisfying (2) such that every finite number m of repetitions of (1) from D to D occurs at positive ordinary starts. In fact the exact count above $3D$ is
$$
  \boxed{2^{10m}\text{ residue classes modulo }
     2^{3+(4u-2)m}\,59^{2am}\,61^{2bm}}.                                      \tag{7}
$$
The initial head D varies across this family. At each fixed D the start b may vary with m.

Start at $u=17,a=b=3$, giving $D=131072,P=205379,Q=226981$. Keep
$$
               u=17\bmod1740,\qquad a=3\bmod60,\qquad b=3\bmod58.             \tag{8}
$$
These congruences preserve all the following residues. For a prime $r=p$ or q consider a gap of five heads whose fourth member is divisible by r. Divide the heads and denominators by the first head modulo r, getting $1,t,k,0,l$. Then for a starting unit s, use
$$
              w=s(s+t),\qquad z=w(w+k)/t,\qquad z^2=-kl.
$$
The last condition gives the required input $-l$ at the zero head. Direct enumeration gives the **complete** lists:
$$
\begin{array}{c|c|ccc|l}
 r&\text{first head}&t&k&l&s\\\hline
 59&D&36&1&2&8,15\\
 59&2D&18&1&30&17,24,46,54\\
 61&D&22&2&2&45,55\\
 61&2D&11&31&31&4,46,55,56
\end{array}
$$
In every case $w,z$ are nonzero and $(2s+t)(2w+k)\ne0$. Thus these chains lift by simple roots for any specified target of the indicated residue. At the zero head itself, $b(b+y)=x b'$ has exactly one unit root modulo $r^{d+v_r(x)}$ for a specified output modulo $r^d$: begin with $b=-y\bmod r$ and lift successively. This includes $d=0$ at the last zero head, with unrestricted output. Unit fees imply the initial denominator and all intermediate ones must be r-units until the last r-head, since they only multiply by integer digits. No restriction remains at r after the last r-head.

For 59 there are m intervening high gaps and $m-1$ low gaps, plus the initial partial gap $D,P,2D$ giving two roots of $s^2=-2$. This gives $2\cdot4^m 2^{m-1}=8^m$ classes modulo $59^{2am}$. For 61 there are m low and m high gaps, including the initial one, giving $8^m$ classes modulo $61^{2bm}$. Distinct output classes have disjoint inverse choices since division loses at most the input order of x. At two, §5 gives $16^m$ classes; the output at the very last D is automatically in the required depth-three ball after $Q\to D$. Hence (7) follows by CRT. Indeed these conditions make each $(b+y)/x$ an odd integer, with the next denominator a unit at its head primes, and $0<y<2x$ selects the true greedy digit without cancellation.

To obtain many u satisfying (8) and (2) take returns to a sufficiently small open neighborhood of zero on the two-dimensional torus by the multiples of
$$
              \left(\frac{1740\log2}{60\log59},
                    \frac{1740\log2}{58\log61}\right).
$$
If n is such a return, choose nearest integers $i,j$ in the two coordinates of that multiple. Then $u=17+1740n,a=3+60i,b=3+58j$ give the two ratios $P/D,Q/D$ as close as desired to the original ones strictly between one and two. Returns have bounded gaps: the closure of all integer multiples is compact, covered by translates of the neighborhood by those multiples, so finitely many translates suffice. Every integer index differs from a return by one of the corresponding finitely many indices. This needs no rational independence assertion about the two logarithmic ratios.

## 8. Checks and scope

Run `python3 -B profiles.py` and `python3 -B replay.py` here. [profiles.py](profiles.py) tests the row graph by direct unit-square residues and independent reachability on all pairs of odd primes from 7 through 83, with heads at most 640. It checks 190 pairs, 16219 vertices and eight cycles. [replay.py](replay.py) exhausts dyadic residues for two laps at $(8,11,13)$ and one at $(16,19,29)$, finding 256 classes at depth 23 and 16 at depth 17 respectively. For $(2^{17},59^3,61^3)$ it lists the four local residue chains, lifts all inverse residues including potential critical ones, then replays all 1024 first-lap CRT representatives using integer greedy choices and gcd reduction. The least ordinary denominator above $3D$ for that lap is 600963418188201229925005155684387839421.

Neither the upper bound (3) nor the growing exact counts (7) exclude or produce one ordinary seed valid at every length. In particular (7) cannot be used as a lower bound for the number of nonterminating ordinary denominators.

