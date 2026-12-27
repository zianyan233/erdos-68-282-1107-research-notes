SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude  
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R11-F · Arithmetic costs of one seed across many cuts

## 1. Executive summary

[PROVED — PAPER] **Odd.** For a fixed ordinary orbit on a bounded head alphabet, proximity at finitely many fixed primes to any fixed finite lists of algebraic targets costs only $o(\log b_i)$ digits measured in natural log units. The key is to pull the targets back a fixed but arbitrarily large number of steps. The degree grows, but the root multiplicity stays at most two. This excludes even some locally legal nonperiodic addresses not excluded by the numerical comparison in R10-O (3). For the guarded periodic addresses of $H$, the least integer replay has log height asymptotic to the log of the full expanding congruence modulus.

[PROVED — PAPER] **Square.** At a cut, minimize the denominator still needed after clearing the past, using only three more roots. For irrational words the limsup of its log divided by the current log root is at least $3/10$, or $5/4$ at the B3 growth rate and scale. For rational words the cost stays bounded. This allows changing, even growing, local multipliers in a sufficient test for rationality. A separate marker constraint detects a three-way failure of compatibility invisible to every pair at 3. A branching estimate excludes small denominators simultaneously on all but a bounded number of neighboring bridge choices.

[PROVED — PAPER] **Gate verdict.** The odd and square height tests together reject the periodic points of O-ThmA and O-ThmD, X-A2, and the irrational B5 selection of X-B3. The declared formal numerator of B3 also fails regardless of bridge selection. Neither the bare B3 projection hypotheses nor the word $H$ without its addresses are thereby excluded. For a subfamily of B3 one can rule out all 3-integral (in particular B3-denominator) marked square lifts without selecting for irrationality. See §6 for pass/fail by test.

[OPEN] Neither termination problem is decided. These are necessary restrictions and distinctions between data sets. There is no inference from a distribution to a prescribed orbit.

## 2. Objects and external input

[PROVED — PAPER] Use the least unused affordable denominator, subtracting its reciprocal, stopping at zero. In the odd problem the initial reduced fraction is in $(0,1)$ with odd denominator. In the square problem the allowed rational intervals are $[0,\pi^2/6-1)$ and $[1,\pi^2/6)$; first subtract 1 in the upper interval. These are the literature questions, not the internal problem of recognizing one fixed lift. Work on infinite positive suffixes. A skipped smaller denominator stays unaffordable. In the odd case there are infinitely many skips by divergence. In the square case using all roots from 2 costs too much, and after a last skipped root $m\ge2$ the remaining cost would be at least $1/(m+1)>1/m^2$, impossible by the integral bound. Thus we may restart after a late skip with the ordinary ceiling rule. Remainders tend to zero since the chosen denominators go to infinity and the rule is ordinary there.

[PROVED — PAPER] **Odd coordinates.** Write the remainder $a_i/b_i$ in lowest terms, $b_i>3a_i$, $n_i$ the least odd integer at least $b_i/a_i$, and
$$
 r_i=a_i n_i-b_i,\quad g_i=\gcd(r_i,b_i n_i),\quad
 a_{i+1}=r_i/g_i,\qquad b_{i+1}=F_i(b_i),\quad
 F_i(X)=X(X+r_i)/(a_i g_i).
 \tag{1}
$$
Here $0<r_i<2a_i$, $\gcd(a_i,r_i)=1$, and $a_i>1$ since head one stops. With $x=b_i/a_i$ and $s=r_i/a_i$, the next reciprocal is $x+x^2/s>n_i$. The ordinary rule persists and $b_i$ tends to infinity. A bounded head alphabet bounds both gaps and fees, so the row polynomials belong to a finite set. At a profinite point, the coordinates are in each $\mathbb Z_p$; require the same heads, gaps, fees, oddness, reducedness and exact divisions locally, not a common positive integer. An address specifies disks at selected phases and primes.

[PROVED — PAPER] **Square coordinates.** Write $n_i$ for the root, $R_i=\sum_{h\ge i}1/n_h^2$ for the real remainder, $n_i=\lceil R_i^{-1/2}\rceil$, $n_0\ge8$. For $n=n_i$,
$$
 0<R_{i+1}<\Delta(n)=(n-1)^{-2}-n^{-2}<4n^{-3}.
$$
This gives $n_{i+1}>n_i$ and preserves ordinary cells. With $L_i=\log n_i$,
$$
 L_{i+1}\ge(3/2)L_i-\log 2,\qquad
 \sum_{h<i}L_h\le 2L_i+O(i),\qquad i=o(L_i).
 \tag{2}
$$
Indeed $L_i-\log4$ grows by a factor at least $3/2$ and summing backwards gives the second estimate. We test real words as well as words supplied with claimed integer coordinates.

[PROVED — PAPER] **One external theorem used.** We use the $p$-adic Subspace Theorem in [Bilu, Theorem 2.3, pp. 4–5](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=6): for finitely many places including infinity and two independent forms at each place with algebraic coefficients, integer vectors for which the product of the absolute values of all forms is below the sup norm to power $-\epsilon$ lie in finitely many proper subspaces. Fix extensions of the normalized absolute values, $|p|_p=p^{-1}$. All uses here are in dimension two.

[PROVED — PAPER] In particular, if $T_p$ are fixed finite nonempty lists of algebraic numbers at finitely many finite places, then for positive integers $B\to\infty$
$$
 \sum_p \max_{\alpha\in T_p} v_p^+(B-\alpha)\log p
 \le (1+o(1))\log B,\qquad v_p^+=\max(0,v_p).
 \tag{3}
$$
Indeed take $(B,1)$, the two coordinates at infinity, and $X-\alpha Y,Y$ at the contributing primes. There are finitely many choices of subsets and maximizing tuples. Violation by a fixed positive proportion gives the theorem's small product; each proper line has at most one such vector. Exact equalities concern finitely many $B$. No effective last exception is inferred.

## 3. Odd: pulling precision back through time

### O1. Vanishing relative precision

[PROVED — PAPER] **Theorem.** On any putative infinite ordinary path with bounded heads, for each fixed finite family as in (3),
$$
 \mathcal D_i=\sum_p\max_{\alpha\in T_p}v_p^+(b_i-\alpha)\log p
       =o(\log b_i).
 \tag{4}
$$
More locally this holds on a subsequence if, for each fixed $k$, the preceding $k$ maps range over a finite family there after deleting finitely many terms. There is no bound required on the rest of the path.

[PROVED — PAPER] **Multiplicity lemma.** Every nonempty finite composition of (1), in time order, has local degree at most two at every finite point over characteristic zero. The only critical input at row $h$ is $-r_h/2$, sent to $-r_h^2/(4a_hg_h)$. At an odd prime dividing $a_h$ this value has negative order; if using 2 dividing $a_h$ its order is at most $-3$. A subsequent map at a rational value of negative order gives order $2v_p(X)-v_p(a g)$, since the gap is integral. Thus it never reaches another critical input, whose order is at least zero at odd primes and at least $-1$ at 2. This rational computation applies after the first critical encounter even for algebraic starting points. Local degrees multiply by substitution of the first nonzero expansion terms. The escape argument is inherited from R10-O §5; here it bounds preimage multiplicity, not the number of preimages.

[PROVED — PAPER] **Proof of (4).** Fix $k$. For each possible preceding block $P=F_{i-1}\circ\cdots\circ F_{i-k}$ factor $P(X)-\alpha$ over the algebraic closure. At each place, among its distinct roots at most one can be closer to $B=b_{i-k}$ than the minimum pairwise distance. Hence
$$
 v_p^+(P(B)-\alpha)\le C_{p,k}+2\max_{\beta:P(\beta)=\alpha} v_p^+(B-\beta).
$$
The constant absorbs the leading coefficient and all other factors, also for a single distinct root. The unions of root lists are finite for this fixed $k$. Apply (3) simultaneously, obtaining $\mathcal D_i\le 2(1+o(1))\log b_{i-k}+O_k(1)$. On the same finite blocks $\log b_i=2^k\log b_{i-k}+O_k(1)$. The limsup ratio is at most $2^{1-k}$ for every fixed $k$, hence zero. Taking $k$ to grow inside (3) would not be justified.

[PROVED — PAPER] In particular fixed-prime orders of $b_i$, $n_i$ and $2b_i+r_i$ are $o(\log b_i)$ on bounded alphabets, using targets $0,-r_i,-r_i/2$. There is also a direct cross-time consequence: for any fixed positive lag $h$,
$$
 \sum_{p\in S} v_p(b_{i+h}-b_i)\log p=o(\log b_i)
$$
for fixed finite $S$. Factor $P(X)-X$ for each possible forward $h$-block. The finitely many roots contribute by (4), with multiplicities at most $2^h$, and leading coefficients cost $O_h(1)$. These polynomials are nonzero, with only finitely many integer zeros, eventually avoided. The assertion concerns fixed finite prime sets, not the full factorization. More generally for degree-$d$ maps from a finite rational polynomial alphabet, $d\ge2$, positive integer trajectories tending to infinity obey the same conclusion if the maximal finite multiplicity on admissible $k$-blocks is $o(d^k)$: replace 2 by that maximum and $2^k$ by $d^k$ in the proof. The hypothesis matters: $B\mapsto B^2$ from $B=p$ fails at target zero. This transfer is a direct consequence, not a claim of a new general approximation theorem.

### O2. Address costs on the actual word

[PROVED — PAPER] Use [R10-O §§3,6](../../round10/r10-O/report.md), phases $0,\ldots,7$ of
$$
 H=(60,107,176,157,64,59,32,37),\qquad r_i=\text{next head},\quad g_i=1.
$$
Time zero is phase 1. Since $b'=bn$, every prime in a recurrent head must remain a denominator and label unit locally (meaning both $b$ and $n$ are units). At each odd head prime $p$ start just after its unique head. Try each nonzero residue, applying the first seven maps modulo $p$ with no zero, then require $b=-r\bmod p$ on the last input.

[EXACT COMPUTATION] The cut and residue lists, including the last-row test, are
$$
\begin{array}{c|c|l}
p&\text{cut}&\text{residues}\\\hline
3&1&2\\
5&1&1,3\\
11&3&4,5,6,7,8,9\\
37&0&1,3\\
59&6&4,18\\
107&2&16,41,65,78,86,99\\
157&4&25,73
\end{array}
$$
At $P_*=\{11,37,59,107,157\}$ every $2b+r$ is a unit on these branches. At 3 and 5 all lifts modulo $p^3$ return respectively to 5 modulo 9 and 18 modulo 25, with critical phases $1,\ldots,6$ and $3,4,5$. At 2 group phases $1,3,5,7$ with the next row. For heads $(m,R,t)$ starting at the odd phase, $d=2^{v_2(R)}$, the odd $x\bmod d$ satisfying $x(x+R)=m(R-t)\bmod 2d$ are respectively $(1,15),(9,55),(11,21),(1,3)$.

[PROVED — PAPER] For two inputs the difference multiplier on a row is $(x+y+r)/a$. In a common simple disk the lap decreases the order by exactly one. It maps the disk onto $\mathbb Z_p$ by injection of its lifts modulo $p^{e+1}$ into residues modulo $p^e$ and equal cardinalities. At 2 the first numerator has order one since inputs agree modulo $d$ and $4\mid d$; the second is odd. The congruence ensures integral division and odd output. Each pair loses $v_2(R)-1$ bits and maps onto all odds by the same counting argument. The lap loses $3+5+4+1=13$ bits. At 3 and 5 the verified return disks are invariant; at least six and three secants respectively gain a digit before the one-digit loss, giving contraction there. Thus repeated inverse choices at the expanding places and forward contraction at the other two yield periodic coordinates. Arbitrary infinite simple branch lists are allowed by nested inverse disks. Outside the head primes no division condition remains.

[PROVED — PAPER] A periodic or eventually periodic expanding address gives an algebraic coordinate: after the preperiod a positive-degree iterate of degree greater than one fixes it, then take polynomial preimages. Matching $l$ successive simple symbols with such a template puts the cut input within $p^{-l}$ of that coordinate, by the disk calculation. Matching $l$ full two-adic laps gives order at least $1+13l$. Thus (4) forces $l=o(\log b)$ for any fixed finite template menu at these cuts. Exact infinite matching at one place also fails directly: a periodic tail forces equality of two ordinary cut integers by contraction, contrary to growth.

[PROVED — PAPER] **Exact exponential rate for guarded replay.** Fix one periodic choice at each simple place and at 2 as in Theorem A. Let $h_l$ be the least odd $b>321$ at phase 1 satisfying the following finite data:

* at each simple prime match the periodic phase-1 residue modulo $p$ (the guard), then $l$ symbols at the first $l$ cuts strictly after entry;
* follow the prescribed two-adic pairs for $l$ laps; start at $5\bmod9$ and $18\bmod25$ at the contracting places.

[PROVED — PAPER] These are exactly one residue modulo
$$
 M_l=9\cdot25\cdot2^{1+13l}\prod_{p\in P_*}p^{l+1},\qquad
 \log h_l=(1+o(1))\log M_l.
 \tag{5}
$$
Indeed from the guard to the first cut the only $p$-division is on the last row, and all secant numerators are units by agreement with the template. The first cut map therefore loses one digit and maps onto $\mathbb Z_p$ by the same count. The $l$ symbols impose exactly $l$ digits there. Together with the two-adic calculation and CRT this proves the modulus and gives $h_l\le321+M_l$. The conditions give actual ordinary laps: they ensure odd integral labels, reduced heads and unit fees, since any fee prime divides the next head. The gap inequalities select the least odd labels, and freshness persists. The minima tend to infinity since a bounded subsequence would agree with the periodic expanding data forever. Apply (3) at entry to the periodic algebraic coordinates at 2 and $P_*$; the left side is at least $\log(M_l/225)$. This proves the reverse asymptotic. The guard is part of the theorem; no hidden cost is charged for prescribing deep digits at 3 or 5.

[PROVED — PAPER] **Strict comparison.** Index a simple stream by lap at its cut. At each simple prime put a second symbol at $t_0=2,\ t_{u+1}=t_u+1+256^{t_u+1}$ and the first elsewhere. These nonperiodic lists lift. One may also use a nonperiodic two-adic list by changing the first pair choice at the same markers. At $j=t_u+1$ the constant run is $256^j$ symbols long. For a fixed ordinary entry the cut log height is $O(256^j)$ by (1), contradicting (4). In contrast, for $i<j$ equal consecutive symbols from the two positions have length $O(256^j)$ uniformly. Indeed the wait from $j$ to the next marker is at most $256^j$ for $j\ge1$ (zero at a marker); unequal waits end agreement, and equal waits are followed by distinct gaps, the earlier gap no larger than the index of the later aligned marker. Changing to the most recent cut convention shifts indices by at most one. Thus the numerical upper comparison in R10-O (3) alone allows a sufficiently large entry constant: its $2\log B_i$ term is at most $(2/256)256^j\log B_0$, the critical charges are linear in $j$, and the match cost is $O(256^j)$. This does not assert its integer divisibilities for fictitious $B_i$.

[PROVED — PAPER] **The finite-content point.** In Theorem D the same periodic active coordinates are retained at $S=\{2,3,5\}\cup P_*$. Elsewhere use $U/V$, starting at $V=2\prod_{p\in S}p,\ U=1000V+1$ and updating $(U,V)\mapsto(U(U+rV),aV^2)$. Both numerator factors are units on $S$, so the products of prime powers in the denominator-coordinate and label-coordinate tuples are $U$ and $U+rV$. Multiplication transports them correctly but $a(U+rV)>U+r$. At synchronized phases the derivative content is at least $15(2U+rV)/2>15U$ since the numerator has precisely one factor 2 and no odd factor on $S$; a periodic coordinate cannot be critical exactly by the escape lemma. Test (5) does not need either content failure. It uses only a finite set of places and is unchanged if every passive coordinate is replaced.

## 4. Square: the cost of changing a rational lift

### X1. An exact conflict inequality and a growth gap

[PROVED — PAPER] Put $P_h=\sum_{j<h}n_j^{-2}$. Use closed outer intervals so even spurious endpoint lifts are allowed:
$$
 I_t=\left[P_{t+1},\ \min_{0\le h\le t}\{P_h+(n_h-1)^{-2}\}\right].
$$
They contain the total $\xi$, are nested and have length at most $\Delta(n_t)$. Choose in advance an integer chain $W_i\mid W_{i+1}$ clearing $P_i$; for the general result take $W_i=D\prod_{j<i} n_j^2$, $D\ge1$ fixed, or a divisor chain of these clearing the prefix. Define
$$
 c_i=\min\{\operatorname{den}(z):z\in W_i I_{i+2}\cap\mathbb Q\},\qquad
 y_i=z_i/W_i
 \tag{6}
$$
for a minimizer $z_i$ (least numerator at ties). Here $\operatorname{den}$ is the positive reduced denominator. This finite test uses no unknown seed. For a proposed seed of denominator $d$ the residual denominator is $d/\gcd(d,W_i)$. In particular there is no charge for powers already supplied by the past. The minimum can be computed by stripping common integer parts and inverting the ordered endpoints until an integer is present. For nonnegative intervals this finds a fraction minimizing numerator and denominator simultaneously: the first integer in an interval has both minima, and the inverse step $u/v\mapsto (a u+v)/u$ preserves coordinatewise comparison for $a\ge0$. The rational endpoint Euclidean algorithms terminate.

[PROVED — PAPER] **Link theorem.** At any $i<j$, let $m=W_j/W_i$ and
$$
 \Lambda_{ij}=\operatorname{lcm}\left(\frac{c_i}{\gcd(c_i,m)},c_j\right).
$$
If the two chosen seeds differ then
$$
 1\le \Lambda_{ij} W_j |y_i-y_j|
 \le \Lambda_{ij} W_j |I_{i+2}|
 \le c_i c_j W_j |I_{i+2}|.
 \tag{7}
$$
Indeed $W_j y_i=m z_i$ has reduced denominator $c_i/\gcd(c_i,m)$, while $W_j y_j=z_j$ has denominator $c_j$. Clear the nonzero difference and use nesting. This also works for arbitrary candidate lifts with their actual residual denominators. It saves both absorption by intervening roots and overlap of the remaining denominators. For example $W_i=1,W_j=6$, lifts $1/6,1/3$ give $\Lambda=1$ and equality on their convex hull, versus a residual product of 6. An infinite increasing chain of edges with middle upper bound below one locks all those minimizers to the same seed, necessarily $\xi$ by shrinking intervals.

[PROVED — PAPER] **Growth dichotomy.** If $\xi$ is rational of denominator $d$, then $c_i\le d$ for every $i$. Otherwise
$$
 \limsup_i \frac{\log c_i}{L_i}\ge\frac3{10}.
 \tag{8}
$$
Indeed there must be infinitely many adjacent changes, else a constant rational lies in intervals shrinking to $\xi$. At changes, (7) gives
$$
 \log c_i+\log c_{i+1}
 \ge 3L_{i+2}-\log W_{i+1}-\log4
 \ge \tfrac92 L_{i+1}-6 L_i-O(i+1).
$$
Divide by $L_i+L_{i+1}$; with $g=L_{i+1}/L_i$, $((9/2)g-6)/(1+g)$ is increasing for $g>0$ and equals $3/10$ at $3/2$. The $O(1/L_i)$ slack in (2) does not affect the limit. Conversely even if the minimizers are not specified consistently, a limsup strictly below $3/10$ forces a rational total. This is a gap, not a claim that the threshold is attained.

[PROVED — PAPER] If $L_{i+1}/L_i\to5/3$ and $\log W_i=(3+o(1))L_i$, the same argument gives
$$
 \limsup_i\frac{\log c_i}{L_i}\ge
 \frac{3(5/3)^2-5}{1+5/3}=\frac54
 \quad(\xi\notin\mathbb Q).
 \tag{9}
$$
This includes $W_i=b_i^2$ on B3. The number of observed future roots is essential: replacing $I_{i+2}$ by $I_{i+1}$ at this rate gives $3(5/3)-5=0$ in the width estimate. The test is distinct from checking integrality at one fixed multiplier. For example, for $q$ odd, $q\ge11$, the rational total $1/q^2$ at the first root has a terminating closed-cell lift although it need not be cleared by $D=1$ there. Endpoint inclusion alone does not prove positive continuation.

### X2. The threshold-one word

[PROVED — PAPER] In [R10-X A2 (6)](../../round10/r10-X/report.md) the chain starts at $W_0=101,U_0=1$ and
$$
 n_i=\lceil\sqrt{W_i/U_i}\rceil,\quad W_{i+1}=W_i n_i^2,\quad
 U_{i+1}=n_i^2 U_i-W_i+1.
$$
The forward $U_i$ are positive. For $n=n_i\ge11$, $U_{i+1}/W_{i+1}<\Delta(n)+1/(n^2(n-1)^2)<5n^{-3}$, so roots increase without bound. Telescoping gives
$$
 W_i\xi=K_i+e_i,\qquad K_i=W_iP_i+U_i\in\mathbb Z,\qquad
 e_i=\sum_{h\ge i} W_i/W_{h+1},\quad
 n_i^{-2}\le e_i\le (n_i^2-1)^{-1}.
$$
The correction is smaller than the integral margin $1/(n_i-1)^2$ to the upper cell endpoint in scaled units, so this is the actual greedy word. The old scaled distance $n_i^2\operatorname{dist}(W_i(P_{i+3}-P_i),\mathbb Z)$ based on the three-root truncation tends to one, since the omitted tail in these units is at most $W_i\Delta(n_{i+2})=o(n_i^{-2})$ by (2).

[PROVED — PAPER] The same width estimate puts the **entire** $W_i I_{i+2}$ strictly above $K_i$ and at most $(1+o(1))/n_i^2$ above it. Every fraction in this interval has denominator at least $(1-o(1))n_i^2$. Thus (6) rejects even independently chosen subquadratic residual denominators at every late cut. This conclusion concerns the actual word, not the stipulated repair sign supplied as a test input. A rational $\xi$ would contradict the bound. It also persists for any fixed replacement $D$: if $z\in D\prod_{h<i}n_h^2 I_{i+2}$, then $101z/D$ is in the original interval and its denominator is at most $D\operatorname{den}(z)$.

## 5. The B3 projection: what is and is not rejected

[PROVED — PAPER] **Data audit.** The comparisons here are against [R10-X B1–B5](../../round10/r10-X/report.md), not against a model with independently reset denominators. There $b_0=2^{2h}$ with $h$ sufficiently large, $b_{j+1}=b_j n_j$, the roots have disjoint odd support on primes $1\bmod4$, $\mu_j=n_{j+1}/n_j^{5/3}>1$, $Q_j=b_j/n_j^{3/2}\to4$. The starts begin at 1 with gaps at least 20. Write $\lambda_j=\log\mu_j$, $S_j=\sum_{h\ge j}\lambda_h$, $\delta=n_i^{-4/9}$. At markers the prescribed labels have $k=c^3,\ x=(k^3-1)/1024$ for $c\equiv1025\bmod2048$, and
$$
 \lambda_i-S_{i+1}=(16/3+o(1))\delta,\quad
 \log(k^3/(1024x))=3\lambda_i+6S_{i+2}-(3/8)\delta+o(\delta),
 \qquad x\lambda_i\to1/9216.
$$
For starts $i<t$ set $U=\prod_{i\le j<t}n_j$, $V=\prod_{i<j\le t}n_j$. The skipped Jacobi tests in this $H=1$ normalization include $(b_i/V)=(2/U)$ and $(V/p)=1$ at old odd primes of $b_i$, with $(n_t/p)=(2(b_t/n_j)/p)$ at each $p\mid n_j,\ j<t$ (parentheses here denote symbols). Proximity to B2 tuples is relative $O((n^*)^{-2/15})$, not equality. These are archived properties of the test input. No proof below infers a square numerator from them.

[PROVED — PAPER] Its formal numerator $F_0=(2^h+3)^2,\ F_{j+1}=F_j n_j^2-b_j^2$ gives the wrong seed even before looking for square markers: $F_0/b_0^2\asymp b_0^{-1}$ versus the first cell of order $b_0^{-4/3}$, since the entry target gives $n_0\asymp b_0^{2/3}$. The discrepancy stays constant as a difference of remainders after the same subtractions. Rejecting this supplied lift does not rule out another seed.

[PROVED — PAPER] **The specified irrational selection.** At $j=i+2$ of block $s$, put $p=n_j$, $q=n_{j+1}$ (these letters are roots), $W=b_j^2$, $Z=W(p^{-2}+q^{-2})$. The optional B5 selection ensures $p^2\operatorname{dist}(dZ,\mathbb Z)>p^{1/2}$ for each $1\le d\le s$. Since $WP_j$ is integral, any lift of residual denominator $d$ in $W I_{j+1}$ would give distance at most $dW\Delta(q)=O(s p^{-2})=o(p^{-3/2})$. Here $q\sim p^{5/3}$ follows from $Q_j/Q_{j+1}=\mu_j^{3/2}\to1$, and $s=O(\log\log p)$ by (2). Thus $c_j>s$ along these bridges. The total is irrational and (9) gives a further power obstruction at infinitely many cuts, not necessarily the same bridges. B3 without B5 did not require this selection.

### X3. Price of competing bridges

[PROVED — PAPER] **Sibling bound.** Freeze the common real-word prefix through root $p$, and use any $s+1$ bridge alternatives $q=u^2+1\sim p^{5/3}$ in a cluster of $u$-diameter $p^{o(1)}$ as in the B3 rounding. For each $q$ the outer interval for the seed is contained in
$$
 J(q)=[P_{j+1}+q^{-2},\,P_{j+1}+(q-1)^{-2}].
$$
These intervals are disjoint because the $q$'s differ by $\gg p^{5/6}$. Their union has diameter $\rho\le p^{-25/6+o(1)}$: the range of $q$ is at most $p^{5/6+o(1)}$ and the inverse-square derivative is $O(p^{-5})$. For each positive integer weight $M$, two different siblings with fractions of denominators $d,e$ in their $M J$ satisfy
$$
 de\ge 1/(M\rho).
 \tag{10}
$$
This is the nonzero integer cross determinant, with no independence assumption. Hence at most one sibling has cost at most $\lfloor(2M\rho)^{-1/2}\rfloor$. With $M=1,W$ at most two siblings together can be cheap: all others require entry denominator at least $p^{25/12-o(1)}$ and residual denominator at least $p^{7/12-o(1)}$ already through $q$.

[PROVED — PAPER] The B5 requirement costs at most one additional sibling **in total** for large $s$: widen each scaled left endpoint $W(P_{j+1}+q^{-2})$ by $p^{-3/2}$ on both sides. Center separations are $\gg p^{-7/6}$ by the same derivative lower bound. The disjoint enlarged intervals have total span $p^{-7/6+o(1)}=o(s^{-2})$, containing at most one reduced fraction of denominator at most $s$. This covers every failure of the B5 test, including multiples. Thus for $s\ge3$ sufficiently late one can retain both power bounds and B5. The archived early choices may be kept. This strengthens a **choice** of the construction, not a universal assertion that every branch is expensive.

[PROVED — PAPER] To justify the cluster size, in B3 at $i+3$ the variable $u$ is in a fixed class modulo 4, avoiding at most two residues at each odd prime of the old history, whose product is at most $p^{O(1)}$. For an interval of length $L$ in the progression parameter, inclusion-exclusion gives the count $L\prod(1-r_\ell/\ell)$ up to error $\prod(1+r_\ell)$, $0\le r_\ell\le2$. Both the inverse density and error are at most $3^{\omega}=p^{o(1)}$ since the product of $\omega$ distinct primes is at least $\prod_{k=1}^{\omega}k$. This supplies $s+1$ candidates in length $p^{o(1)}$, so the refinement keeps the same subpower rounding cost. No analytic estimate of the number of prime roots is needed.

### X4. A genuinely multi-marker defect at an unused prime

[PROVED — PAPER] Suppose at flagged starts $i$ both $R_i,R_{i+1}$ must be rational squares, integral at 3, and all intervening roots including marker roots are units at 3. These premises hold for a lift with B3's denominators and marked pairs. The two squares differ by $n_i^{-2}\equiv1\bmod3$, hence $R_i\equiv1$ and $R_{i+1}\equiv0\bmod3$. In fact $R_{i+1}\in9\mathbb Z_3^2$, where here $\mathbb Z_3^2$ denotes the **set of squares** in the 3-adic integers. For first marker $a$, put $D_i=\sum_{a<j\le i} n_j^{-2}$. At every precision $3^k$ and finite set of markers containing $a$ require
$$
 \bigcap_i\left(D_i+9\{z^2:z\bmod3^k\}\right)\ne\varnothing\pmod {3^k}.
 \tag{11}
$$
The notational condition means the intersection of the reduced sets is nonempty. Indeed it must contain $R_{a+1}$. At 9 this forces every skipped sum to vanish, so every gap is divisible by 3. At 27 the allowed translates are $D_i+\{0,9\}$. This tests the common post-state, not a choice of independent square roots. Conversely locally a post-state in that set of 3-adic squares gives an incoming square since adding $n_i^{-2}$ gives a unit congruent to 1 modulo 3. Such units lift by correcting one digit at a time using the unit derivative $2z$.

[PROVED — PAPER] **Pairwise compatibility is insufficient even to all precisions at 3.** Impose markers $1,37,73,\ldots$ and $n_j\equiv1\bmod27$ throughout. Any two post-states differ by $9d$ with $d\in\mathbb Z_3$. This is the difference of the squares of $3(d+1)/2$ and $3(d-1)/2$, so each pair admits actual local squares at both starts and successors. But the first three shifts are $0,9,18$ modulo 27. The sets $\{0,9\},\{9,18\},\{18,0\}$ have empty triple intersection. This conflict recurs on every three consecutive markers and does not depend on the real size estimates or on B5.

[PROVED — PAPER] **Compatibility with the projection construction.** In the archived B3 rounding, the preparation uses $(u^2+1)^2$, the markers $t^2+1$, the ordinary and fitting steps $(u^2+1)^d$ with $d=1$ or $64$. Require the base variable to vanish modulo 27 as well as having the prescribed class modulo 4. Every odd history prime is split, so the additional condition is coprime to the old moduli. At markers keep each prescribed character residue and use CRT with the extra factor 27; at other steps apply the preceding inclusion-exclusion count on the refined progression. The base-variable costs change by at most constant factors in the estimates: the marker step remains $O(N^{0.32})$ for target root scale $N$, giving relative error $O(N^{-0.18})$; other steps retain relative $X^{-1/(2d)+o(1)}$ at target $X$. Neither the labels $c,x,k$ nor the proof of slack, which uses these exponents with strict margins, needs to change. The spacing 36 is allowed. This is a restriction of the R10-X B3 construction using its established rounding bounds, not a revalidation here of all of its asymptotic expansions. Even without the archived construction the modular implication and example above are standalone.

[PROVED — PAPER] **Boundary.** In contrast take gaps 81 and $n_j\equiv1\bmod81$, using the same refinement with 81. Then $D_i\equiv0\bmod81$. The single post-state 9 works to all precisions: $(9-D_i)/9$ is a unit congruent to 1 modulo 3. This variant can still use the irrational B5 selection. Thus the new marker condition is not by itself a rationality test.

## 6. Four-countermodel discrimination

[PROVED — PAPER] **Pass** means admitted by that necessary test, not certified genuine. **Fail** means rejected. A test with absent data or false hypotheses is explicitly a vacuous pass, not evidence. O includes the precision and replay consequences; X is the residual-denominator test with (7)–(9). The sibling bound is a cost comparison across choices, not an intrinsic exclusion of a single unspecified sibling. M denotes (11). The supplied-lift check compares claimed coordinates to the same seed, when supplied.

|Model|O: algebraic precision and address cost|X: bounded residual cost|Sibling pricing (10)|M: common post-state|Supplied lift and overall decision|
|---|---|---|---|---|---|
|O-ThmA|**Fail**: periodic expanding coordinates have infinite matches; (5) charges exponential replay height.|Pass, no square word.|Pass, no siblings.|Pass, no markers.|**Fail** on the constructed point, even without testing passive places. Not a ban on simultaneous hits.|
|O-ThmD|**Fail**: identical active coordinates, same cost.|Pass, no square word.|Pass, no siblings.|Pass, no markers.|**Fail** also on additive content; multiplicative content is insufficient.|
|X-B3|Pass, no odd address.|**Fail** for B5: $c_j>s$ and (9). Without B5 no blanket rejection from the projection laws.|Pass as a universal discriminator; **fail** for bounded height on the refined expensive siblings. The cheap exceptions are not ruled out by (10) alone.|**Fail** for 3-integral / B3-denominator lifts on gaps 36 with roots 1 modulo 27; **pass** for gaps 81 with roots 1 modulo 81. No uniform rejection.|**Fail** for the declared $F$ at entry for every choice. **Fail** for any seed on B5. Unspecified bare projection: insufficient.|
|X-A2|Pass, no odd address.|**Fail**: $c_i\ge(1-o(1))n_i^2$ at every late cut.|Pass, no required competing bridges.|Pass, no marked pairs required.|**Fail** even without the declared $U_i$; as an exact transport it also has a unit error.|

[PROVED — PAPER] **Positive control.** A genuine infinite rational orbit passes every applicable test: (4) on the stated windows, its own integer as a replay when the specified addresses match, $c_i\le\operatorname{den}(\xi)$, (10) with its own fraction in the corresponding cell, and $R_{a+1}$ as witness to (11) when pairs are asserted. These are implications, not an assumption that such a control is known to exist. Finite ordinary controls are given in §10.

### Four-gate definition audit

|Test|Non-circular input|Nontrivial property proved|Separation beyond the named prior comparison|Failure boundary|
|---|---|---|---|---|
|O1–O2|Fixed algebraic lists, or finitely many specified residue digits|[PROVED — PAPER] Arbitrary fixed pullback length and multiplicity two give little-oh; periodic CRT shadow has rate one.|Sparse marker addresses fit the R10-O numerical big-oh bound but violate (4); replay cost measures more than nonperiodicity.|Finite menus only; no general estimate for growing alphabets or all irregular streams.|
|X1–X2|Prefix sums, a predetermined integer chain, three observed roots|[PROVED — PAPER] Exact absorbed lcm toll, rational versus power-size gap.|R10-X A2 tests a fixed multiplier; here even different multipliers at each cut below the log threshold cannot maintain irrationality. For A2 the full interval excludes small fractions, not just integers.|Rationality is not an existence construction. No sharpness of $3/10$ or $5/4$ is asserted.|
|X3|One frozen prefix, alternative integers, common scale|[PROVED — PAPER] One cheap exception per weight.|The B5 argument vetoes a growing list of fixed multipliers. The determinant charges polynomial ranges and entry height together.|A prescribed branch might be the exception; selection is not a fixed-orbit theorem.|
|X4|Root residues and marked indices with 3-integral lifts (e.g., B3's 3-coprime denominators)|[PROVED — PAPER] One intersection over all shifts is necessary.|Even testing each pair at 3 to infinite precision misses the triple; the old split-prime characters do not test this place.|Compatible schedules exist even with B5. No implication from a local intersection to a real numerator.|

[OPEN] These comparisons specify what the cited tests alone miss. They are not assertions that no earlier technique could be adapted to obtain the same results. No unconditional single scalar discriminator of every undecorated projection is claimed.

## 7. Literature, scope and priority

[PROVED — PAPER] [Formal Conjectures, Erdős 282 and variant sq](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/282.lean) records the unused-denominator formulations and marks the two questions as research open. A declaration is not a proof or a comprehensive status check. The external approximation input is identified in §2. The finite-alphabet pullback is an application of that theorem and the inherited critical escape. Related approximation and ramification methods for orbits predate this track: see [Hsia–Silverman on one map](https://msp.org/pjm/2011/249-2/pjm-v249-n2-p04-s.pdf) and [Mello on semigroups](https://nyjm.albany.edu/j/2019/25-47p.pdf). We do not rely on an identification of their hypotheses with (4).

[PROVED — PAPER] Internal inputs are [R10-O](../../round10/r10-O/report.md) for the word, local disks, content and critical escape, [R10-X](../../round10/r10-X/report.md) for the real-word counterexamples, their construction and initial defect tests, [R7-X §1](../../round7/r7-X/report.md) for common numerator transport, and [R8-X §1](../../round8/r8-X/report.md) for the earlier consecutive-square use of 3. The present intersection concerns separated starts. The height and conflict propositions are independently stated mathematical results about the indicated classes, with proofs above; the existence of the entire B3 projection with its two log laws is inherited, not a new theorem here.

[OPEN] External priority unverified. The polynomial multiplicity argument and rational interval inequalities transfer under their explicit hypotheses. No general theory of all rational greedy dynamics, no independent referee review and no formal verification are claimed.

## 8. Seven-point rigor ledger

|Result|1. Strength|2. Scope|3. Infinite assertion|4. Evidence|5. Remaining gap|6. Relevance|7. Priority|
|---|---|---|---|---|---|---|---|
|O1|Necessary|Bounded preceding blocks, fixed targets|Relative precision vanishes|[PROVED — PAPER] Subspace Theorem and multiplicity lemma|Moving targets and unrestricted blocks|Excludes nonperiodic long matches at one seed|[OPEN] unchecked|
|O2|Two-sided asymptotic|Guarded periodic data on $H$|Least replay log cost has rate one|[PROVED — PAPER] CRT and (3); [EXACT COMPUTATION] local tables|No rate for arbitrary lists|Both O points, not the word alone|[OPEN] unchecked|
|X1–X2|Dichotomy and explicit lower bound|Ordinary real words, specified chains|Irrational limsup at least $3/10$ or $5/4$ in the indicated regimes; A2 every late cut|[PROVED — PAPER] Integer spacing and cell widths|No production of a cheap infinite word|Single rational seed versus changing lifts|[OPEN] unchecked|
|X3|Branch cost, not necessity of an expensive choice|Cluster of B3 bridge alternatives|Can force both bounds at all sufficiently late selected bridges|[PROVED — PAPER] Determinant and selection bound on archived construction|Unselected branches|Separates the height scales omitted by local matching|[OPEN] unchecked|
|X4|Necessary intersection|3-integral marked pairs, unit roots|Repeated forbidden triples despite all pairwise local tests|[PROVED — PAPER] Residue argument; [EXACT COMPUTATION] first triple|No exclusion of compatible schedules|Tests one post-state over arbitrarily many skipped intervals|[OPEN] unchecked|

## 9. Round 12 stop/go

* [PROVED — PAPER] **Stop** using periodic replay, even with finite multiplicative content, as evidence for an ordinary start. Stop treating pairwise local square tests as a common numerator. Stop interpreting the expensive-sibling estimate as applying to a designated branch.
* [OPEN] **Go, odd:** on $H$ target arbitrary nonperiodic addresses with no long fixed-template matches. First test whether one can control approximation to a changing earlier cut without the finiteness of the root lists in (3). A bound still depending on a fixed menu does not meet this target.
* [OPEN] **Go, square:** seek a construction with $c_i\le n_i^{3/10-\epsilon}$ at every sufficiently late cut for some fixed $\epsilon>0$, or an infinite linked subsequence using the exact middle term in (7). Either would prove rationality of that real word and, for an infinite ordinary word starting at root at least 8, supply a counterexample in the lower interval. A finite sequence of cheap siblings is insufficient. For marked searches implement (11) before choosing real lifts; drop this filter as a sole strategy if schedules remain compatible, as they already do in the 81 control.

## 10. Reproduction

[EXACT COMPUTATION] From the lab root, assertions enabled:

~~~sh
python3 -B theory-exploration/round11/r11-F/verify_r11_f.py
~~~

[EXACT COMPUTATION] Observed exit status **0**, last line **[EXACT COMPUTATION] R11-F PASS**. Python standard library only. The verifier enumerates the odd local tables, constructs nested guarded CRT residues for eight lengths, replays one ordinary lap and tests one D content lap. The first and eighth least-replay/modulus bit lengths are $(77,79)$ and $(368,371)$. It checks the interval algorithm against a small denominator search, ten three-root cuts each for the rational start $1/101$ and the always-repaired word, and the exact lcm inequality (zero versus nine changes of selected minimizers). The nine-bridge calculation uses a finite scale proxy, not a full B3 history: the two cap bit lengths are 197 and 51. The modulo-27 calculation tests the three sets, not the infinite construction. The verifier does not certify asymptotics, external theorems, infinite survival or a termination result.

## Revision history (post-R11-RT-F)

* **F1.** Restored the 3-integrality premise for X4. On the same gaps-36 word with $n_j\equiv1\pmod{27}$, any non-3-integral lift with $v_3(B_0)=2e\ge2$ and $3^{2e}R_{a+1}\equiv1\pmod3$ (e.g., $R_{a+1}=1/9$) has $3^{2e}R_i\equiv3^{2e}R_{i+1}\equiv1\pmod3$ and passes every marker at every 3-adic precision. R11-RT-F checked the example modulo $3^8$.
* **V1.** Included a factor of four in the gcd modulus to check $v_2(2U+rV)=1$ exactly.
* **V2.** Checked total span and the B5 union across all eight denominators. The shifted four-sibling test forces a cheap $M=1$ hit and B5 hits at $d=2,4,6,8$ on index 2, leaving three joint survivors.
