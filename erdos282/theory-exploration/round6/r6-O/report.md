<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# R6-O · Integer starts, carry growth and the rejected odd choice

[OPEN] I cannot prove that the minimum over unrestricted index-5 words diverges, or exhibit one infinite integer start. Neither HighExclusion nor #282 is resolved.

[EXACT COMPUTATION] The minimum for **19 complete turns, no condition on the next gap**, is **84479983321351680424742952297815348917095**. The minimizer already has $9\mid b_0$. The last 13-digit is **not** a returning root. Requiring another gap changes this problem.

[PROVED — PAPER] For independent eventually periodic local templates of bounded complexity the minimum has sharp exponential rate, and even a slowly growing number of periodic pieces forces divergence (§2). A height argument removes **all** sufficiently late exceptions to the large-carry estimate, uniformly for finite runs with moving starts. It also separates the new factors on each individual row from every denominator of the run (§§3–4). Without a cap or periodicity, an exact second trajectory starting at the boundary of the rejected cell determines the logarithmic increment of the lcm of $n_i-2$ up to a vanishing relative error (§5). This last statement is about prime powers, not radicals.

[PROVED — PAPER] Labels govern the associated derivations. The seven tiers are [LEAN VERIFIED], [PROVED — PAPER], [PROOF CANDIDATE], [EXACT COMPUTATION], [CONDITIONAL], [CONJECTURE], [OPEN]. No new Lean claim. The external input in §§2–4 is number-field Roth in the form of [Hsia–Silverman, §4, Theorem 10](https://msp.org/pjm/2011/249-2/pjm-v249-n2-p04-p.pdf#page=14). No effective bound on exceptional heights is inferred.

## 1. Which tree is minimized?

[PROVED — PAPER] Use positive rows of a fresh tail, $a_i/b_i$ reduced, $b_i$ odd, $x_i=b_i/a_i>3$, $n_i$ least odd $\ge x_i$. The usual reduction (R2-O §1) applies: perpetual blocking or a limiting positive remainder would give a divergent tail of consecutive odd reciprocals; after a fresh choice at least five the next positive threshold exceeds the choice. Put
$$
 d_i=a_i n_i-b_i=g_i a_{i+1},\quad g_i=(d_i,b_i n_i),\quad
 b_{i+1}=f_i(b_i)=\frac{b_i(b_i+d_i)}{a_i g_i},\quad
 s_i=d_i/a_i\in(0,2),\qquad x_{i+1}=x_i+x_i^2/s_i .
$$
Thus $a_i>1$, $(a_i,d_i)=1$, fees are odd and head parity alternates. The head-one terminal subtraction is not a row. Indices count rows unless explicitly called turns.

[PROVED — PAPER] For $(a,d,g)=(26,43,1),(43,78,3)$ the turn is
$$
 T(b)=\frac{b(b+43)(b(b+43)+2028)}{26^2\cdot129}
     =b+\frac{b^2 R(b)}{26^2\cdot129},\quad R(b)=(b+43)^2+2028 .
$$
Use first choice $u=(b+43)/26$ and second $v$. Elimination gives
$$
 v=F(u)=\frac{26}{43}(u^2+3)-u,\qquad
 u'=H(v)=\frac{43}{78}(v^2+3)-v,\quad b'=26u'-43 .
$$
Here $u'$ may be a **rational placeholder** after the final turn. Write $J=H\circ F$. The archive's `updates/2026-12-20/creative-A-r2/dynamics2/REPORT.md` §§3–4 counts $N$ turns **and** integral $u_N$; its local expansion and sorted CRT method are inputs here.

[PROVED — PAPER] **Theorem 1.** For the requirement of at least $N\ge1$ complete turns, the admissible first labels $u\ge5$ occupy $12\cdot4^N$ classes modulo $6\cdot559^N$. The test is:

1. $u\equiv3,5\bmod6$. In the stabilized variant replace this by $u\equiv11\bmod18$: the period becomes $18\cdot559^N$ and the count halves to $6\cdot4^N$ classes ($4^N$ with the extra gap).
2. At 43 the $N$ consecutive first labels have residues in $\{13,30\}$.
3. At 13 the first $N-1$ have residues in $\{6,7\}$, but the last can have **any nonzero** residue.

Here each local test uses only its own coordinate. No smaller positive denominator is lost at $u<5$: $u=1$ gives negative $b$ and $3$ fails the 43-test.

**Proof.** Odd $u$ gives $b\equiv3\bmod4$. Integral $v$ needs $43\mid u^2+3$, so $y=bu=43v-78$ is a 43-unit and the first fee is one. The second fee is three precisely when $3\mid y$ and $13\nmid y$: modulo either prime $43v\equiv y$, and $78$ is squarefree with $yv$ odd. Since $b$ is a 13-unit, $13\nmid y$ just excludes zero for $u$. At 3 we need $u(26u-43)=0$ in the field, giving the two classes in item 1. Then $3\mid y,v,b'=yv/3$ and this requirement persists. For $b=3z$, $T(b)/3\equiv z(z+1)\bmod3$, so within three turns $9\mid b$ and thereafter the order is constant. This last restriction at the start is $u\equiv11\bmod18$ for odd $u$. At two, odd $y$ gives $b'=y(y+78)/129\equiv3\bmod4$. To demand the next first choice requires $v^2+3\equiv0\bmod13$, equivalent to $u^2+3\equiv0$ there since $v\equiv-u$. These conditions suffice by the two exact gaps and reducedness. No test at 43 on the output of the final turn is needed.

At $p=13,43$, $J$ on either root ball is onto $\mathbb Z_p$ and multiplies distances by $p$. In the coordinate $u=r+pz$ it is a $p$-integral polynomial in $\mathbb Z_{(p)}[z]$ with unit linear coefficient and higher coefficients divisible by $p$: one quadratic expands by division by $p$ on a simple root, the other has unit linear reduction $-X$. Hence one digit lifts uniquely for each target digit. At 13 there are $12\cdot2^{N-1}$ classes modulo $13^N$, at 43 there are $2^N$ modulo $43^N$, proving the count. With the extra gap one instead gets $2\cdot4^N$. The stabilized CRT factor contributes one class instead of two, modulo 18 instead of 6. No distribution estimate is involved.

[EXACT COMPUTATION] The verifier builds local lists in binary word order. From a depth-$k$ representative $x$ modulo $m=p^k$, its two target suffixes are entries $2i,2i+1$ in the old list, where $i$ is the prefix index with the leading bit deleted. Solve
$$
 J(x+tm)\equiv J(x)+(m/p)\lambda t\bmod m
$$
with $\lambda$ the scaled linear coefficient on the initial ball. For the full minimum use the unrestricted $N-1$ root list at 13 and $N$ at 43. For each first CRT contribution and class modulo six, the sorted second contributions, starting at the wrap after subtracting five, give candidates in increasing order, cycling by the combined modulus. Reject the zero terminal 13-residue. Each fixed pair of contributions has twelve successful lifts in thirteen periods, so the search can stop at the first success or the incumbent. The stabilized computation uses 18 instead of six.

| $N$ | minimum $b_0$ | minimum with $9\mid b_0$ |
|---:|---:|---:|
|1|2531|6327|
|6|175113927842031|175113927842031|
|13|51835687852798603429136023923|51835687852798603429136023923|
|19|84479983321351680424742952297815348917095|84479983321351680424742952297815348917095|

[EXACT COMPUTATION] All 19 minima are printed. The search at 19 covers 3298534883328 classes by the two lists. The last label has residues $(9,30)$ at $(13,43)$. The extra-gap 13-turn control instead gives the archived $538200939041824084138448535663$. Direct greedy tests exhaust one period at $N=1,2$ and replay the minima through six turns. Longer replays track the starting denominator modulo $2\cdot26\cdot43\cdot9\,(26\cdot43\cdot3)^N$, losing $ag$ per row; the remaining guard permits exact parity, division and gcd tests. An initial change by the precision changes the next state by a multiple of the remaining precision. This certifies finite integer trajectories, not an infinite branch.

## 2. What can be proved about divergence

[PROVED — PAPER] **Theorem 2 (independent templates).** At each prime prescribe the first $N-1$ (13) or $N$ (43) root signs by an infinite eventually periodic string of preperiod and period at most $K$, independently. For fixed $K\ge1$, uniformly over all these choices, the minimum satisfies
$$
 \log b_{\min}=N\log559+o_K(N).
$$
Either version of item 1 in Theorem 1 works. More generally, for initial matches of lengths $l_p$ to such templates,
$$
 \sum_{p=13,43} l_p\log p\le (1+\epsilon)\log u+O_{K,\epsilon}(1).
 \tag{1}
$$

**Proof.** Each infinite string gives one local limit $\xi_p$ by the shrinking inverse balls. It is a unit and algebraic: $J^{h+r}(\xi_p)=J^h(\xi_p)$ for the preperiod $h$ and period $r$, a nonzero polynomial equation. No integer $u\ge5$ equals such a point: on the real side $J$ is strictly increasing above the diagonal there by the formula for $T$. A match gives $v_p(u-\xi_p)\ge l_p$. Apply Theorem 10 cited above over $\mathbb Q$ to $1/u$, with target zero at infinity and $\xi_p^{-1}$ at the matched finite places (choose the corresponding embeddings and include all conjugates in the target set). Its height is $\log u$; the infinite place contributes **another $\log u$**, and each matched prime contributes at least $l_p\log p$. A violation with exponent $1+\epsilon$ thus gives approximation exponent $2+\epsilon$ and occurs for only finitely many $u$. The finitely many templates allow a common constant, ineffective. CRT gives the matching upper bound since every prescribed prefix has a legal lift within one full period. For constant strings the targets are the roots of $X^2+3$; (1) improves the elementary exponent two from the norm.

[PROVED — PAPER] **A less regular family.** Even at just one prime, split the required root string into $m$ contiguous pieces each of period at most $K$ (truncations allowed). Uniformly over the pieces and their lengths,
$$
 \log_2^* N\le m+\log_2^* b_0+O_K(1). \tag{2}
$$
Here $\log_2^*$ counts iterations to $\le1$. Thus the minimum diverges whenever $\log_2^* N-m\to\infty$. This bound can be obtained effectively. At turn $t$ a piece of length $l>r$ and period $r\le K$ gives $p^{l-r}\mid u_{t+r}-u_t$ by the common prefix. This nonzero integer has log at most $O_K(4^t\log b_0)$ by the turn formula ($T(b)\le b^4$ here); short pieces obey the same length bound. For $Y=C_K(t+\log_2 b_0+1)$ with a sufficiently large fixed $C_K$, advancing by $l$ gives $Y'\le2^Y$ by this bound. Iterate and use $\log_2^*(C_K(1+\log_2 b_0))\le\log_2^*b_0+O_K(1)$. The possible missing terminal sign at 13 costs at most one turn.

[OPEN] An arbitrary binary string need not have any long bounded-period piece. In particular (2) is not an all-branch divergence estimate. The unrestricted minima increase weakly, and boundedness is equivalent to stabilization at an actual infinite start by determinism (R3-O §3). No appeal to a compatible profinite point implies that stabilization.

## 3. Fixed-place concentration after exact pullback

[PROVED — PAPER] **Theorem 3.** Write $[m]_S$ for the part of $|m|\ne0$ supported on a fixed finite set of primes $S$. On any fresh block with a fixed cap on $a,d,g$, for every fixed nonzero $G\in\mathbb Z[X]$,
$$
 \log [G(b_i)]_S=o(\log b_i) \tag{3}
$$
uniformly as distance $i$ from the left edge tends to infinity, including moving integer starts and nonperiodic blocks. Omit zeros of $G$. The onset need not be effective. It is enough to have a sufficiently long capped **lookback** for each tolerance and sufficiently large current height.

**Proof.** For a word of $k$ rows let $P=f_{i-1}\circ\cdots\circ f_{i-k}$. Its local degree at every finite point is at most two. Indeed, after a critical input $-d/2$, the image $-d^2/(4ag)$ has negative valuation at a prime dividing $a>1$. At an odd such prime it cannot be a later critical input. If that prime is 2 the order is at most $-3$, again impossible for a later $-d'/2$. The negative order at least doubles in magnitude on each further row by the integral numerator and integral divisor. Thus at most one critical encounter is possible. This uses the same critical-value principle as the archive's December 19 `main-r1-r3/SOURCE.md`, here also for nonzero targets.

For $D=\deg G\ge1$, clear $G(P)$ to an integer polynomial $V$. Every root has multiplicity $\le 2D$. For any fixed such polynomial and positive integer $z$ not a root,
$$
 \log[V(z)]_S\le 2D(2+\epsilon)\log z+O_{V,S,\epsilon}(1). \tag{4}
$$
Indeed at each prime choose a closest root in an algebraic closure of the completion. Every other distinct root contributes bounded positive proximity, by the ultrametric inequality and fixed root separations. Include leading coefficients in the constant. Apply the cited Theorem 10 over $\mathbb Q$ to $z$ with these targets, all conjugates available, adding the infinite place with a root as target and ignoring its nonnegative contribution. There are finitely many target selections. The finitely many low or exceptional $z$ with nonzero value are absorbed into the constant. Constants need not be uniform as $k$ varies.

Now **exactly** $b_i=P(b_{i-k})$, so clearing can only increase the finite-place part. For fixed $k$ there are finitely many $P$, and $\log b_i=2^k\log b_{i-k}+O_k(1)$ with cap-dependent constants. First take $k$ large, then let the input height grow, using $x_{i-k}\ge2(3/2)^{2^{i-k}}$. This proves (3); constants $G$ are immediate. An error merely divisible by a growing local modulus cannot be substituted in this argument.

[PROVED — PAPER] **Application to the eight-cycle.** Write $B_j$ for the phase-zero denominators of $(8,11,16,13,16,11,8,13)$ with unit fees and $\Phi$ for its exact return. At every fixed lag $r\ge1$,
$$
 \log[B_{j+r}-B_j]_{\{2,11,13\}}=o(\log B_j)\qquad\text{as }j\to\infty.
$$
(At $j=0$ there is no lookback: lifting a 13-adic fixed point of $\Phi$ gives $\log[B_1-B_0]_{\{2,11,13\}}>\tfrac12\log B_0$ for a legal seed, per R6-RT-OX.) Use the fixed polynomial obtained by clearing $\Phi^r-X$. This is pointwise for each fixed lag, not a maximum over growing lags. In particular a match modulo $4(1024\cdot121\cdot169)^l$ costs $l=o(\log B_j)$. It improves a constant-fraction height allowance in this range without forcing any such match. The argument does not apply the nonpolynomial integral-orbit theorem to a polynomial, or use infinity as a nonexceptional dynamical target.

## 4. A disjoint factor on every row of index 5

[PROVED — PAPER] Put $M_i=n_i^2+3,\ U_i=b_i^2+3a_i^2$ and
$$
 S_0=\{2,3,13,43\},\qquad S=S_0\cup\{7,1423,19,31,3877\},
 \qquad m^*=|m|/[m]_S .
$$
The circle superscript removes only $S_0$. The following is a refinement of R5-O Theorem 4, not a fee estimate.

**Theorem 4.** On any such run,
$$
 M_i^*=M_0^*\prod_{q<i} U_q^*,\qquad
 \log U_i^*=(2+o(1))\log b_i,\qquad
 \log M_i^*=(2+o(1))\log b_i . \tag{5}
$$
The displayed factors on the right of the product are pairwise coprime. Each $U_q^*$ is coprime to **all** denominators and choices in the run, including the final output denominator. Every prime of these factors is $1\bmod3$. The asymptotics are uniform in the same sense as (3), with no exceptional late cuts.

**Proof.** From the adjacent label maps, with $t=a_i/d_i$,
$$
 n_{i+1}=tM_i-n_i,\qquad
 M_{i+1}=M_i\big((tn_i-1)^2+3t^2\big)=M_i U_i/d_i^2.
$$
This identity between actual labels is asserted when the next row exists. Off $S$, a common prime of $M_i,U_i$ would force $2a_i n_i=d_i$ in the field, hence divide $d_i^2+12a_i^2$, either $9961=7\cdot1423$ or $28272=2^4\cdot3\cdot19\cdot31$. This proves disjointness inductively. A prime of $U_i^*$ misses $b_i$, hence all previous denominators and choices by transport. It misses $n_i$ since otherwise it divides $d_i^2+3a_i^2$, equal to $3877$ or $3\cdot3877$. Later it divides $M_j$, hence misses $n_j$ and stays out of the denominators. A root of $-3$ gives a nontrivial cube root of unity via $(-1+\sqrt{-3})/2$. Apply (3) to $X^2+3a^2$ and $(X+d)^2+3a^2$ for the two phases; the latter evaluates to $a^2 M_i$. This proves (5).

[PROVED — PAPER] At a 26-cut $R(b_i)=676 M_i$. With $9\mid b_0$ the R5-O carry
$$
 C_j=(n_j-n_{j+1}-n_{j+2}+n_{j+3})/(b_j/3)^3
$$
therefore contains $M_0^*\prod_{q<i} U_q^*$ for every $j\ge i$ where the requisite probes exist, by R5-O (5). At adjacent probes starting at $i$ the good gcd is exactly $M_i^\circ$. Thus the log size is $(2+o(1))\log b_i$ **at every late eligible cut**, improving R5-O (6)'s deletion of $O(\log(t+2))$ positions. But the product is nested, not a product of all preceding $R$'s. For instance $C_i$ itself has log $5\log b_i+O(1)$ by dominance and three squarings. The cost fits, and the new factors are not merely unspent: they cannot be spent in this run.

[PROVED — PAPER] The exceptional primes have a direct interpretation. At a returning first label $u$ of a turn, the number of consecutive occurrences of its root sign at $p=13$ or $43$, truncated at the end of the observations, is $v_p(u^2+3)$ truncated there. Indeed the unique constant-sign point is the lifted root, $J(\xi)=\xi$, and the other root is a unit distance away. Every application on its ball loses exactly one digit. Do not start this assertion at a nonroot terminal 13-label. By (3) these lengths are $o(\log b_i)$ at all sufficiently late turn starts. This permits rapid switching.

[PROVED — PAPER] **At an exit** there is instead a sharp break. Suppose row $i$ is the last prescribed one and the next positive row has actual phase $s'\ne3/s_i$. Then
$$
 n_{i+1}=t M_i-n_i+e,\qquad e=s'-3/s_i.
$$
Modulo $M_i$ after clearing, $M_{i+1}$ reduces to $e(e-2n_i)$. If $D$ clears both $t,e$, then multiplying $D^2M_{i+1}\equiv De(De-2Dn_i)\pmod{M_i}$ by $De+2Dn_i$ and using $n_i^2\equiv-3\pmod{M_i}$ already gives $\gcd(M_i,M_{i+1})\mid D^3|e|(e^2+12)\mid D^4e^2(e^2+12)$. This nonzero integer is bounded absolutely since the next head is fixed and $0<s'<2$ (the denominator divides that head). Thus continuation cannot retain an arbitrarily large part across the first wrong phase. This does not require it to retain any.

## 5. Nonperiodic paths: an exact lcm increment at the rejected boundary

[PROVED — PAPER] **Theorem 5.** No cap, rise condition, periodicity or non-erasure assumption. Put
$$
 r_i=2a_i-d_i,\quad D_i=b_i-r_i=a_i(n_i-2),\qquad
 W_j=\operatorname{lcm}_{i<j}(n_i-2),\qquad W_0=1 .
$$
Here $D_i$ is local to this section. For each $i$ start a rational comparison trajectory
$$
 z_i=2-s_i,\qquad z_{t+1}=z_t+z_t^2/s_t\quad(t\ge i).
$$
Write $i\to j$ if $i<j$ and this trajectory hits $2-s_j$ at $j$. Let $k$ be the **latest** incoming index at $j$; interpret $2^{k-j}=0$ if there is none. On any one infinite path,
$$
 \boxed{\displaystyle
 \log\frac{W_{j+1}}{W_j}=(1-2^{k-j})\log b_j+
 O_{a_0,b_0}\big((j+1)2^{j/2}\big).} \tag{6}
$$
In particular the lower fractions of log height are $1/2-o(1)$ on every row and $7/8-o(1)$ at even heads. Infinitely many rows give $1-o(1)$. The error statement works for finite prefixes with the same dependence on the start.

**Proof, exact comparison.** For each pair $i<j$ clear the composition $f_{j-1}\circ\cdots\circ f_i=P_{ij}/L_{ij}$ by starting at $P=X,L=1$ and updating
$$
 P\gets P(P+d_t L),\qquad L\gets a_tg_t L^2
$$
simultaneously. With $h=P_{ij}(r_i)$, $L=L_{ij}$, one has $h/(La_j)=z_j$ for the trajectory from $i$. The decisive integer identities are
$$
 D_i\mid Lb_j-h,\quad
 E_{ij}=h-Lr_j,\quad
 \gcd(D_i,D_j)\mid E_{ij},\quad
 E_{ij}=0\ \Longrightarrow\ D_i\mid L D_j. \tag{7}
$$
Indeed $P_{ij}(b_i)=Lb_j$ literally and integer polynomials preserve congruences. The first divisibility is at the **ordinary size of the rejected choice**, not at a modulus built from the head primes. Furthermore $E_{ij}=0$ iff $i\to j$. This is where the sign $2-s_i>0$ supplied by the greedy cell matters.

**Heights.** The row bound gives $a_t\le2^t a_0$, $d_t,g_t<2a_t$. Thus $\log\max(2,h,L,|E_{ij}|)\ll_{a_0}(j+1)2^{j-i}$ by the two updates. Also
$$
 \log b_j=\lambda 2^j+O_{a_0}(j+1),\qquad \lambda>0.
$$
Indeed $\log b_{t+1}-2\log b_t=-\log(a_tg_t)+\log(1+d_t/b_t)=O_{a_0}(t+1)$. Sum the divided differences; positivity follows from $x_j\ge2(x_0/2)^{2^j}$. The same formula holds for $\log D_j$ because $0<r_j<2a_j$ and $b_j>3a_j$. On a finite prefix one can use its terminal divided log as $\lambda$.

**Why only one old index counts.** A subsequent composition on the positive real axis is injective. If $i<k<j$ both hit at $j$, then $i$ hits at $k$; conversely links concatenate. Thus all indices hitting at $j$ form one chain, not a list of independent divisors. Write $V_j=\operatorname{lcm}_{i<j}D_i$. Indices $i<j/2$ cost at most $\sum_{i<j/2}\log D_i=O(2^{j/2})$ in $\log\gcd(V_j,D_j)$. For $i\ge j/2$ not hitting, sum the bounds for nonzero $E_{ij}$ in (7), costing $O((j+1)2^{j/2})$. If there are hits in this latter half then all their $D_i$ divide
$$
 D_k\prod_{\substack{j/2\le i<k\\i\to j}} L_{ik}.
$$
The log of the extra product is again $O((j+1)2^{j/2})$. Conversely $D_k/\gcd(D_k,L_{kj})$ divides the joint gcd by (7). If the last hit is earlier than $j/2$ its entire log is within the error. This proves $\log\gcd(V_j,D_j)=\log D_k+O((j+1)2^{j/2})$ with zero main term for no hit. Pass from $V_j$ to $W_j$ using $W_j\mid V_j\mid W_j\prod_{i<j}a_i$, a log cost $O((j+1)^2)$ at either endpoint. This proves (6).

**Restrictions on the graph.** If $i\to j$ the whole positive comparison through $j$ stays below two. Since $1/z_t-1/z_{t+1}=1/(z_t+s_t)>1/4$ before the hit,
$$
 j-i+2<4a_i/r_i,\qquad s_j<s_i .
$$
Every starting index has finitely many descendants. Every index descends from a source by going backwards, so infinitely many sources are necessary. This proves the full-increment subsequence.

For a one-step hit the comparison denominator after one row is $2r_i/g_i=r_{i+1}$. Since $(r_i,g_i)=1$ and $g_i$ is odd, $g_i=1$. Thus $a_{i+1}=d_i$ and $d_{i+1}=4(d_i-a_i)$, making $a_{i+1}$ odd and $a_i$ even. For a two-step hit from an even head, the first comparison denominator must also be integral: a negative valuation cannot recover under any $f_t$. Again $g_i=1$. Now $d_i=a_{i+1}$ is odd and $(2r_i,d_i)=1$. Integrality of the second comparison denominator forces $d_i\mid 2r_i+d_{i+1}$. The quotient, equal to $z_{i+1}+s_{i+1}$, is positive, even and less than four, hence two. This is a hit at $i+1$, forcing another one-step hit from an odd head, impossible. Thus even landing heads have no incoming lag one or two, as claimed.

[PROVED — PAPER] In particular, summing (6) backwards in pairs gives
$$
 \frac{\log W_{j+1}}{\log b_j}\ge
 \begin{cases}3/2-o(1)&a_j\text{ even},\\5/4-o(1)&a_j\text{ odd}.\end{cases}
$$
Indeed successive pairs contribute at least $7/8+1/4$ or $1/2+7/16$ times the log at their right edge up to the accumulated errors, and the pair scales have ratio $1/4$ backwards. The sum of all errors is $O((j+1)2^{j/2})$ with start-dependent constant.

[PROVED — PAPER] **Separation from actual spending.** In (6) one may adjoin to $W_j$ the product $b_0\prod_{t=0}^{m}n_t$ by lcm, for the purpose of measuring the increment due to $n_j-2$ alone. For $j\le m$ the additional log loss is at most
$$
 O_{a_0}\big((m+1)2^{m-j}\big).
$$
For the past use $b_0\prod_{t<j}n_t=b_j\prod_{t<j}g_t$, $(D_j,b_j)\le r_j$, and $\prod_{t<j}g_t\le 2^j a_0$. At $j$ use oddness. For $t>j$ a common divisor of $D_j,n_t$ divides $P_{jt}(r_j)+L_{jt}d_t$ by (7); this integer is strictly positive and has the stated summable height bound. Thus even up to $m=2j-\lceil3\log_2(j+2)\rceil$ the extra loss is $o(\log b_j)$ on a fixed path. This concerns the lcm increment, not an assertion that the quotient is coprime to the lcm.

[EXACT COMPUTATION] Links are not just formal possibilities. The starting pairs $(2,7),(7,361),(11,893)$ give respectively the links $0\to1$, $0\to2$, and $0\to3,0\to4,3\to4$ in the tested prefixes. For the last example the heads start $11,20,21,16,27$; the first comparison denominators are $2,4,5,5,10$. Conversely the two index-5 phases first reach $z\ge2$ after $6,11$ rows, with no intervening hit. For the eight phases of cycle 0 the corresponding times are $3,3,1,2,1,1,4,1$, also without hits. These two periodic words therefore have full log increments at every late row if realized indefinitely. The verifier also checks (7), chain nesting and the finite lcm bounds on the 5024-peak and nine-paid-row examples.

[OPEN] The argument covers $a_i\to\infty$, unbounded excursions returning to small heads and bounded nonperiodic high paths alike. At a return $a_i\le A$ no outgoing link can have lag $\ge4A$, even if the continuation has no cap. But large factors in the *rejected* choices are not forced into any future fee. Nor does (6) force large new **bases**, as opposed to prime-power levels. There is no contradiction from simply adding their log weights to the denominator inventory.

## 6. Adversarial gate and provenance

[PROVED — PAPER] **R4-P Theorem 5.** That construction is for cycle 0, not index 5. Compare it at the actual eight-row return, not by assigning it a fictitious index-5 raw word.

* **Tree and templates (§§1–2).** A local finite pass, a count of children, or a restriction on matching a periodic template does not exclude this model. Its square markers are not eventually periodic. The algebraicity proof for a periodic point uses a *fixed rational polynomial*, not isometric conjugacy. Even for the original map the model passes $L_j=K+j$ turns from each separate $B_j$. If $B_{j+1}=\Phi(B_j)$ exactly, failure at turn $L_j+1$ from $B_j$ implies failure at turn $L_j$ from $B_{j+1}$, contradicting its prescribed survival. This is the precise concatenation step lost. The terminal 13-test and the finite minimum here concern one uninterrupted block only.
* **Pullback and norm (§§3–4).** In the model $B_{j+1}-\Phi(B_j)=h_jB_j^2>0$. Even for one turn the polynomial pulled back from the next value is not the value at that next integer. Fixed-lag small valuations alone are insufficient: disjoint marker balls give the model such bounds already. For the carry mechanism, the analogous transport of any fixed integer polynomial $V$ with denominator clearer $L$ requires $L V(B_{j+1})=L V(\Phi(B_j))$; for $V=X^2+c$, $c>0$, the error is strictly positive. The index-5 norm factorization specifically requires its own two alternating maps, not just growth or conjugacy.
* **Rejected boundary (§5).** Here $r_0=5$ at phase zero. With $P/L=\Phi$ as cleared in (7), the model would need $B_j-5\mid L B_{j+1}-P(5)$. The residue is $25 L h_j$, strictly between zero and $B_j-5$ eventually since $L$ is fixed and $h_j\le Q_{K+j+2}$ grows at most exponentially. So the exact transport test fails, despite the congruence modulo $B_j^2$ of the error. The link graph alone, computed from phases, still passes and is insufficient. No claim that the model violates the asymptotic numerical inequality (6) by itself is needed or made.

[PROVED — PAPER] **R5-O Theorem 5.** Write $B,N$ for a proposed 26-row and $\delta=26N-B-43$. The model has $\delta>0$ of order $B^{15/16}$ at large heights.

* **Tree and templates.** Its label $N$ is not the forced $u=(B+43)/26$. Even if the integer $B$ separately starts a legal block, that block is not the proposed trajectory. Using just the abstract sign tree, or imposing (1) only for short matches, would not separate a rapidly switching model.
* **Pullback and norm.** Its first row gives $B'=BN$ instead of $B(B+43)/26$, an error $B\delta/26$. The next row also increases the proposed output relative to its polynomial prediction. The index-5 identity $676(N^2+3)=R(B)$ already fails strictly. Thus the link to the actual carries cannot be supplied by the balanced cubic conditions. The fixed-place smallness estimates or factor sizes **alone** are insufficient tests.
* **Rejected boundary.** Here $r=9$, and the required residue $26 B'-9(9+43)$ modulo $B-9$ is $9\delta$, again strictly positive and smaller than the modulus eventually. In particular no appeal to an unspecified failure of higher-order congruences is needed. Just as for R4-P, the label graph has no links and cannot by itself certify exactness.

[EXACT COMPUTATION] **Reproduction.** From the lab root with assertions enabled:

    python3 -B theory-exploration/round6/r6-O/verify_r6_o.py

The finite R4-P control uses the original seed $24292165005$, then perturbs its return by $B^2$; this is a check of the error form, not a reconstruction of the infinite conjugacy. The R5-O control reconstructs the initial progression at $9\cdot5^{100}$ and checks the wrong boundary residue and wrong norm. The norm controls start at $1279823121495$, $798826915100096307$, and the 13-turn minimizer. Initial and final bit lengths of the accumulated product (initial $M_0^*$ and then all tested $U_i^*$) are $(43,4452),(57,27633),(155,46002)$. The verifier checks the good carry gcd and persistence on literal rows, and the exit bound at $2531$ and $6327$. Final line: `[EXACT COMPUTATION] PASS`, exit status 0. The asymptotic theorems rely on proofs, not the replays.

[PROVED — PAPER] **Scope of inputs.** R2-O §§1–2 and R3-O §§3–4 supply the fee conventions, three-adic stabilization and the earlier local comparison. R4-O and revised R5-O §§5–6, with R5-redteam §3, fix the meaning of the ordinary versus projected integers; no use is made of the old uncorrected overlap coefficient. R4-P §§4–5 supplies the error model. Note 01's factorial anchors are not available for one seed, and the square-tail transfers of notes 02–05 do not give independent observations here. The archive's December 19 pair-difference analysis (`main-r1-r3/R2_GLOBAL.md`) treats many lags; (3) instead fixes the polynomial and removes exceptional times. The December 21 cycle-precision and December 22 prime-inventory and carried-fee results do not require expenditure of the factors in (5) or (6). No other Round 6 track is used.

## xhigh Recommendation

[OPEN] **No.** The unrestricted tree still allows unrelated nonperiodic signs at both primes. Neither a uniform pointwise estimate on a fixed target nor the rejected-choice lcm law supplies a reason that such signs must eventually enter a short list of templates. The missing theorem is divergence of the minima in Theorem 1 without a restriction on the signs. Even that would exclude only this particular high cycle.

## Handoff Candidates

[PROVED — PAPER] **First:** Theorem 5, especially the exact chain formula (6), the two-step parity exclusion and the simultaneous bound against future actual choices. This is independent of Roth and of periodicity.

[PROVED — PAPER] **Second:** Theorems 3–4 together, for the pointwise disjoint growth of the carry factors on finite runs with arbitrary starts. Check separately the fixed lookback before taking the height limit and the prime exclusions in (5).

[EXACT COMPUTATION] **Third:** Theorem 1's terminal convention and the 19-turn certificate. An independent implementation should minimize without the next gap and compare against the separate extra-gap control, not conflate their minima.
