SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude  
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R10-O · Simultaneous unit hits and the arithmetic of their return

## 1. Executive summary

[PROVED — PAPER] **Realizability, not just a residue graph.** On the repeating word
$$
 H=(60,107,176,157,64,59,32,37),\qquad g_i=1,
$$
one profinite orbit has simultaneous critical hits at **3 and 5 on three consecutive rows every lap**. Both primes return in head 60. Both local returns contract on open disks. In fact the simultaneous hits are compulsory on every complete phase-1 lap of any infinite realization of this word, excluding an incomplete initial fragment at an arbitrary rotation. Yet the word admits **no L3 progression**, and no ordinary L4 start can use an eventually periodic branch sequence at even one of five other odd primes. Arbitrarily long ordinary prefixes exist. These conclusions use the finite residue calculations in §3.

[PROVED — PAPER] **Cross-prime cost.** A unit hit can force a later denominator factor to depth twice its order, up to an explicit cutoff. Returning to a head at that prime then costs at least twice the acquired depth in fee digits. This combines across primes and with nonunit hits, even with no head bound. An ordinary joint example pays 225 where the R9 nonunit-hit count charges 1. Other hits need not cause any payment, as $H$ demonstrates.

[PROVED — PAPER] **CycleExclusion and HighExclusion.** The defect estimate in §5 applies to every putative infinite ordinary orbit, periodic or not. The derivative numerator at row $i$ has almost all its logarithmic size left after removing overlap with all earlier derivative numerators and all other such numerators, denominators and choices up to $(2-\epsilon)i$ for fixed $0<\epsilon<1$. In $N$ rows the choices and derivative numerators jointly require at least $3N/2-O(\log N)$ distinct prime bases. This counts primes, not a lower bound of that relative size on a radical.

[OPEN] These are restrictions, not a decision of either target. Here CycleExclusion includes excluding ordinary realizations of the residual low cycles; HighExclusion must also handle arbitrarily late heads at least 43, including bounded high words like $H$ and unbounded paths. No classification under 43 is needed below. There is no L4 example of infinite simultaneous hits here, no general exclusion of L3, and no proof of L5.

## 2. Model and scope

[PROVED — PAPER] Labels cover the statement, proof, displays and table up to the next label. L3 means that at one fixed head all sufficiently large admissible ordinary starts in a nonempty progression survive indefinitely with the stated restrictions. L4 asks for even one ordinary infinite start. L5 is termination for every allowed input. A profinite path is a compatible system of local coordinates, not an open family or a positive integer.

[PROVED — PAPER] Start with a reduced rational in $(0,1)$ of odd denominator. At each step subtract the largest eligible unused odd unit fraction. On an infinite run the chosen labels increase since smaller unused labels were ineligible. Infinitely many odd labels must be skipped by divergence of the odd harmonic series. At such skips the reciprocal threshold exceeds the skipped unused label; hence eventually a fresh cut occurs with $x=b/a>3$ and all used labels below $x$. At a fresh positive row let $n$ be the least odd integer at least $x$. Set
$$
 r=an-b,\quad g=\gcd(r,bn)=\gcd(r,b^2),\quad
 a'=r/g,\quad b'=bn/g=F(b)=b(b+r)/(ag),\quad D=2b+r.
 \tag{1}
$$
[PROVED — PAPER] A zero gap terminates. Otherwise $0<r<2a$, $r\equiv a-b\bmod 2a$, and $(a,r)=1$, proving the gcd identity by multiplying $bn$ by $a$ modulo $r$. Fees are odd, consecutive heads coprime and of opposite parity, and $a=1$ terminates. With $s=r/a$, $x'=x+x^2/s>n$, so freshness persists. For $N>0$,
$$
 G_N=\prod_{i<N}g_i<2^N a_0/a_N.
 \tag{2}
$$

[PROVED — PAPER] In the product of the $p$-adic integer rings require the same ordinary heads, gaps, fees, gap congruences, exact divisions and reducedness, with odd denominators. Every finite prefix can be replayed by arbitrarily large ordinary starts: its decisions use finite residues, and one pulls these back through each division by retaining extra digits equal to the valuation of its divisor. The Chinese remainder theorem (CRT) and $b_0>3a_0$ suffice. This argument supplies no bound on the least lifts as the prefix grows.

[PROVED — PAPER] For odd $p$, let $E_i=v_p(b_i)$, $W_i=v_p(D_i)$, $v_p(0)=\infty$. A critical hit has $W_i>E_i$; it is a unit hit at $p$ if $E_i=0$, in which case $p\nmid a_i r_i g_i$. At a critical hit a global unit fee $g_i=1$ forces a unit hit at $p$, not conversely. The examples of simultaneous hits below have global unit fees at the hit.

## 3. Theorem A · A joint critical word, with five independent obstructions to openness

[PROVED — PAPER] Number $H$ from phase 0, with $r$ equal to the next head cyclically. Its adjacent heads pass (1)'s gap, gcd and parity tests. At any odd prime in the heads, an infinite realization must have units at **every** denominator and label: otherwise the factor persists by $b'=bn$ to a head requiring a unit. Each such prime occurs in just one head to order one.

[EXACT COMPUTATION] Cut just after that head at the indicated phase. For each nonzero input residue $x\bmod p$, iterate $x(x+r)/a$ on the first seven rows modulo $p$, rejecting zeros, and require $x=-r\bmod p$ at the last input. The complete lists are:

|$p$|cut|allowed residues|critical phases on each listed branch|
|---:|---:|---|---|
|3|1|2|1,2,3,4,5,6|
|5|1|1,3|3,4,5|
|11|3|4,5,6,7,8,9|none|
|37|0|1,3|none|
|59|6|4,18|none|
|107|2|16,41,65,78,86,99|none|
|157|4|25,73|none|

[EXACT COMPUTATION] On the two critical places compute before the last division modulo $p^3$, including division by the prime-to-$p$ part of the last head. For **all** lifts of the listed inputs the output modulo $p^2$ is $c_3=5$ or $c_5=18$, respectively. Starting at those residues the eight $D$ residues in phase order $1,2,\ldots,7,0$ are
$$
 (6,3,3,6,6,3,5,7)\bmod9,\qquad
 (12,19,20,20,5,19,13,13)\bmod25.
$$

[PROVED — PAPER] **Why this lifts.** The secant factor on one row at two inputs $x,y$ is $(x+y+r)/a$. In a common simple branch all numerator factors are units and the block loses exactly one digit. The depth-one disk maps bijectively onto $\mathbb Z_p$: differences of order $h\ge1$ have output order $h-1$, giving injections and hence bijections at each finite normalized precision. Inverse branches contract. A repeated branch gives a periodic local point by nested balls shrinking to one point; arbitrary infinite branch lists work as well.

[PROVED — PAPER] At 3 and 5 the listed disks return into $c_p\bmod p^2$ inside an allowed disk. For two inputs there, the displayed residues give secant numerator orders exactly one at marked rows and zero elsewhere, since the first seven divisions are units. The return adds **exactly 5 and 2 digits**, respectively, to the order of a nonzero difference. It maps the closed disk strictly contractively into itself, so iterating gives a Cauchy sequence with a unique fixed point. Thus these are sustained critical hits, not just solutions of a one-digit forward test.

[EXACT COMPUTATION] At 2 use consecutive phases $(m,R,t)$ with $m$ odd, $R$ even and $d=2^{v_2(R)}$. The odd input residues $x\bmod d$ satisfying $x(x+R)\equiv m(R-t)\bmod 2d$ are:

|phase of $m$|$d$|residues|
|---:|---:|---|
|1|16|1,15|
|3|64|9,55|
|5|32|11,21|
|7|4|1,3|

[PROVED — PAPER] For two inputs in one listed disk the first numerator of the secant has order one since $4\mid d$; the second is odd. The first output satisfies the even-head label test at 2 by the congruence above. The second output is odd. The pair loses $v_2(R)-1$ digits and maps onto all odds by the same finite bijection argument. Repeating a choice per pair yields a periodic path. Rotate every local periodic path to phase 1. At primes outside the heads every map is integral and no fee or head imposes a condition. This constructs one infinite profinite path with simultaneous critical phases 3, 4, 5 and proves arbitrary finite ordinary replay. The table proves necessity on complete phase-1 laps of $H$ (phases $1,2,3,4,5,6,7,0$), not on an isolated initial suffix.

[EXACT COMPUTATION] One ordinary lap starting at phase 1 has
$$
 (a,b)=(107,5034950835099344977073).
$$
[EXACT COMPUTATION] The verifier constructs the denominator by CRT, then reselects each actual least odd label. The CRT modulus is $39991795252372873789440$; the last denominator has 16703 bits. This is one lap, not a claim that this seed continues indefinitely.

[PROVED — PAPER] **L3 exclusion.** At each simple prime let $m_p$ be its number of listed residues. From the indicated cut the fraction of $\mathbb Z_p$ passing $k$ consecutive listed branches is $(m_p/p)^k$ by disjoint inverse disks. Its limit is zero. A progression at any rotation would give an initial disk at this prime after refining for reducedness. Every finite failure on it would replay by CRT. Its image at the cut contains a disk: the fixed finite composition is a nonconstant rational polynomial, and around a point of nonzero derivative a sufficiently deep disk maps onto a disk. Indeed, after scaling by radius times derivative, the linear coefficient is a unit and all higher coefficients vanish modulo $p$, so successive digits lift uniquely. This contradicts the fractions above. This proof concerns a fixed word, not an adaptive union of words.

[PROVED — PAPER] **L4 joint restriction.** Write $B_j$ for the phase-1 denominator on lap $j$, starting at $j=0$. For each simple prime use its most recent cut at or before that phase, and record the actual residue there. For $1\le i<j$ let $L_p(i,j)$ count equal consecutive symbols from those two cuts. Infinite agreement at any one prime forces equality of the ordinary cut denominators by inverse contraction, impossible by growth. In particular no one of the five symbol streams is eventually periodic. A finite match gives order $L_p$ at the cuts; transport forward to phase 1 does not divide by $p$, so gives at least that order there. At the two critical places the differences have exact orders
$$
 v_p(B_j-B_i)=v_p(B_{j-i+1}-B_1)+(i-1)d_p,\qquad
 (d_3,d_5)=(5,2).
$$
[PROVED — PAPER] In addition $B_i$ divides every later denominator and is prime to every head. Reduce (1) modulo $B_i^2$ from that cut: the linear multipliers $a_{t+1}/a_t$ telescope to one. All the following factors are therefore independent:
$$
 B_i^2\,3^{2+5(i-1)}5^{2+2(i-1)}
 \prod_{p\in\{11,37,59,107,157\}}p^{L_p(i,j)}
 \ \mid\ B_j-B_i,\qquad
 0<B_j-B_i<B_0^{256^j}. \tag{3}
$$
[PROVED — PAPER] The upper bound uses $n<b$ on $H$. Thus even irregular joint itineraries with unbounded $\sum_p L_p(i,j)\log p/256^j$ are excluded. For instance at 157 choose residue 25 except at markers $t_0=2$, $t_{k+1}=t_k+3+(k+1)256^{t_k+2}$ where it is 73. Index the marker stream by the lap of the associated phase 1. The two starts $t_k+1,t_k+2$ match to the next marker in the later stream. The growing gaps exclude eventual periodicity; (3) excludes this itinerary although it lifts locally. The other simple primes can independently use irregular lists.

[EXACT COMPUTATION] **Low-cycle control.** On $O=(8,11,16,13,16,11,8,13)$ with unit fees the 11-blocks from phases 2 and 6 of length four admit residues $\{4,5\}$ and $\{1,3,6,8,10\}$ under the same unit test. Only 10 at phase 6 is critical. All its lifts modulo 121 output 7 modulo 11, outside $\{4,5\}$.

[PROVED — PAPER] Thus an infinite $O$ path cannot use this critical escape at 11. As above the surviving simple branches exclude L3 and an eventually periodic 11-stream at L4. This complements, rather than replaces, the 13-test in [R9-O §4](../../round9/r9-O/report.md). No enumeration of small-support bridge graphs is used.

## 4. Theorem B · A joint fee inequality charging unit hits

[PROVED — PAPER] For $i+1<N$ put
$$
 K_i=4a_i g_i r_{i+1}-r_i^2,\qquad
 D_i^2+K_i=4a_i g_i(b_{i+1}+r_{i+1}).                    \tag{4}
$$
[PROVED — PAPER] The defect $K_i$ is nonzero since $a_i>1$ is coprime to $r_i$. At a unit hit with $p\nmid r_{i+1}$ define
$$
 h_{p,i}=\min(2W_i,v_p(K_i)),
$$
and otherwise put $h_{p,i}=0$. Then $E_{i+1}=0$ and $E_{i+2}\ge h_{p,i}$ in the hit case: $b_i+r_i$ is a unit, $a_{i+1}\mid r_i$, and $g_{i+1}$ is a unit there. This proves the claim by (4), with equality for unequal orders in the minimum. The certificate uses the two gaps and the hit depth, not the factorization of a later label.

[PROVED — PAPER] For each odd prime with finite denominator orders in the segment write
$$
 A_p=\sum_{i<N}(E_{i+1}-E_i)_+,\quad
 P_p=\sum_{i<N}(E_i-E_{i+1})_+,\quad
 T_p=\sum_{i<N:\ W_i>E_i>0}E_i .
$$
[PROVED — PAPER] A drop from $E$ to $E'$ requires $v_p(n)=E$: if the orders are unequal, subtracting the two reduced fractions leaves the larger denominator order. In a drop the fee pays $2E-E'\ge2(E-E')$. On a nonunit critical row $v_p(r)=v_p(b+r)=E$, the fee pays $E$ and the order stays $E$. Thus
$$
 v_p(G_N)\ \ge\ 2P_p+T_p
 = 2(A_p+E_0-E_N)+T_p,\qquad
 A_p\ \ge\ \sum_{i+1<N} h_{p,i}.                         \tag{5}
$$
[PROVED — PAPER] The last inequality charges distinct increments at rows $i+1$. More generally one may charge any collection of disjoint rises from a unit to order at least $h$ at a later cut, using the sum of their $h$'s instead. One must not count overlapping certifications of the same rise twice.

[PROVED — PAPER] **Settled version without a boundary term.** For each selected odd prime take a subinterval $[l_p,u_p)$ inside $[0,N)$ between two $p$-heads, not necessarily consecutive. Unselected primes contribute exponent zero. Both endpoint orders are zero; all intermediate orders are finite even locally, since a zero coordinate could never recover. Let $H_p$ be the sum of the $h$'s for which $l_p\le i$ and $i+2\le u_p$. Let $T_p^*$ count the above weighted nonunit hits inside it, and $B_p$ count consecutive $p$-head corridors therein containing such hits. Then
$$
 \prod_p p^{\,T_p^*+2\max(H_p,B_p)}\ \mid\ G_N
                   < 2^N a_0/a_N .                          \tag{6}
$$
[PROVED — PAPER] Indeed each counted corridor needs a rise of at least one, and (5) also gives the rise lower bound $H_p$. One can even sum the separate maxima over consecutive corridors for charges wholly inside them. Formula (6) dominates the $3B_p$ exponent of [R9-O §2](../../round9/r9-O/report.md) on the same intervals. Different primes may use overlapping time windows. In particular (5) charges activations before a later return even if there has not yet been a first head visit, by stopping at a unit endpoint.

[PROVED — PAPER] **Uncapped exclusion.** If settled charges at both 3 and 5 each reach $N/7-O(1)$ along a common sequence $N\to\infty$, then $225^{N/7-O(1)}\le G_N<2^N a_0$, impossible since $225>2^7$. The charges here are $H_3,H_5$; synchrony is not required. Even without prescribed return times, suppose the **number of positive triggers** at each of 3 and 5 reaches $N/7-O(1)$ along a common sequence of prefixes. A positive trigger at $i$ has $E_{i+1}=0<E_{i+2}$, so another at that prime cannot occur at $i+1$ or $i+2$. Every subsequent trigger begins with a unit, so every earlier trigger at that prime has already returned to a unit by then. At most the final trigger per prime needs to be discarded when counting events with weight one. This latter proof works for interleaved event counts as well, without assuming bounded gaps between head visits.

[EXACT COMPUTATION] **Strictness on an ordinary orbit.** Starting at $572/6310610131$ the first three gaps are $1033,2048,3375$ and fees $1,1,225$, ending at head 15. The first derivative numerator is $12621221295$, and $K_0=3618735$. At both 3 and 5 the initial hit has $h=1$, the second input is a unit and the third has order one. On the third row $W=E=1$ at both places, so there was no nonunit critical hit. Formula (5) already requires the whole 225. In contrast $26/3677$ has gaps $41,14,15$, fees $1,1,15$, $K_0=-225$ and $225\mid b_2$; it reaches head one without clearing both powers.

[PROVED — PAPER] The second example shows why it is wrong to tax an unsettled rise as though the path had returned. On $H$ both places remain units forever and every corresponding charge vanishes. The theorem does not assert that every unit hit causes a fee.

## 5. Theorem C · Ordinary prime-power separation without a numerator cap

[PROVED — PAPER] Fix a putative infinite ordinary start. For $i<N$ define the positive integer
$$
 M_{i,N}=\left(\prod_{0\le j<N,\ j\ne i}D_j\right)
          \left(\prod_{t=0}^N b_t a_t\right)
          \left(\prod_{t<N} n_t g_t\right).
$$
[PROVED — PAPER] With implied constants depending only on the start,
$$
 \log\gcd(D_i,M_{i,N})
 \ll (i+1)2^{i/2}+(i+1)2^{N-i}+(N+1)^2.                     \tag{7}
$$
[PROVED — PAPER] In particular for $N=2i-\lceil 2\log_2(i+2)\rceil$ and large $i$, the quotient $D_i/\gcd(D_i,M_{i,N})$ retains $1-o(1)$ of $\log D_i$. The same holds for every shorter horizon $N>i$. This excludes recycling even a fixed positive fraction of that log mass along infinitely many rows by these deadlines. The comparison uses products with multiplicity, not just one largest old exponent.

### Proof

[PROVED — PAPER] **Height.** From (1)–(2), $\log(a_i g_i)=O(i+1)$ and
$\log b_{i+1}=2\log b_i+O(i+1)$. Summing the divided differences gives $\log b_i=\lambda 2^i+O(i+1)$ with $\lambda>0$ because $x_i\ge2(x_0/2)^{2^i}$. Both $\log n_i$ and $\log D_i$ have the same estimate.

[PROVED — PAPER] **Squared critical comparison.** Start at $t=i+1$ with
$$
 U=-r_i^2,\qquad V=4a_i g_i.
$$
[PROVED — PAPER] Advance by $(U,V)\gets(U(U+r_t V),a_tg_t V^2)$, always using the old pair on the right. At each $t>i$,
$$
 D_i^2\mid V b_t-U,\quad
 \gcd(D_i^2,b_t)\mid U,\quad
 \gcd(D_i^2,D_t)\mid 2U+r_t V.                               \tag{8}
$$
[PROVED — PAPER] This starts with $V b_{i+1}-U=D_i^2$. The next difference is $(Vb_t-U)(Vb_t+U+r_tV)$. No unit inversion is needed, even at paid primes. In particular (8) gives a word-only obstruction to repeated unit hits: for any set of primes hitting at both $i,t$, the **joint** product $\prod_p p^{\min(2W_i,W_t)}$ divides the same nonzero defect $2U+r_t V$. This works on local paths too, interpreted as divisibility at each prime.

[PROVED — PAPER] To see nonvanishing, take a prime dividing $a_i$. At an odd such prime $U/V$ initially has negative order; if using 2 the order is at most $-3$. Negative order at least doubles in magnitude under subsequent maps $F_t$ because $r_t$ is integral. Thus the rational comparison can never be zero or $-r_t/2$. This is the critical-value argument of [R6-O §3](../../round6/r6-O/report.md); here its use is to control simultaneous products, not to invoke a fixed-alphabet approximation theorem.

[PROVED — PAPER] Write $L_t=\log\max(2,|U|,V)$. Then $L_{i+1}=O(i+1)$ and $L_{t+1}\le2L_t+O(t+1)$, hence both nonzero defects in (8) have log absolute value $O((i+1)2^{t-i})$ by the convergent sum of $(k+1)/2^k$. The same bounds apply to $\log\gcd(D_i,b_t)$ and $\log\gcd(D_i,D_t)$.

[PROVED — PAPER] **Product accounting.** For $j<i/2$ bound old derivative overlaps by $\log D_j$; for $i/2\le j<i$ apply (8) from $j$ to $i$. The sums are $O((i+1)2^{i/2})$. From $i$ forward sum the geometric bound through $N$. For $t\le i$, $b_t\mid G_i b_i$ and $\gcd(D_i,b_i)\mid r_i$, costing $O(i+1)$ per old denominator. Since $n_t\mid g_t b_{t+1}$ the choices add at most another copy of the denominator bound plus the log fees. Heads and fees cost $O((N+1)^2)$ outright. Using $\gcd(x,yz)\le\gcd(x,y)\gcd(x,z)$ proves (7).

### A count of distinct bases, not merely a size estimate

[PROVED — PAPER] For every large $N$, put $J=\lceil N/2+3\log_2(N+2)\rceil$ and form a pool of separately indexed integers
$$
 \mathcal P=(n_0,\ldots,n_{N-1},D_J,\ldots,D_{N-1}).
$$
[PROVED — PAPER] For each member $q$, let $Q(q)=q/\gcd(q,\prod_{\text{other slots}}q')$. A prime in $Q(q)$ has exponent at that slot strictly larger than the **sum** at all other slots, so the quotients are pairwise coprime. By (7) the derivative slots have nontrivial quotients uniformly for $i\ge J$: the future term relative to $2^i$ is $O(N2^{N-2J})$.

[PROVED — PAPER] For a choice slot $n_k$ the overlap with other choices costs at most $\log G_N$. Indeed at a prime list the orders in $b_0,n_0,\ldots,n_{N-1}$, of sum $S$ and maximum $M$. The subtraction identity $a_N/b_N=a_0/b_0-\sum_{t<N}1/n_t$ gives $v_p(b_N)\le M$. Hence $v_p(G_N)=S-v_p(b_N)\ge S-M$; the overlap of any one slot with all others is at most $S-M$ by separating a largest slot.

[PROVED — PAPER] For $j>k$, $n_k\mid G_j b_j$, so each $\log\gcd(n_k,D_j)=O(N+1)$. For $J\le j\le k$ use $n_k\mid g_k b_{k+1}$ and (8) from $j$ to $k+1$. Thus all losses at choice $k$ total
$$
 O\big((N+1)^2+(N+1)2^{k+1-J}\big).
$$
[PROVED — PAPER] This is uniformly $o(2^k)$ for $k\ge\lceil3\log_2(N+2)\rceil$. We have therefore proved
$$
 \omega\left(\prod_{i<N}n_i D_i\right)\ \ge\
 \tfrac32 N-O(\log N),                                      \tag{9}
$$
where $\omega$ counts distinct prime divisors. For an additional conclusion select one prime per derivative quotient. At most one is 2; at most $O(N/\log N)$ divide $G_N$, since $m$ distinct primes have product at least $\prod_{j=1}^m(j+1)$ and (2) bounds its log by $O(N)$. For every remaining selected prime, $p\mid D_i$ implies $p\nmid b_i$ (otherwise $p\mid r_i,g_i$). Thus at least $N/2-O(N/\log N)$ **different odd primes** undergo a denominator-unit critical hit in the final portion, without any payment at those primes in the prefix. This does not say they are recurrent head primes, nor that the entire row fee is one.

[EXACT COMPUTATION] For the single lap in §3, putting all eight labels and all eight derivative numerators in one pool gives 16 pairwise coprime quotients; the smallest bit length is 66. This finite control is not used to infer (9).

[OPEN] Neither the assignment by dominant exponents nor (7) proves that every assigned base is new, that its entire power survives unchanged, or that a later head must use it. An enormous unused supply is compatible with a small recurrent subset.

## 6. Theorem D · A finite-content profinite path that fails the ordinary size test

[PROVED — PAPER] In §3 choose the periodic local points at every prime of $S=\{2,3,5,11,37,59,107,157\}$. Use phase 1 as time zero. At all other primes simultaneously follow the positive rational sequence $z_i=U_i/V_i$ in lowest terms given by
$$
 V_0=2\prod_{p\in S}p,\qquad U_0=1000V_0+1,\qquad
 U_{i+1}=U_i(U_i+r_iV_i),\quad V_{i+1}=a_i V_i^2 .
$$
[PROVED — PAPER] Here indices follow the rotated word. Since every head divides a power of $V_0$, both numerator factors stay units at $S$, and all denominator primes are in $S$. Thus these are indeed reduced fractions. They supply legal integral coordinates outside $S$ with the prescribed gaps, and no change to the active coordinates. Only the local coordinates, not these rationals in isolation, are used as a path.

[PROVED — PAPER] For a tuple $w$ write $C(w)=\prod_p p^{v_p(w_p)}$ when finite. The local denominators and labels at $S$ are units. Outside $S$ the labels equal $(U_i+r_iV_i)/(a_iV_i)$. Thus for this single path
$$
 C(b_i)=U_i,\quad C(n_i)=U_i+r_iV_i,\quad
 C(b_{i+1})=C(b_i)C(n_i).
$$
[PROVED — PAPER] These contents even have the ordinary scale: $z_0/a_0>3$ and the threshold recurrence gives $1<C(n_i)/C(b_i)<1+2/(z_i/a_i)$, tending to one. The labels are pairwise coprime since each new factor is coprime to $U_i$. But the ordinary additive identity $a_i C(n_i)=C(b_i)+r_i$ already fails.

[PROVED — PAPER] There is a separate diagnostic using the hits themselves. No periodic active coordinate has $D_i=0$: that would start at the rational critical input $-r_i/2$ and return to it after a lap. Rational equality in any completion would imply rational equality, contrary to the negative-order argument of (8). Hence $C(D_i)$ is finite. Outside $S$ its contribution is $(2U_i+r_iV_i)/2$ since the numerator has order one at 2 and zero at the odd primes of $S$. At the three synchronized phases the active contribution is at least 15. Consequently on this path
$$
 C(D_i)/C(b_i)>15
 \quad\text{at each synchronized phase},\qquad
 2<D_i/b_i=2+r_i/b_i<8/3
 \quad\text{on every positive fresh ordinary row with } b_i>3a_i.                         \tag{10}
$$
[PROVED — PAPER] The pre-fresh input $2/3$ chooses $3$ and gives $D_i/b_i=3$; a zero gap gives $2$. Neither satisfies the strict bounds. In particular this finite-content path cannot be diagonal. Finite CRT replay matches residues at any prescribed finite list of places, **not** contents over all primes. This construction follows the content distinction in [R3-O §4](../../round3/r3-O/report.md), now with genuine simultaneous critical contraction and a derivative size violation. It separates one point from ordinary starts; a different choice of local coordinates on $H$ is not excluded by (10).

## 7. External literature and priority

[PROVED — PAPER] The convention used here agrees with the unused-denominator formulation in [Formal Conjectures, Erdős 282](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/282.lean). A secondary [Pihko reading note](https://erdosproblems.ai/wiki/library/unit_fractions/pihko_2001_remarks_greedy_odd_egyptian_fraction_algorithm) distinguishes an initial repetition convention. No transfer of a termination claim between conventions is used.

[OPEN] External priority for the word, inequalities and separation estimates is unverified. The literature check was limited, not a systematic search. Internal antecedents include [R2-O §1](../../round2/r2-O/report.md) on choice factors, [R6-O §§3,5](../../round6/r6-O/report.md) on critical escape and polynomial comparison, [R8-G §7](../../round8/r8-G/report.md) on inverse branches, and [revised R9-O](../../round9/r9-O/report.md) with its [audit](../../round9/r9-redteam/report_O.md) on relative hits, fees and ordinary matches. No new kernel verification or external review is claimed.

## 8. Seven-point assessment

[PROVED — PAPER] **A.** (1) Strength: existence locally, necessary restrictions at L3/L4. (2) Scope: fixed $H$, with a separate low-word control. (3) Infinite statement: every complete phase-1 lap has joint hits, with no necessity claim for an incomplete initial fragment, no progression, no periodic simple address even at one place for an ordinary orbit. (4) Status: paper lifting with exact residue tables. (5) Gap: arbitrary irregular ordinary addresses. (6) Impact: rules out a universal local ban and separates contraction from openness in HighExclusion; removes one proposed critical branch for CycleExclusion. (7) Priority unverified.

[PROVED — PAPER] **B.** (1) Strength: unconditional necessary inequality. (2) Scope: arbitrary head sizes and overlapping prime windows with specified endpoints. (3) Infinite statement: excessive settled charge density is impossible. (4) Status: paper proof; strictness checked on ordinary rows. (5) Gap: no forced positive charge on every returning hit. (6) Impact: excludes classes even at L4 in both regimes, not merely progressions. (7) Priority unverified.

[PROVED — PAPER] **C.** (1) Strength: unconditional ordinary growth and overlap laws. (2) Scope: fixed finite-height seed, no cap or recurrence assumption. (3) Infinite statement: near-full derivative quotients through the stated horizons and joint distinct-base growth at all large cuts. (4) Status: paper proof, with finite identity checks only. (5) Gap: no forced use of those primes by future heads. (6) Impact: constrains both low cycles and arbitrary high paths without an L3 premise. (7) Priority unverified.

[PROVED — PAPER] **D.** (1) Strength: explicit counterexample to inferring ordinary size from local legality and multiplicative content. (2) Scope: a specified profinite point on $H$. (3) Infinite statement: the derivative ratio fails every lap. (4) Status: paper construction using A. (5) Gap: not an exclusion of the entire word. (6) Impact: identifies lost integer information at the L4 boundary despite synchronized recurrence. (7) Priority unverified.

## 9. Stop directions and the missing theorem

[PROVED — PAPER] **Stop as stand-alone strategies:** banning simultaneous unit hits by local compatibility alone; assigning a universal positive fee per hit; declaring success from one-digit critical roots without testing the forced next disk; treating an expanding address obstruction as an L4 exclusion without controlling its itinerary; inferring ordinary realization from finite CRT lifts or multiplicative contents. Sections 3–6 give the boundaries for these inferences.

[OPEN] **Also stop** using two- or three-element support graphs as the primary result, revisiting the refuted progression variant, or increasing a head cap as a substitute for handling arbitrary high excursions.

[OPEN] **Single missing theorem: fixed-seed escape from all positive cylinders.** For each fixed initial head $a>1$, uniformly over all legal words of length $N$ with no head cap, prove that the least ordinary odd reduced $b>3a$ realizing $N$ positive steps tends to infinity (empty minimum $+\infty$). The point is uniformity over words, not divergence for selected periodic addresses. This is an equivalent target, not an independent sufficient hypothesis disguised as progress.

[PROVED — PAPER] Indeed the sets of surviving integers are nested. Bounded minima stabilize at one infinite start; an infinite start bounds every minimum. Freshness in §2 then gives the L5 equivalence. One concrete sufficient route would force any indefinitely surviving bounded seed either to exceed (6) or to reuse a fixed positive fraction of some $D_i$ through the horizons of (7) infinitely often. Neither alternative follows just from recurrence.

## 10. Reproduction

[EXACT COMPUTATION] From the lab root with assertions enabled:

~~~sh
python3 -B theory-exploration/round10/r10-O/verify_r10_o.py
~~~

[EXACT COMPUTATION] Observed exit status **0**, last line `[EXACT COMPUTATION] PASS`. The verifier uses only standard-library integer operations. It checks the local tables, finite lifts, one ordinary lap, low-cycle control, strict and unsettled fee examples, and finite defect and fee identities on 1,055 starts covering 3,842 rows. It does not execute an infinite orbit or certify the paper inductions.

## Audit Revision Log (Post R10-RT-O)

The original necessity statement did not exclude an incomplete first lap. Starting at phase 5 with residue $1\bmod 5$ gives residues $1,2,4,3$ through phases $5,6,7,0$ without a hit at 5. Theorem A now specifies complete phase-1 laps. Equation (10) formerly covered every ordinary row; the $2/3$ and zero-gap exceptions above explain its restriction. The verifier now checks payments, triggers, corridors and a finite content segment with assertions enabled.
