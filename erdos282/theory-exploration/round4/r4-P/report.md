<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# R4-P · What the signed packet remembers about one integer

**[OPEN] (a) Decision: STOP-LOSS on the Fourier signed-packet route.** Neither deficit is proved. Stop investing in whole-kernel operator norms, uniform graph discrepancy, or sparse decay plus real growth without a new use of the **exact rational map on the same integer**. The obstruction is not that the packet must be large. At the actual center it can be certified tiny at a finite depth (§6). Rather, the projected kernel still transmits a large identity matrix (§2), and even an all-depth, all-gap decay law is compatible with an integer orbit at the full threshold after a small but essential change of dynamics (§5).

Scope key: (a) index 0 only; (b) ceiling-42 indices 0–4; (c) index 5, $(26,43;1,3)$; (d) all periodic words; (e) nonperiodic words. Labels apply through the attached displays. All results here concern (a), including comparisons with models of (a). No conclusion for (b) as a whole, (c), (d) or (e).

## 1. The exact statistic and a signed depth decomposition

**[PROVED — PAPER] (a) Inputs.** Use [R2-B §§1–2,7](../../round2/r2-B/report.md), [R3-P §§1,2,4](../../round3/r3-P/report.md) and the [audit §§4–5](../../round3/r3-redteam/report.md). Put $A=(8,11,16,13,16,11,8,13)$ cyclically, $T_i(x)=x(x+A_{i+1})/A_i$, $F=T_7\circ\cdots\circ T_0$, $D=256$. At each of exactly $8N$ rows with $a=A_i,c=A_{i+1}$ require $(x,2a)=1$, $x+c\equiv a\pmod{2a}$, integral $x'=T_i(x)$ and $(x',2c)=1$. There is no terminal all-prime test. With primes ordered $2,11,13$,
$$
 P=1024\cdot121\cdot169,\quad Q_N=4P^N,\quad H_N=512^N/4,
\quad m(N)=(4\cdot1024^N,121^N,169^N),
$$
$$
 H_p(N)=(16^N/2,8^N/2,4^N)_p,\qquad r=(1/64,8/121,4/169).
$$
Write $E_N=\prod_p E_{p,N}$ for the CRT set, of local sizes $H_p(N)$. Above each occupied depth $k\ge1$ class the occupied fraction at depth $N$ is $r_p^{N-k}$. Write $E_p$ for the infinite local code set, the inverse limit of these projections. Finite classes are projections of those codes, not certificates for particular integer lifts.

**[PROVED — PAPER] (a) Normalization.** Fix $0<\kappa<1/2$, $Q=Q_N,H=H_N$, $I=[17,\lfloor e^{\kappa N}\rfloor]\cap\mathbb Z$, $X=|I|$, $B=\lfloor Q/(8X^2)\rfloor$, $t=\lceil3\kappa N/\log(121/8)\rceil$, $u=N-t$. Work for $u\ge1,X,B>0$. Write $e_q(z)=\exp(2\pi iz/q)$, and set
$$
 W(y)=\frac1{XB^2}\sum_{x\in I}\left|\sum_{j=0}^{B-1} e_Q(j(y-x))\right|^2.
$$
Let $P_{p,k}$ average over the $p$-fiber fixing the other coordinates and the residue modulo $m_p(k)$, and $\Pi=\prod_p(1-P_{p,u})$. These are commuting self-adjoint projections for counting measure. The exact signed packet is
$$
 S_N=\langle 1_{E_N},\Pi W\rangle=\langle\Pi 1_{E_N},W\rangle
 =\frac H{BX}\sum_{\substack{|h|<B\\ m_p(N)/(h,m_p(N))>m_p(u)\ \forall p}}
 (1-|h|/B)\overline{D_I(h)}\prod_p\widehat\mu_p(h_p).
 \tag{1}
$$
Here $D_I(h)=\sum_{x\in I}e_Q(hx)$, $h_p=h(Q/m_p(N))^{-1}\bmod m_p(N)$ and $\mu_p$ is uniform on $E_{p,N}$ with positive-sign transform. Expand the square and average the characters on each fiber. In particular $0\le W\le1$, $\sum W=Q/B$; the projection, not $W$, introduces signs.

**[PROVED — PAPER] (a) Lemma 1 — signed layers.** Put $f_{p,k}(y)=r_p^{N-k}1_{E_{p,k}}(y)$, implicitly reducing the integer. The exact contribution from $m_p(k_p-1)<d_p\le m_p(k_p)$ simultaneously, $u<k_p\le N$, equals
$$
 \sum_y W(y)\prod_p(f_{p,k_p}-f_{p,k_p-1})(y).
 \tag{2}
$$
Indeed $P_{p,k}1_{E_{p,N}}=f_{p,k}$ locally. Subtract consecutive projections, then tensor. At a given prime an occupied lift has positive increment $(1-r_p)r_p^{N-k}$, the first failure after an occupied parent has negative increment $-r_p^{N-k+1}$, and later increments vanish. After summation the local factors are $1-r_p^t$ for survival, $-r_p^t$ for failure after $u$, and zero for failure by $u$. In particular **every surviving point contributes positively in every rectangle of depths**. After these depth sums, the total negative spatial contribution in absolute value is at most $(8/121)^t Q/B=O_\kappa(X^{-1})$; the loss in the survivor factor is at most $\sum_p r_p^t$. This uses the signs before any estimate, not the sizes of short-band Fourier terms. The same $O_\kappa(X^{-1})$ comparison holds for any nonnegative replacement of mass $O(X^2)$.

**[PROVED — PAPER] (a) Quantifier guard.** For $C_N(\kappa)=\#(I\cap E_N)$ using residue membership, R3-P Theorem 1 gives
$$
 C_N(\kappa)-O_\kappa(X^{-1})\le S_N(\kappa)
 \le C_{N-1}(1281\kappa)+O_\kappa(X^{-1}).
$$
One genuine infinite tail gives $\log_D N+O_{b,\kappa}(1)$ distinct starts at *every* large depth by real growth and restarting. Hence it suffices at **one fixed** $\kappa$ that $\liminf S_N/\log N<1/\log256$ or $\liminf(S_N-\log_{256}N)=-\infty$. Conversely either corresponding count deficit at a fixed positive exponent transfers by shrinking the packet exponent below that exponent divided by 1281. Neither a bounded additive saving nor varying the exponent with the depth gives this conclusion in general.

## 2. A prescribed-center bilinear obstruction, including low-rank subtraction

**[PROVED — PAPER] (a) Theorem 2.** Split the three CRT factors in any nontrivial way into moduli $R,T$ with $RT=Q$. View $W$ as a matrix $W_{a,b}=W(\operatorname{CRT}(a,b))$ on counting $\ell^2$ spaces; let $M=\Pi W$. For every $J\subset I$ compress rows and columns to $x\bmod R,x\bmod T$ in matching order, denoting compression by $[J]$. Uniformly,
$$
 \|M\|_{2\to2}\le1+o(1),\qquad
 \|M[J]-\mathrm{Id}_{J}\|_{2\to2}=O_\kappa(X^{-2}).
 \tag{3}
$$
For a nonempty $J$ and **any** matrix $L$ of rank $<|J|$, $\|M-L\|_{2\to2}\ge1-O_\kappa(X^{-2})$. This remains true on restricted row and column sets containing the compressed indices. There is no change of center or averaging over centers.

**[PROVED — PAPER] (a) Proof.** Write $d_Q$ for circular distance. The geometric sum gives $W(y)\le (Q/(2B d_Q(y,I)))^2$ off $I$. For each row its representatives are spaced by $R\ge121^N$, and similarly for columns with $T$. Keep the point nearest the midpoint of $I$ and bound it by 1. The other distances to $I$ in increasing order are $\gg jR$ for $j\ge1$ (at most $1+2z/R$ points within midpoint distance $z$). Thus each row sum is at most $1+O((Q/(BR))^2)$, with the analogous column bound. The operator bound follows by weighted Cauchy–Schwarz on rows and summing columns. Projection acts by orthogonal projections on the left and right, hence is contractive. On a row indexed by $x\in I$ the nearest point is $x$ itself; its entry is $1-O((BX/Q)^2)$ by cosine expansion. This bounds the unprojected compression error by $O(X^{-2}+(Q/(B121^N))^2)$.

**[PROVED — PAPER] (a)** Each nonempty product of removed averages has fiber size at least $121^t$, hence entries at most $(Q/B)121^{-t}$. On the compression the operator error is at most $7X(Q/B)121^{-t}=O(X^{-2})$, since $3\log121>5\log(121/8)$; also $Q/B\le16X^2$ eventually. This proves (3). Test the compressed difference on a unit vector in the kernel of $L[J]$. The same proof for a nonnegative weight of mass $O(X^2)$ and diagonal $\ge1-o(1)$ already gives norm $\ge1-o(1)$ by a single entry; for rank stability additionally require $o(1)$ off-diagonal row and column sums on the compression. A flat off-diagonal plateau need not have high rank.

**[PROVED — PAPER] (a) Consequence for an actual norm bound.** Even first restricting both axes to depth-$w$ legal residues, $w=\lfloor\log_P(X/4)\rfloor$, leaves $J=I\cap E_w$ of size at least $H_w\gg X^{\log_P512}$ eventually: $I$ contains a full period. The true two input indicators still have norm product $\sqrt H$. Thus the global residual estimate $\|1_{E_R}\|_2\|M-L\|\|1_{E_T}\|_2$ costs at least $(1-o(1))\sqrt H$ whenever $\operatorname{rank}L<H_w$, even after this presieve. Here $E_R,E_T$ denote the full-depth factors. A unitary change of basis on each axis preserves both rank and operator norm. This is a lower bound on that **error allowance**, not on the bilinear pairing or on the cost after exploiting correlations with the input vectors.

**[PROVED — PAPER] (a) Weighted graph variant.** Multiply $W$ before projection by any $0\le G\le1$ equal to 1 on a subset of $I$ passing the requested real forward cutoffs and finite tests. The proof of (3) applies on that set. Concretely, for a last time $m\ge1$ with $N/D^m\to\infty$, take $Y=\lfloor e^{\kappa N/D^m}\rfloor$, $v=\lfloor\log_P((Y-16)/4)\rfloor$. If $m\le v$, $J=[17,Y]\cap E_v$ gives at least $H_v$ such indices for tests through turn $m$ and cutoffs $e^{\kappa N}$: $T_i(x)\le x^2$ for $x>16$ and these rows increase. This covers products of short-return indicators with these requirements, not arbitrary extra deep sieves. If the full depth-$N$ legality test is imposed at every time $0,\ldots,m$, their conjunction is exactly depth $N+m$ by concatenation. No independent factors result.

## 3. Why a uniform sparse graph error is the wrong currency

**[PROVED — PAPER] (a) Alignment.** Under the independent local codes write $Y_j$ for the phase-zero state at return $j$. Its law modulo $Q_n$ is uniform on $E_n$ for every $j$. At 13 the code restarts directly. At 2 the phase-1 odd coordinate after $T_0$ has the fresh continuation law; the preceding phase-7 choices $1,7\bmod8$ both map to $13\bmod16$ under $T_7$. The initial $T_0$ is bijective from this ball onto the odd ball. At 11 the four phase-6 choices $1,3,6,8$ map under $T_7T_6$ to $2,9\bmod11$ twice each, independently of the following phase-2 continuation; the initial block on each branch is bijective. These facts use the simple divided maps in R2-B §1. Furthermore $Y_j\bmod Q_{N-j}$ is determined by $Y_0\bmod Q_N$ for $j<N$: the difference multiplier per row is $(x+y+c)/a$, with total losses at most $10,2,2$ digits per turn (four even $c$ give at least one dyadic digit each). Thus the joint law at the natural depths is an equal-weight list of $H_N$ tuples, not a product of samples.

**[PROVED — PAPER] (a) Theorem 3 — two count-scale lower bounds.** Compare this list on any sampled axes $j$ modulo $M_j=Q_{N-j}$ with uniform product boxes, multiplying probability error by $H_N$. If the latest sampled time is $m$, the maximum **positive** error is at least
$$
 512^m-H_N/Q_{N-m}.
 \tag{4}
$$
Use one occupied singleton on that axis and full intervals on the rest. In particular for $m\to\infty$, $m=o(N)$ the right-hand side of (4) (the singleton lower bound) is asymptotic to $512^m$ (it exceeds $\log N$ by a diverging factor if $512^m/\log N\to\infty$). The actual maximum positive box error can be strictly larger: on four consecutive moving axes it is $\gg 512^{m-3}(N-m)^{3/2}$ (R4-RT audit). More importantly, even for **fixed** distinct times $1,2,3,4$ the maximum positive box error is $\gg N^{3/2}$.

**[PROVED — PAPER] (a) Proof for fixed times.** Here is the orthogonality argument so the normalization and the discrete rounding are explicit. Put each tuple in $[0,1)^s$ by dividing by its axis moduli, $s=4$, and let $D(z)$ be the count in $[0,z)$ minus $H\prod z_i$. Set $n=9N-1$, so $2^n=2H$. For each nonnegative shape $(k_i)$ of sum $n$, at least $H$ dyadic rectangles of side lengths $2^{-k_i}$ are empty. On each take the product $h$ of left-minus-right half indicators. No point term contributes to $\int Dh$: some coordinate step is constant a.e. on its interval. The volume term gives magnitude $H 2^{-2n}/4^s$ by one-dimensional integration. These products are mutually orthogonal over all selected rectangles and shapes by nesting and mean zero, and $\|h\|_2^2=2^{-n}$. Hence
$$
 \|D\|_2^2\ge {n+s-1\choose s-1} H\,(H2^{-2n}/4^s)^2\,2^n\gg_s n^{s-1}.
$$
Round each endpoint up to its grid, preserving counts and changing the main term by at most $H\sum_j1/M_j=o(1)$. A large negative anchored error gives a positive error at least its magnitude divided by $s$ on one of the disjoint complement boxes, by the first coordinate outside. This proves the assertion.

**[PROVED — PAPER] (a) Boundary of the obstruction.** The same small-index proof as R3-P (13) works here for fixed times: local precisions are $\tau_p(N-j)+c_p$ with $\tau=(10,2,2)$ and $c=(2,0,0)$, so after gap subtraction they are $\tau_p(N-m)+c_p$ before frequency and content losses. The lower bounds concern converting **one uniform all-box error** to counts on these axes. They do not locate the bad box at the requested corner, nor assert the four-axis bound for a pair, a fixed short side length, or the distinct equal-terminal-precision grid in (13). The next obstruction applies even to the sparse decay input itself.

## 4. Direct test on a single genuine orbit

**[PROVED — PAPER] (a) Proposition 4 — latest possible source of a deep match.** Suppose $b_j=F^j(b_0)$ is an infinite legal orbit with $b_0>16$. For $1\le i<j$, simultaneously,
$$
 v_p(b_j-b_i)\log p\le \theta_p\log b_j+O_A(1),
 \qquad (\theta_2,\theta_{11},\theta_{13})=(1/2,1/4,1/16).
 \tag{5}
$$
In particular if the returns agree modulo $Q_l$, then
$$
 l\le \min_p \frac{\theta_p}{\tau_p\log p}\log b_j+O_A(1)
 =\frac{\lambda(b_0)256^j}{32\log13}+O_A(1).
$$
The index restriction is needed to look back one turn. This tests the actual difference recurrence, not a Newton functional.

**[PROVED — PAPER] (a) Proof.** Compare the turns ending at $i,j$, writing the row inputs $x<y$. Valuation changes by $v_p(x+y+c)-v_p(a)$. At an odd prime the permitted phase residues reached in the regular blocks are as follows; sets are written in forward order.

| $p$ | phases | residue sets |
|---|---|---|
|11|2,3,4,5|$\{4,5\},\{7\},\{9\},\{3\}$|
|11|6,7,0,1|$\{1,3,6,8\},\{6,10\},\{2,9\},\{6\}$|
|13|0,1,2,3|$\{4,11\},\{1\},\{11\},\{10\}$|
|13|4,5,6,7|$\{6,9\},\{8\},\{1\},\{5\}$|

**[PROVED — PAPER] (a)** These follow by substituting the block roots of R2-B §1 through the rows before division; the initial 11 pair uses the same sets at phases 0,1. A vanishing chord modulo 11 is possible only at $0,2,6$, and modulo 13 only at $0,4$; it always requires distinct residues. At the last such event the entering valuation is therefore **zero**, so earlier gains cannot accumulate. At 2 an odd $c$ gives odd chord; for even $c$ (a multiple of 8), equal odd residues mod 4 give valuation one and differing residues give entering difference valuation one. Use the last differing event at an even $c$, necessarily no later than phase 7. Subsequent ordinary dyadic gains are bounded by four. If there is no reset at a prime, the initial difference is below $b_{j-1}$ and gains are bounded. The chord at phase $k$ is $\le 2y+16$, with $\log y=2^{k-8}\log b_j+O_A(1)$ by the remaining positive rows. Thus the last possible phases $7,6,4$ give (5). The final substitution uses $\log b_j=\lambda(b_0)256^j+\log C/255-\epsilon_j$, $C=2^{550}11^{68}13^{17}$, $0\le\epsilon_j\le16/b_j$ from R2-B §2.

**[OPEN] (a)** No forcing of matches beyond (5) follows here. In particular membership in a compact local set supplies no recurrence at a precision proportional to $256^j$ by time $j$. The next construction tests exactly what is lost by retaining only estimates from this calculation.

## 5. A simultaneous countermodel to decay plus approximate recurrence

**[PROVED — PAPER] (a) Theorem 5 — scope is a comparison model, not a legal orbit.** There are three isometries $g_p$ of $\mathbb Z_p$, each identical off a set of arbitrarily small local code probability, for which the transported trees $g_p(E_p)$ and maps $g_p F g_p^{-1}$ on them have all of the following properties:

* **[PROVED — PAPER] (a)** The same projection sizes, branching ratios, exact overlap by conjugacy, and exponential sparse **linear phase-zero** character decay for every fixed number of observations with arbitrary gaps, including the box conclusion R3-P (13). Exponents need not be the original ones.
* **[PROVED — PAPER] (a)** There is a common increasing ordinary integer orbit $b_j$ of these transported maps. It has the very same real growth formula and error range of §4 for a positive $\lambda$, satisfies (5), and $b_{j+1}\equiv b_j\pmod{b_j^2}$. For $L_j=K+j$ with arbitrarily large fixed $K$, $b_j$ even passes the **original** $L_j$ turns, but fails the original next turn. The discrepancy from the true recurrence satisfies
$$
 0<b_{j+1}-F(b_j)\le Q_{L_{j+1}+1} b_j^2,\qquad
 Q_{L_j-1}\mid b_{j+1}-F(b_j).
 \tag{6}
$$
* **[PROVED — PAPER] (a)** For the corresponding transported packet at the **unchanged real center**, both exclusion deficits fail for every fixed $0<\kappa<1/2$. Thus these inputs alone cannot prove either test. The model does **not** have the original common rational map; the positive error in (6) is essential.

**[PROVED — PAPER] (a) Step 1: isolate a history at every prime.** Choose a point in each original infinite code, writing $y_{p,j}$ for its phase-zero returns. In each turn $j\ge0$ use one binary choice at each prime as a marker: the phase-1 pair at 2, phase-2 block at 11 and phase-0 block at 13. Choose letter one exactly at square indices, zero otherwise; fix other regular choices arbitrarily. All these choices are available by the onto block maps. Congruence of two returns modulo $m_p(l)$ forces agreement of the next $l$ markers, including the current one, since those blocks lie within the tested turns and branch inputs are determined at that precision. Equivalently propagate differences to those inputs: the initial costs to the first marker are 3 dyadic digits in the original odd variable, one 11-digit, zero 13-digits, then $\tau_p$ per turn; the remaining precision suffices for each marker.

**[PROVED — PAPER] (a)** For $r=\lceil\sqrt i\rceil$, the first two markers from $i$ are at $r^2,(r+1)^2<2i+10$ (both positions are below the bound). Their gap $2r+1$ determines $r$, and their offsets then determine $i$. For $K\ge10$ it follows that the balls
$$
 U_{p,i}=y_{p,i}+m_p(L_i)\mathbb Z_p
$$
are pairwise disjoint at each prime. In particular all later returns differ already modulo $m_p(L_i)$ from return $i$. No probabilistic independence between overlapping times is used.

**[PROVED — PAPER] (a) Step 2: integer lifts.** At time $j$ prescribe at each prime the class of $y_{p,j}$ at $L_j$ and a forbidden child above it at $L_j+1$, possible since $r_p<1$. Combine the three forbidden children to one residue modulo $Q_{L_j+1}$. Choose $b_0$ arbitrarily large in its class. Given $b_j$, $F(b_j)$ is integral and $F(b_j)\equiv b_j\pmod{b_j^2}$: the polynomial has zero constant, derivative one at zero and denominators supported on the three primes, all coprime to $b_j$. Take $b_{j+1}=F(b_j)+h b_j^2$ with $1\le h\le Q_{L_{j+1}+1}$ satisfying the next prescribed residue. This gives the upper bound and strict sign in (6). The lower-depth congruence follows since $F(b_j)$ matches $y_{p,j+1}$ at $L_j-1$ by difference propagation. The construction never asserts that the forbidden child is a genuine infinite lift.

**[PROVED — PAPER] (a) Step 3: archimedean check.** Since $F(x)\ge x^D/C$, take $b_0$ so large that $b_{j+1}\ge b_j^2$ and $C Q_{K+j+2}\le b_j^{D-3}$ for all $j$ (induct using $Q_{n+1}/Q_n=P$). Then the relative perturbation is at most $1/b_j$. The eight positive row corrections to $D\log b_j-\log C$ are at most $(128\cdot11+127\cdot16)/b_j$ using $\log(1+z)\le z$. Including the perturbation they are nonnegative and at most $3441/b_j<255\cdot16/b_j$. Summing the divided log recurrence gives $\lambda=\lim D^{-j}\log b_j>0$ and the omitted tail at $j$ is at most $3441/(255b_j)$. This proves the claimed formula. Disjointness gives $v_p(b_j-b_i)<\tau_p L_i+c_p$ for $i<j$, more than sufficient for (5) by increasing $b_0$.

**[PROVED — PAPER] (a) Step 4: the transported orbit and its law.** On $U_{p,j}$ translate by $b_j-y_{p,j}$, and elsewhere use the identity. Each translation is internal to its ball, so between distinct pieces distances are unchanged too. This defines a bijective isometry $g_p$ respecting all congruence partitions, transporting the selected orbit to the integers. Its exceptional support has code mass at most $\sum_{j\ge0}1/H_p(K+j)=O(4^{-K})$ by §3. Conjugacy keeps the exact return graph in the transported system, not merely its marginals. For finite windows define the transported one-turn domain as the image of the original one-turn domain and use the same conjugate there; iteration then transports each longer domain exactly. In particular all the $b_j$ are in every transported finite set. The lower estimate from (1)–(2) uses just the ratios, $W\ge1-O(X^{-2})$ on $I$ and at most $X$ starts there. It therefore gives $\widetilde S_N\ge\log_D N-O_{b_0,\kappa}(1)$ at every large $N$, as asserted. No folding lemma for a modified map is required.

**[PROVED — PAPER] (a) Step 5: preservation of the sparse estimate.** Fix one prime and $s$ observed returns $1\le j_1<\cdots<j_s=m$. For linear characters of actual conductors $p^{n_a}$ (use $n_a=0$ for trivial ones) put
$$
 R=\max_a(n_a-\tau_p(m-j_a)).
$$
For $R>0$ the original expectation is $O_s(p^{-\delta_s R})$ by R3-P Theorem 3 and its §4.4 alignment: at 13 the observation is linear; at 11 degree 4 before a degree-16 block; at 2 degree 2 before a degree-4 pair after a constant and two digits of content. The bounded loss is absorbed, and a trailing unobserved endpoint only weakens the estimate.

**[PROVED — PAPER] (a)** Truncate $g_p$ to translations with $L_i\le k$, using identity elsewhere. By §3 and a union bound, the change in the expected product relative to the fully transported law is $O_s(4^{-k})$, uniformly in **all** gaps. The truncated extra phase at each time is a modulus-one function of the residue modulo $m_p(k)$, even if its output character has much higher conductor. Expand only these coarse multipliers on the finite quotient. There are at most $m_p(k)^s$ twists with coefficients bounded by one. For $\tau_p k+c_p<R$ every added frequency has conductor exponent $<R$; an observation attaining $R$ cannot lose any conductor and no observation can raise the maximum. Hence the truncated expectation is $O_s(m_p(k)^s p^{-\delta_s R})$. Choose $k=\lfloor\alpha R\rfloor$ with $0<\alpha<\min(1,\delta_s/(2s))/\tau_p$, absorbing bounded $R$ separately. Both errors decay exponentially. This is a stability argument for a sparse graph law, not an absolute estimate on the short band of (1). Independent primes remain independent under the three maps, so the small-index smoothing argument of R3-P (13) applies unchanged.

**[PROVED — PAPER] (a) Interpretation.** The obstruction covers estimates that retain just these distributional and approximate arithmetic inputs, even if used jointly at all scales. It does not assert preservation of the whole polynomial-observable theorem for an arbitrary recoding, nor the original inverse polynomials on the changed balls. In particular, an argument exploiting the exact zero of $b_{j+1}-F(b_j)$, or frequency identities specific to that zero, is not ruled out.

## 6. Exact finite certificate at the original center

**[PROVED — PAPER] (a) Certificate method.** Use the genuine packet with $N=40$, $\kappa=(\log2)/2$, $Y=2^{20}$, $X=Y-16$. Determine $t$ as the smallest integer with $121^t\ge Y^3 8^t$. Since $u\ge4$, (2) implies $|\Pi 1_{E_N}|\le1_{E_4}$, periodically lifted. Write $L=Q_4$, $h=H_4$, and let $z$ run over centered representatives of $E_4$. When $|z|>2Y$ for all of them, each centered lift $y$ modulo $Q$ has $d_Q(y,I)\ge |y|/2$. The geometric bound and extending the **spatial** tail to all lifts give
$$
 |S_N|\le (Q/B)^2\left(\sum_z |z|^{-2}+16h/L^2\right).
 \tag{7}
$$
Indeed $|z+kL|\ge |k|L/2$ for $k\ne0$ and $\sum_{k\ge1}k^{-2}\le2$. This tests a real inequality for the prescribed $B,u$, not a finite-field residue of a different sum.

**[EXACT COMPUTATION] (a)** The verifier builds the local classes through depth four. At each next block it evaluates the normalized prefix at $x$ and $x+m$ for current input modulus $m$, inverts the affine unit difference and lifts to the allowed roots. This uses the affine reduction proved in R2-B §1 (at 2 use odd coordinates). For the 11-critical root it checks all 11 lifts into the excluded residue. One full-depth row budget plus six guard digits is used before modular divisions. The script checks distinct sizes, uniform consecutive fibers and all three return pushforwards from depth four. The CRT split is 32,768 dyadic terms against a sorted 524,288 odd-prime pair sums; binary searches include wraparound. There is no enumeration of all $2^{34}$ triples.

**[EXACT COMPUTATION] (a)** At $N=40$, $X=1048560$, $u=24$, the nearest positive and negative depth-four representatives are $11928032086596799197$ and $-23224642133449246323$. Starting at the smaller absolute distance $r$, the cumulative counts up to $100r,100^2r,\ldots,100^5r$ are $64,5272,533477,53305686,5329279575$. Charge each new shell at the previous radius and the remainder at the last radius. The resulting right side of (7), rounded **up** in units of $10^{-15}$, is 35088. Thus
$$
 \boxed{|S_{40}((\log2)/2)|\le 35088\cdot10^{-15}.}
$$
This is an upper enclosure, not a determination of the sign. Here the finite test wins by an empty neighborhood, not a new asymptotic cancellation estimate.

**[EXACT COMPUTATION] (a) Reproduction.** From the workspace root, assertions enabled, exit status 0:

~~~sh
python3 -B theory-exploration/round4/r4-P/verify_r4_p.py
~~~

**[EXACT COMPUTATION] (a)** The size triples are $(8,4,4),(128,32,16),(2048,256,64),(32768,2048,256)$. The script checks 64 survival/failure profiles in (2), a finite operator-loss inequality, Haar normalization examples, the two odd chord tables, and a 16-row replay from $24292165005$ with return bit lengths $35,7984,2043003$ and final difference valuations $(5,0,0)$. It checks 1001 marker bounds and a separate two-point perturbation, choosing a depth-three lift that fails depth four at every prime. These checks do not verify infinite-time claims by computation.

**[OPEN] (a) Exit criterion.** Do not extrapolate (7) to an unbounded sequence. The missing result is a center-specific upper bound below one of the two fixed-parameter liminfs, or a contradiction for an integer satisfying the exact recurrence forever. Reopen the Fourier route only with an input that distinguishes the actual input vectors from the norm obstruction and the actual rational graph from §5, not another uniform decay exponent.
