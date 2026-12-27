SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R13-O · A missing digit, reflected lap factors, and competing prime supports

## Answers and scope

**B — [OPEN].** No infinite ordinary realization of $O=(8,11,16,13,16,11,8,13)$ is constructed or excluded. On a reconstructed $(2,11)$ integer tail the single-lap quotient is **eventually integral exactly on the desired side**; on the captured side its eventual 13-order is exactly $-1$ or $-2$, even if the capture initially has the borderline depth. Testing integrality this way is **not** a descent. The new information from the quotient is instead a disjoint collection of factors forcing *first entries into exact residue periods* (§2). It does not force a bad digit at 13.

**[EXACT COMPUTATION]** Any infinite phase-zero ordinary start above 24 must have
$$
                     b_0\ \ge\ 27241900084549248349 > 2^{64}.
$$
This is a minimum for four laps of **guarded data**, not for the unguarded 32-row problem. The two 13-children have an exact six-lap spacing rule. **[PROVED — PAPER]** At the height of an actual seed this eventually forces a child at every fork, but it protects the old seed: in O12's weighting the retained fraction would tend to **one**, not one half (§3).

**F — [OPEN].** Neither bounded-high ($\sup a_i<\infty$, $a_i\ge43$ infinitely often) nor unbounded ($\limsup a_i=\infty$) is closed. **[PROVED — PAPER]** In *both*, on a block of order $N$ late rows all but at most one of the label and derivative slots together have disjoint dominant prime supports of log radical at least $cN\log N/\log\log N$. This follows by comparing **any two** exact shifted values across the block, allowing a large cofactor to be removed first (§4). These are not necessarily globally new primes. For most slots the supports can also avoid a longer head/fee and short-collision inventory. Conversely, even at the fixed exterior prime 197 there is no uniform deadline to revisit a particular post-hit residue on arbitrary finite ordinary high replays (§5).

All paper results below are unconditional. **[CONDITIONAL — ES]** The stronger moving-field estimates and full per-row primitive mass in [revised R12-O B, D1](../../round12/r12-O/report.md) are *not used*. See the [R12 audit, Probe 0](../../round12/r12-redteam/report_O.md). No external priority or formal verification claim is made.

## 1. One reconstructed integer and the missing prime

### 1.1 Setup and quantifiers

[PROVED — PAPER] Start on the fresh reduced suffix with $b/a>3$, odd $b$, and least odd $n\ge b/a$. This is enough for the infinite problem: the chosen labels increase, infinitely many are skipped by divergence of the odd harmonic series, and at a late skip the threshold is above all earlier labels. On a nonterminating row
$$
 a n=b+r,\quad 0<r<2a,\quad g=(r,bn)=(r,b^2),\quad
 r=g a',\quad b'=bn/g=F(b),\quad F(X)=X(X+r)/(ag),\quad D=2b+r. \tag{1}
$$
Indeed $(a,r)=1$ and $abn\equiv b^2\bmod r$. Head one terminates. For $x=b/a$, $x'=x+(a/r)x^2>n$, so freshness persists. With $H_i=\log b_i$ (natural logarithms),
$$
 a_t\prod_{i<t} g_i<2^t a_0\ (t>0),\qquad
 H_i=\lambda 2^i+O(i+1),\quad \lambda>0,\qquad
 \log n_i,\log D_i=H_i+O(i+1).                                \tag{2}
$$
Multiply the gap inequalities; sum the errors $H_{i+1}-2H_i=O(i+1)$ after dividing by $2^{i+1}$ and bound the tail. Positivity follows from $x'>x^2/2$. On a bounded alphabet the height errors are bounded.

On $O$ index phases from 0, $g_i=1,\ r_i=a_{i+1}$ cyclically, and put $S=\{2,11,13\}$. In an infinite ordinary realization $b,n$ are units at $S$: a factor persists to a head containing it. At 2 the labels and denominators are odd. No exterior congruence is required. In contrast a single-pair reconstruction initially supplies units at 2 and 11 only.

[EXACT COMPUTATION] At an odd prime use four-row blocks ending at its head. The simple initial residues, i.e. unit inputs through the block, last input $-r$ modulo the prime and all $D$ units, are:

|prime|start|residues|
|---|---:|---|
|13|0|4, 11|
|13|4|6, 9|
|11|2|4, 5|
|11|6|1, 3, 6, 8|

The only additional candidate is 10 at the last entry; every lift exits to 7 modulo 11, impossible for the next block. Both 11-guards 2 and 9 at phase zero lead to 6 at phase one. At 2 use $13\bmod16$ initially, then at odd phases with heads $(a,R,c)$ use $x(x+R)\equiv a(R-c)\bmod 2R$: $1,7\bmod8$ or $7,9\bmod16$ according to $R$.

[PROVED — PAPER] The secant is $(X+Y+r)/a$. On a simple odd block the loss is one digit, also on the two-row 11-guard. On a dyadic pair the numerator orders are 1 then 0, hence loss $v_2(R)-1$; on the first guard the loss is three. The divisions and parity hold on the indicated disks. Distinct input lifts at output precision plus the loss give distinct outputs and the cardinalities agree, so these are onto the full rings (odds at 2). In particular finite choices extend locally and have arbitrarily large ordinary CRT replays. L4 means one ordinary start for **all** lengths.

### 1.2 What zero carry supplies

[PROVED — PAPER] In [R12-O A1 (3)–(5)](../../round12/r12-O/report.md) let $M_i=22^{C2^i}$ and let $D_*$ be fixed. Use only the output of the finite scan: at all sufficiently late cuts
$$
 |Z_i|<M_i/(100D_*),\qquad Z_i\equiv D_*\widehat b_i\bmod M_i^2
 \quad\text{at }(2,11).
$$
The cleared carry $a_iD_*Z_{i+1}-Z_i(Z_i+r_i D_*)$ is a multiple of $M_i^2$ of absolute value smaller than that modulus, hence zero. No division by 11 in the 11-ring was used. Write $b_i=Z_i/D_*$ on this tail. A negative prime order would at least double in magnitude forever, contrary to the bounded denominator. The resulting integers match the tested coordinates: at high precision a nonzero difference loses 10 bits and two 11-digits per lap by the secants, incompatible with the increasing precision. They are nonzero; in $x_i=b_i/a_i$ the increment $b_i^2/(a_i a_{i+1})$ is bounded below by $1/256$, so restart late with $x_i>3$ and at phase zero.

Conversely any ordinary tail passes the scan for sufficiently large $C$ by (2): the nonnegative shifted input $b_i-3a_i-1$ is negligible compared with even the smallest modulus in each fixed stencil. This direction needs no choice of a third address in advance. Once the pair gives an integer, *all* 13-digits at that cut are fixed.

At 13 a positive order away from a 13-head persists, gains at least one on the entering row and loses one on departure. At a unit input on the entering row the output is a unit. Starting at phase zero, positivity therefore cannot be temporary. Either there are units forever (U), or there is capture (P). In U, the labels $(b_i+r_i)/a_i$ are ordinary odd integers: all divisions at 13 follow from integrality of $b_{i+1}$ and unit $b_i$, and likewise for 2 and 11. They are units on $S$ and the fees really are one. In P the integer quadratics alone do **not** certify those labels.

### 1.3 Exact quotient diagnostic, including borderline capture

[PROVED — PAPER] Write $P_i$ for the eight-row map, $P_i^s$ for $s$ laps and
$$
 Q_{i,s}(X)=(P_i^s(X)-X)/X^2,\qquad q_{i,s}=Q_{i,s}(b_i),\qquad Q_i=Q_{i,1}.
$$
In $x$ the linear coefficient is one and the quadratic coefficients add; thus
$$
 Q_{i,s}(0)=\frac{s}{a_i}\sum_{j=0}^7\frac{a_j}{a_{j+1}}
            =\frac{2439s}{286a_i}.
$$
All coefficients are integral off $S$. At 2 and 11 the values are integral by the units, and likewise at 13 in U. At each prime of $b_i$ off $S$, $q_{i,s}\equiv Q_{i,s}(0)\bmod p^{v_p(b_i)}$. In U this combines into the single congruence modulo $b_i$. Also
$$
 1+b_iq_{i,s}=\prod_{t=i}^{i+8s-1} n_t,\qquad
 q_{i,s+t}=q_{i,s}+(1+b_iq_{i,s})^2 q_{i+8s,t}.                \tag{3}
$$
The product uses U for integer labels; the second identity always holds.

In P put $e_i=v_{13}(a_i)$ and $y_i=b_i/(13a_i)$. Restart at a captured phase zero; then $y_i$ is 13-integral since
$$
 y_{i+1}=y_i+(13a_i/a_{i+1})y_i^2 .
$$
Modulo 13 only phases 2 and 6 act, by $y\mapsto y(1+16y)$ then $y\mapsto y(1+8y)$. **[EXACT COMPUTATION]** Starting at residues $1,\ldots,12$ the lap counts to zero are respectively $5,4,5,1,4,2,2,3,3,2,2,4$. **[PROVED — PAPER]** Thus eventually $h=v_{13}(y_i)\ge1$ is constant; in particular the post-head order $w=h+1$ cannot stay one. In $y$ the lap coefficient is $2439/22$, a unit. The first displacement has order $2h$ and the derivative is 1 modulo 13. For displacement $\delta$ of order $l\ge2$ the $j$th displacement is $j\delta\bmod13^{l+1}$. Summing 13 successive increments modulo $13^{l+2}$, quadratic errors vanish and the linear correction vanishes by $13\mid\sum_{j=0}^{12}j$. Iterating the 13th power gives order $l+v_{13}(s)$ for $s$ steps. Rescaling back yields simultaneously for all $s\ge1$
$$
 \boxed{v_{13}(q_{i,s})=v_{13}(s)-1-e_i\quad\text{in late P}.}       \tag{4}
$$
So the single-lap value detects P, whereas $13^2$ laps would hide its nonintegrality at every phase. In U the order at phase 0 or 4 equals the common length in 13-block symbols of the streams starting there and $8s$ rows later: each shared symbol loses one digit and distinct symbols have distinct residues. The length is finite by growth.

[EXACT COMPUTATION] A finite comparison within one pair cylinder: $63081551245$ and $63081551245+134\cdot176\cdot123904^2=362129395029389$ have identical two-lap guarded pair data. On the first lap all eight quadratic outputs are integers for both. The second input has 13-order three; the two reduced $q_{0,1}$ denominators are respectively 1 and 13, with second numerator $3\bmod13$. The second example is not a valid ordinary $O$ lap: already the input to the 13-head is a nonunit. Sharing a finite pair prefix is not sharing the infinite reconstruction.

### 1.4 High digits and the anti-reformulation check

[PROVED — PAPER] On U, let $\ell_2=10,\ell_{11}=\ell_{13}=2$. For $B=b_i$ and $X$ sufficiently close at $p\in S$, $u=v_p(X-B)>s\ell_p+8$ suffices. Row secants give $v_p(P_i^s(X)-P_i^s(B))=u-s\ell_p$ (the extra guard covers partial-lap losses). In
$$
 Q_{i,s}(X)-q_{i,s}
 =\frac{P_i^s(X)-P_i^s(B)-(X-B)-q_{i,s}(X^2-B^2)}{X^2}
$$
the other terms have order at least $u$. Thus the quotient loses **exactly the same digits**. This also holds at 2 and 11 on the reconstructed pair alone. An independently proposed next lift $Y$ has error $(Y-B)/B^2-q_{i,s}=(Y-P_i^s(B))/B^2$, with identical orders at the units. For an integer quotient candidate $q$, the predicted endpoint is $B+B^2 q$; a changed high digit $q\mapsto q+m$ changes it by precisely $B^2m$. In particular modulo an active modulus $m$ one cannot distinguish those two endpoints. One may also enforce the old low digit by changing $q$ by $Bm$ instead. At $s=1$ the real size is $\asymp B^{254}$, not a small lift relative to $B$. On the other hand, at the **true** endpoint precision (4) of R12-O the size bound already selects the endpoint uniquely.

**[REFUTED]** Dividing by $B^2$ does not itself expose an additional nonzero carry. The exact high-digit tests at units and the compositional equalities (3) just re-encode the recurrence. Equation (4) separates the two outcomes but gives no reason all chains must be in P. The following pivot uses *factorization across different phases*, not another size comparison for the same lift.


## 2. Reflected factors: an exact-period requirement at every late row

### 2.1 The second preimage

[PROVED — PAPER] Put $J_i(X)=-X-r_i$. Then $F_i J_i=F_i$, so $P_i^s J_i=P_i^s$. Consecutive phases intertwine by $F_iP_i^s=P_{i+1}^sF_i$. On subtracting and dividing,
$$
 Q_{i+1,s}(F_i(X))=Q_{i,s}(X)\,T_{i,s}(X),\qquad
 T_{i,s}(X)=a_i\frac{P_i^s(X)+X+r_i}{(X+r_i)^2}
           =a_i Q_{i,s}(J_i(X)).                              \tag{5}
$$
This is a polynomial identity, including at $-r_i$. The formula does not grant integrality of the extra factor at active primes on U. There its order is the difference of the two consecutive quotient orders. For example at a 13-block start where the first symbols differ and the following **exactly** $l$ agree (before a mismatch), the reflected numerator has order $1+l$: reflection gives the other symbol and keeps all later rows, by the first-row symmetry of the residue lists. Here $X+r_i$ is a unit. Thus even the apparent extra 13-factor from a flip is specified by actual future digits.

[PROVED — PAPER] For each fixed positive $s$ let $E_{i,s}$ be the **monic** polynomial whose roots are the nonzero points of exact period $s$ for $P_i$ in characteristic zero. The polynomials are rational, separable and mutually coprime at fixed phase, and
$$
 Q_{i,s}=\operatorname{lc}(P_i^s)\prod_{d\mid s} E_{i,d},\quad
 d_s:=\deg E_{i,s}=256^s-2-\sum_{k\mid s,\ k<s}d_k.            \tag{6}
$$
For example $d_1=254$, $d_2=65280$. All $d_s\ge3$ by bounding the proper-divisor sum by $\sum_{k\le s/2}256^k$ for $s>1$.

Here is a simple-root proof to justify *actual*, not formal, periods. No nonzero real point returns: in the real $x$ coordinate each row increases strictly unless at zero. Zero is double for the displacement by §1.3. At any nonreal periodic point $z$ of $P_i^s$ all intermediate values are nonreal. The inverse branch fixing $z$ can be iterated arbitrarily often on one closed disk about $z$ disjoint from the real line: each quadratic inverse uses a holomorphic square root in an open half-plane, sends nonreal values to nonreal values and has a consistent choice along the specified orbit. All these inverse iterates are uniformly bounded on the disk, since beyond one large radius all eight forward maps strictly increase modulus. If the multiplier of $P_i^s$ were one, the inverse germ would be $z+w+c w^k+\cdots$ at $z+w$, $k\ge2$, $c\ne0$ (not the identity). Its $m$th iterate has coefficient $mc$, impossible by the Cauchy coefficient bound on that disk. This proves simplicity for every iterate. Group the simple roots by least period and divide inductively to get (6).

### 2.2 Disjoint entry factors, not a new fee

[PROVED — PAPER] Fix **any finite** set of periods, include their divisors, and remove one finite prime set $W$ as follows. Include $S$ and all primes needed to keep the leading coefficients units, the polynomials integral, their nonzero constant terms units and the coprime factors in (6) disjoint on reduction (clear rational Bézout identities). For every phase and period remove also primes dividing the nonzero rational displacement at the critical input $-r_i/2$ or its denominator. This input is real nonzero, so cannot return. Further finite exclusions are allowed.

Let $A_{i,s}$ be the positive part off $W$ of $E_{i,s}(-b_i-r_i)$, i.e. the product of its exterior prime powers. On an ordinary $O$ orbit:

* If $p^f\parallel A_{i,s}$, the phase-residue orbit enters a cycle of **least row period $8s$ for the first time at $i+1$ modulo $p$**. Its $8s$-row return difference has order exactly $f$ at every cut from $i+1$ onward.
* All $A_{i,s}$ over the selected periods and **all** rows are pairwise coprime. Their primes divide no denominator or label at any time and no derivative $D_t$ for $t\ge i$. We do not assert no earlier derivative.
* At each fixed selected $s$,
$$
 \log A_{i,s}=(d_s+o(1))H_i,\qquad
 \log\operatorname{sf}(A_{i,s})\gg_s i,                       \tag{7}
$$
where $\operatorname{sf}(u)=\prod_{v_p(u)\ {\rm odd}}p$ for positive integers. Thus even just the odd-multiplicity bases have to supply an unbounded weight for each period. Neither estimate is uniform over periods growing with $i$.

**Entry proof.** Modulo such a prime the reflected point $z=-b_i-r_i$ has least lap period $s$ by (6), with displacement order $f$. It is nonzero and its entire phase cycle avoids zero and all critical points, by the exclusions. The two distinct points $z,b_i$ have the same successor; they cannot both be periodic since a cycle has a unique cyclic predecessor. Thus $b_i$ is not yet on a cycle. Phase is part of the state, so the successor's period is exactly $8s$. Transport the difference at $z$ forward by unit secants around its cycle, beginning at the common successor. This also gives the exact assertion at depth $f$; the first return there is $8s$, not merely a multiple. A zero anywhere in the earlier denominators or labels would persist. Criticality at the unreflected input would make the two preimages equal. The unique entrance time and unique period now give disjointness. This explains why counting all the nested $q_{i,s}$ as independent factors would overcharge. Compare the two-row phenomenon of [R6-O §4](../../round6/r6-O/report.md).

**Height proof.** We record the fixed-list argument to delimit precisely the external input. For any fixed finite list of rational polynomials $A\ne0$ and fixed finite prime set, on the bounded alphabet
$$
                 \sum_p v_p^+(A(b_i))\log p=o(H_i)             \tag{8}
$$
with the sum over that set. For a fixed menu of algebraic targets $\beta$ at each $p$, the sum of the maximum positive precisions at an integer $X$ is at most $(1+o(1))\log X$, as $X\to+\infty$. Indeed at infinity take the coordinate forms, at $p$ take $X_1-\beta X_2,X_2$ or the coordinates for no contribution. Evaluating at $(X,1)$, the product is at most $X$ times the exponential of minus that precision sum. A fixed positive excess calls the $p$-adic Subspace Theorem; the finitely many proper lines each meet $(X,1)$ at most once. There are finitely many choices of maximizing forms.

Pull back the roots of $A$ through a **fixed** $k$ preceding rows, then apply this bound at $b_{i-k}$. Every finite root of a composition minus a constant has multiplicity at most two: after the first critical point the output $-r^2/(4ag)$ has negative order at a prime of $a>1$, at most $-3$ if that prime is 2. Negative order subsequently changes to $2v_p-v_p(ag)$, forbidding another critical input. At each place only one distinct root can be closer than all pairwise root separations; the other costs and leading coefficients are bounded at fixed $k$. Thus the limsup in (8) after division by $H_i$ is at most $2\deg(A)2^{-k}$, using (2), and only **now** take $k$ arbitrary. This is the fixed-list step of [R11-F O1](../../round11/r11-F/report.md), not a moving-field estimate. Applying it to the finitely many reflected polynomials proves the first part of (7).

For the second part and later use, the classical explicit hyperelliptic bound in the table below gives, for squarefree $f\in\mathbb Z[X]$ of fixed degree $d\ge3$ and $f(X)=uY^2$ in integers with $u\ne0$,
$$
 \log\log X\le C_d+C'_d\log\max(2,\|f\|_\infty,|u|),\qquad X>1. \tag{9}
$$
Here squarefree means no multiple root. Clear the fixed denominators in $E_{i,s}(-X-r_i)$ and put $u$ equal to the signed squarefree part of its value. Outside $W$ the odd valuations are exactly those of $A_{i,s}$, enlarging $W$ for the fixed clearers if necessary. Inside $W$ the log squarefree cost is bounded. Since $\log H_i=i\log2+O(1)$, (9) proves (7).

**[OPEN] Limitation.** These are genuine restrictions on how an ordinary integer can supply residues and factors at once, but the new primes are automatically unavailable for future fees. The same exterior entry proof and fixed-alphabet height reasoning work for a captured integer tail off $S$. Thus (7) is not a U-versus-P contradiction. For a periodic bounded-high word the entry argument also works with its period in place of eight, $a_i g_i$ in (5), and all head/fee primes removed: the normalization in $x$ still has positive quadratic coefficients. This is not a periodicity assumption on general bounded-high words.

## 3. Can the 13-control be made endogenous?

### 3.1 A sharp ordinary fork bound before uniqueness of the parent

[PROVED — PAPER] At a phase-zero origin use either no pair data ($L=1$), or one prescribed guarded $(2,11)$ prefix of $N$ laps,
$$
                    L=176\,A^N,\qquad A=2^{10}11^2=123904.
$$
This includes one initial dyadic guard and four pairs per lap (last pair goes through the next phase zero), and one 11-guard and two four-blocks per lap (last goes through the next phase one). The losses in §1 give this single residue. Now specify the first $j=2k+e$ symbols at 13, $e=0,1$, at the **same** origin. Write $M=L13^j$. In the integer line the two children at the next 13 symbol are progressions modulo $13M$. Their **minimum absolute separation** is $\sigma M$:

|$L$|next phase|$k=0,1,2,3,4,5\bmod6$ respectively|
|---|---:|---|
|1|0|6, 3, 5, 4, 2, 1|
|1|4|3, 5, 4, 2, 1, 6|
|guarded pair|0|1, 6, 3, 5, 4, 2|
|guarded pair|4|6, 3, 5, 4, 2, 1|

Here $N$ need not equal $k$. For proof, the four-row secant with its lost 13 restored is, modulo 13, $12,1$ on the phase-zero disks and $2,11$ on the phase-four disks, respectively, by multiplying the four $D$'s divided by the three unit heads. The signs disappear upon taking least absolute residues. For two lifts differing by $tM$, the difference at block $j$ modulo 13 is
$$
                 \pm t L\,11^k12^e \pmod {13}.
$$
The two desired residues differ by 7 or 3. Divide by the unit multiplying $t$, use $A\equiv1,\ 176\equiv7\bmod13$ and take the least absolute residue; $11^6\equiv-1$. CRT realizes the nearest spacing, not just its divisibility. The table is independent of the earlier symbols.

Thus any interval of diameter $<\sigma M$ allows **at most one** child. This is nontrivial even before parent uniqueness: e.g. diameter $2M$ forces at most one on four of six positions in each row of the table, and diameter strictly between $M$ and $2M$ on five of six. Either child might be the survivor, or neither. For a reduced rational lift with denominator prime to $13M$, cross multiplication gives $M\mid uv'-u'v$ for two candidates; different children force a nonzero determinant. Heights $<\sqrt{M/2}$ thus give at most one child. The integer factor $\sigma$ cannot just be inserted there: the determinant residue also contains $vv'$.

**Operational test on the reconstructed pair.** For any initial trial interval $[25,X]$, retain the parent representative $x\in[0,M)$ and integers $t$ with $25\le x+tM\le X$. Compute its block-$j$ residue using $j+1$ input digits at 13, retaining the lost digit at each division. For the other lifts add the signed slope above times $t$. Reject if neither allowed residue occurs. For $M>X$ only $t=0$ is possible. Equivalently, the uncorrected high digit of the common representative must keep landing on the allowed pair of residues. Once the true integer is reconstructed no 13-address can be chosen to repair a miss. If integrality of the quadratic outputs is already known, a failure of the infinite unit test is capture, not a choice of an alternative branch.

### 3.2 O12 goes in the opposite direction

[PROVED — PAPER] Apply the bookkeeping of [R12-F O12](../../round12/r12-F/report.md) with any fixed block length $B$, but at each reserved decision use the actual branch, not the minimizing branch. Use the original centered integer and short rational entries at every starting lap, both moduli, insert weight $1/(128B\min(s+1,k)^2)$, and multiply old survivors by $3/2$ at reserved steps. On a putative ordinary orbit, at **every** sufficiently late reserved decision the actual child is the strictly heavier child, with fraction of pre-decision weight retained tending to 1. No probabilistic assumption is involved.

Indeed divide total weight by $(3/2)^h$ after $h$ decisions. The total normalized arrivals are summable: per lap at most four entries per window, at most two occurrences of each minimum, and $\sum j^{-2}<2$. Each normalized entry is constant until death. Therefore the normalized mass tends to the sum of normalized weights of immortal entries (truncate the summable tail). This sum is positive: at any fixed ordinary origin the same integer is centered eventually for both moduli and is then immortal. The rational copy is also eventually inserted since its squared norm is fixed. Normalized loss per decision tends to zero, while the normalized pre-decision total stays bounded below. Each old entry can survive in at most one child, which proves the assertion. Conversely a positive normalized limit implies some immortal candidate, not necessarily an ordinary integer at the joint origin.

**[REFUTED]** Uniqueness of the affordable child does not give the O12 bounds $M_n/2$ and $\sqrt{M_n}/3$. A forced choice can preserve the cheapest candidate. **[OPEN]** To eliminate U one needs an arithmetic reason why, for every fixed pair-reconstructed seed, the next forced lift eventually misses *both* 13 disks, or why an immortal integer must lose a reserved decision. The separation table controls differences of two lifts, not the absolute location of the smaller one. All finite symbol choices have ordinary replays at unrestricted heights; no forbidden finite word follows.

### 3.3 Witness and exhaustive finite threshold

[EXACT COMPUTATION] The [R11-O C2](../../round11/r11-O/report.md) start $24292165005$ reads $4,6,11,6$ at 13; the following block input is 12. With the first pair lap fixed and three 13 symbols, $M=47910207488$. Of the 13 lifts of that seed by $tM$, precisely $t=0,10$ give the allowed next inputs $6,9$. This is separation $3M$ on the circle. The smaller seed survives the fourth symbol. It is not yet centered even for the one-lap joint modulus, so it is not evidence of immortal weight. Direct greedy replay gives 16 rows, $n_{15}\equiv110\bmod121$, and cut 16 has 2,043,003 bits and is divisible by 11. Removing that factor from the label content already breaks (1) at row 15. Changing 13 symbols in the C2 mixed model cannot repair the common integer. The verifier checks the table on all 4095 parents through depth 11, not just this example.

[PROVED — PAPER] For $N$ guarded laps the three class counts are $16^N,2\cdot8^N,4^N$ modulo $2^{4+10N},11^{1+2N},13^{2N}$. Each given class has a legal local continuation; every infinite ordinary orbit is included by §1. For the least integer $>24$ the verifier lifts every class through each local guard/block; the odd guard at 11 includes **both** residues. Multiply each list by its CRT idempotent modulo the joint product $m$. Sort the dyadic contributions, appending the first plus $m$. For every sum $y$ of the other two contributions take the first dyadic contribution at least $(25-y)\bmod m$ and add the nonnegative excess to 25. This minimizes over all wraps and covers all triples, without storing the Cartesian product. The resulting integer is independently replayed modulo $286\prod_{t<8N}a_t$, losing the divisor at each row. Real positivity and freshness then follow from §1.

|laps|least guarded phase-zero $b>24$ [EXACT COMPUTATION]|
|---:|---:|
|1|5767181|
|2|63081551245|
|3|2237777364276621|
|4|27241900084549248349|

This rules out all unsigned 64-bit phase-zero ordinary starts for L4 of $O$, not arbitrary smaller seeds reaching $O$ after a transient. It says nothing about unguarded last rows being impossible. Stabilization of these minima at a bounded value would still be equivalent to an infinite start by nesting; extrapolating four data points is not a proof.


## 4. Exact additive HighExclusion: simultaneous thin supports are impossible

### 4.1 Entry into gaps or heads

[PROVED — PAPER] Now the heads and fees are unrestricted. From (1), $g_i\mid n_i^2$: at a prime with input order $E>0$, $a_i$ is a unit and $v_p(n_i)\ge\min(E,v_p(r_i))$, while $v_p(g_i)=\min(2E,v_p(r_i))$. Eliminating the middle denominator gives two useful integer conditions:
$$
 a_i(n_i^2/g_i)+r_{i+1}=a_{i+1}(n_i+n_{i+1}),\qquad
             r_i\mid b_i^2+a_i g_i r_{i+1}.                   \tag{10}
$$
For the second use $a_i g_i b_{i+1}=b_i(b_i+r_i)$ and $a_{i+1}\mid b_{i+1}+r_{i+1}$. This uses the *whole* gap, not just the reduced next head.

* If a label brings $p$ into $b_{i+1}$ from a unit $b_i$, then $p\nmid g_i r_i$ and the full label order persists until at least the first payment. At input order $E>0$, entry into a gap costs $\min(v_p(r),2E)$ fee digits; direct entry into the next head requires $v_p(r)>2E$. More generally a visit to any later $p$-head requires removing the entire original order. A drop $E'<E$ requires $v_p(n)=E$ (unequal orders leave the larger denominator order in the difference), so costs $2E-E'\ge2(E-E')$. Repeated visits cannot be billed repeatedly for the same drop.
* For an odd prime $p$ with a derivative hit $p^h\mid D_i$ at a unit, $a_i,r_i,g_i,n_i$ are units there. A later head need not involve a prior label at $p$. To test the outgoing gap after an intervening gap at $t>i$, initialize $U=-r_i^2,\ V=4a_i g_i$ at $i+1$, and iterate $(U,V)\mapsto (U(U+r_jV),a_jg_jV^2)$ up to cut $t$. Then
$$
 D_i^2\mid Vb_t-U,\qquad
 (D_i^2,r_t)\mid U^2+a_tg_t r_{t+1}V^2.                     \tag{11}
$$
Indeed the first difference starts at $D_i^2$ and multiplies by $Vb_j+U+r_jV$; use (10) for the second. The right side is positive. Where $a_tg_tV$ is a unit this prescribes $r_{t+1}$ modulo $p^{\min(2h,v_p(r_t))}$. This includes a first entry into $a_{t+1}$ from a denominator unit, with no intervening divisor at $p$. For multiple such hits take one strongest congruence per prime, require compatibility, and combine by CRT. Modulus at least $2a_{t+1}$ leaves at most one outgoing gap in its allowed range. At paid primes use cleared (11), **not** an inverse.
* At a fixed cut with candidate denominator $B_i$, label $N_i$ and transport $B_{i+1}=B_iN_i/g_i$, the actual defect is $a_iN_i-B_i-r_i$. For [R12-O D3–D4](../../round12/r12-O/report.md), $B_i=U_i,\ N_i=U_i+r_iV_i$ in that construction's notation. The defect is $(a_i-1)U_i+r_i(a_i V_i-1)>0$ on every row. The growth exponent and transport cannot erase it. In particular neither the leading coefficient nor the next term used below can be inferred from the log-growth law alone.

### 4.2 Any two shifted slots: a nonzero real error

[PROVED — PAPER] Call $n_i$ and $D_i$ the two slots. Their exact rescalings are
$$
 Z_{i,1}=a_i n_i=b_i+r_i,\qquad Z_{i,1/2}=D_i/2=b_i+r_i/2 .
$$
These $Z_{i,\theta}$ are unrelated to the scanner numerators. Let $N$ be large, $J=N+\lfloor N/8\rfloor$. Take **any two distinct slots** $X,Y$ in $[N,J]$, at $i\le j$, with parameters $\theta,\eta$. Put $d=j-i,\ m=2^d$,
$$
 c_{ij}=\prod_{t=i}^{j-1}(a_tg_t)^{-2^{j-1-t}},\qquad
 1+\Lambda=\frac{Z_{j,\eta}}{c_{ij}Z_{i,\theta}^m}.
$$
Then for a constant $c_0>0$ depending on the ordinary trajectory, uniformly,
$$
                       0<|\Lambda|<\exp(-c_0 2^N).            \tag{12}
$$
In particular equality cannot spoil the logarithm estimate below.

**Proof.** Write $u_t=r_t/b_t$. Exact transport gives
$$
 m^{-1}\log(1+\Lambda)
 =\sum_{h=0}^{d-1}2^{-h-1}\log(1+u_{i+h})
   -\log(1+\theta u_i)+2^{-d}\log(1+\eta u_j).                 \tag{13}
$$
At $d=0$ the first-order coefficient is $\eta-\theta\ne0$. For $d>0,\theta=1$ it is $-1/2$ in $u_i$, with remainder $O(\exp(CN)/b_i^2)$. For the more dangerous $\theta=1/2$ the linear term cancels. The first possible term is
$$
 \frac{-r_i^2+\kappa a_i g_i r_{i+1}}{8b_i^2}
       +O(\exp(CN)/b_i^3),\qquad
 \kappa=\begin{cases}4\eta&d=1,\\2&d>1.\end{cases}              \tag{14}
$$
Indeed $\frac12\log(1+u)-\log(1+u/2)=-u^2/8+O(u^3)$ and $u_{i+1}=a_i g_i r_{i+1}/(b_i^2(1+u_i))$. Terms from $i+2$ onward are $O(\exp(CN)/b_i^4)$ together by the summable weights, (1), increasing reciprocals and (2). All constants here can be enlarged uniformly over the block. The integer numerator in (14) is $-r_i^2$ modulo $a_i>1$, hence nonzero. The indicated errors are smaller than half the respective minimum leading magnitudes for large $N$. Multiplication by $m\le2^{N/8}$ preserves exponential smallness in $2^N$ by (2), proving (12). In particular the cancellation at a derivative does not require assuming generic second coefficients.

### 4.3 A radical bound that survives deletion

[PROVED — PAPER] Put $R_N=N\log N/\log\log N$. There is a constant $\delta>0$ such that, **except for at most one slot among both types in the whole block**, every factorization $X=U V$ in positive integers with
$$
                 \log U\le 2^{5N/8}
 \quad\text{satisfies}\quad \log\operatorname{rad} V\ge\delta R_N.       \tag{15}
$$
This controls prime bases even after deleting an adversarial cofactor. The deletion limit is on log *size*, not on log radical.

**Proof.** Suppose two distinct slots admit bad deletions, $X=U V,\ Y=U' V'$. Write $Z_{i,\theta}=k_X X,\ Z_{j,\eta}=k_Y Y$ with respective scales $a$ or $1/2$. The nonzero error in (12) is
$$
           \Lambda=\gamma\prod_{p\mid VV'}p^{e_p}-1,\qquad
 \gamma=\frac{k_Y U'}{c_{ij}(k_X U)^m},\quad e_p=v_p(V')-m v_p(V).
$$
Omit zero exponents and $\gamma=1$. The positive rational $\gamma$ has logarithmic height $O(2^{3N/4})$ since $h(c_{ij})=O(N2^d)$. The exponents are at most $\exp(O(N))$ in absolute value by (2). Nothing requires multiplicative independence. Apply the rational, real multiplicative form of Matveev's theorem (table below). With $l$ surviving prime bases it gives
$$
 -\log|\Lambda|\le C^{l+1}(l+1)^5(1+N)\,2^{3N/4}
                          \prod_{p}\max(1,\log p) .           \tag{16}
$$
There is at least one nontrivial factor since $\Lambda\ne0$. If only one, the same loose bound follows directly for a rational to a nonzero integer power by comparison with that rational or its inverse. Combining (12) and (16),
$$
              \sum_{p}\log(C_1\max(1,\log p))
                       \ge (\log2)N/4-O(\log N)              \tag{17}
$$
for fixed sufficiently large $C_1$, absorbing the polynomial in $l+1$ into an exponential.

For clarity, if $W=\sum_p\log p$ is large, the sum on the left is $O(W\log\log W/\log W)$. Indeed $l!\le e^W$ gives $l\ll W/\log W$ (use the last half of the factorial); concavity bounds the sum by $l\log(C_2 W/l)$, increasing up to that upper bound for large $W$. Bounded $W$ cannot work either. Thus $W\gg R_N$, since for $W\le N^2$ one may first infer $W\gg N$ from the trivial linear bound, and then $\log W\asymp\log N$. But $W\le\log\operatorname{rad} V+\log\operatorname{rad} V'<2\delta R_N$. Choosing $\delta$ small proves (15). The number of primes, their sizes, and the deleted factors were all allowed to vary. In particular, for any support of log cost below $\delta R_N$, outside that support each nonexceptional slot must have log mass $>2^{5N/8}$ (delete the entire outside part if not).

### 4.4 Making the bases compete

[PROVED — PAPER] For a slot $X$ at $i\in[N,J]$, put
$$
 U_X=\gcd\!\left(X,\prod_{\substack{Y\ \text{slot at }0,\ldots,J\\
                               \text{other than this slot}}}Y\right),
       \qquad V_X=X/U_X .
$$
Then $\log U_X\le 2^{5N/8}$ for all sufficiently large $N$. Consequently the $V_X$ have **pairwise disjoint prime supports**, and all but at most one have log radical $\ge\delta R_N$. A retained prime has greater order here than the sum at all other slots of the prefix; this need not be its first occurrence.

**Deletion proof.** At the same row $(n_i,D_i)\mid r_i$. Any earlier label $n_t$ divides $b_i\prod_{h=t}^{i-1}g_h$, and $(b_i,n_i),(b_i,D_i)$ divide $r_i$. This also treats the current label against later slots by reversing the roles. Each such pair costs $O(N)$ in log gcd. From an earlier derivative to a later slot at $t$ use the first part of (11): the gcd divides $U+r_t V$ for a label, $2U+r_t V$ for a derivative. Neither vanishes by the negative-order critical escape in §2.2. From a start at $h$ the log size at $t$ is $O((h+1)2^{t-h})$ by doubling with $O(t+1)$ added at each row. For derivatives before $i/2$ use their own sizes, then these defect bounds from $i/2$ up to $i$, and forward from $i$ through $J$. Thus
$$
             \log U_X\ll N^2+(N+1)(2^{i/2}+2^{J-i})=o(2^{5N/8}).
$$
This is the overlap argument of [R10-O §5](../../round10/r10-O/report.md) with the direct label defect of R12-O D1. The new use is to apply (15) *after* the overlap loss. Disjointness follows immediately from strict order dominance.

**Consequences for births and deadlines.**

1. [PROVED — PAPER] The log radical of the combined slots through $J$ is $\gg N R_N$. This already holds for the label slots alone and for the derivative slots alone. Removing any common prime list of total log cost $o(N R_N)$ leaves $\ge\delta R_N/2$ on all but $o(N)$ slots: each lost prime is charged to only one $V_X$.
2. [PROVED — PAPER] In the **unbounded** case as well as the bounded case take
$$
 T=\left\lfloor N(\log N/\log\log N)^{1/5}\right\rfloor,\qquad
 L=\left\lfloor\tfrac13\log_2\log N\right\rfloor .
$$
Remove primes of $2b_0$ and of all $a_tg_tr_t$ through $T$. Also remove primes in the two nonzero derivative defects above for every pair of rows at distance $1,\ldots,L$ through $T$. By the geometric estimate the log cost is $O((T+1)^2 2^L)=o(NR_N)$. Thus on all but $o(N)$ slots the retained bases have weight $\ge\delta R_N/2$, avoid those head and gap primes and cannot have a short derivative-to-derivative or derivative-to-label reuse anywhere through $T$. A retained label base is new relative to $b_0$ and **all earlier labels**, since it would otherwise be in $b_i$ and divide $r_i$. It persists after this row and cannot mark another label or derivative through $T$. A prior derivative is not ruled out for either kind of slot. This is a depth-one result, not just disjointness of high valuation layers.
3. [PROVED — PAPER] In the **bounded-high** case replace the time-dependent list by all head, fee and gap primes of the finite alphabet and all short defects over its blocks. If there are at most $C\gamma^k$ length-$k$ blocks, $\gamma\ge1$, then $L=\lfloor\log N/\log(2\gamma)\rfloor$ costs $O(N)$ by summing the geometric series. Keep only valid blocks so the defects remain nonzero. The preceding spacing and absorption now hold for **all future time**, without periodicity. Each late slot separately also satisfies $\log\operatorname{sf}(X)\gg i$: clear the denominators in the expression for $n_i$ or $D_i$ in $b_{i-2}$. It gives a quartic with no multiple root, since a critical value of those two rows cannot reach $-r_i$ or $-r_i/2$ by negative-order escape. Apply (9) and remove the fixed clearers. This last assertion holds even on unbounded subsequences with $\log a_{i-2}=o(i)$: the next two heads, fees, coefficients and clearers then have log size $o(i)$ by (1), and the constants of (9) depend only on degree. It is **not** an all-row assertion at exponential head growth.
4. [PROVED — PAPER] For labels there is a longer *payment* horizon even with unbounded heads. Take any $T'\ge J$ with $T'=o(NR_N)$. Remove just the primes of $2b_0\prod_{t\le T'}g_t$, at log cost $O(T'+1)$ by (2). On all but $o(N)$ labels, retained weight $\ge\delta R_N/2$ is new relative to earlier labels and persists with no later gap or head visit through $T'$: a gap would require a fee, and a head would require a unit. In particular a family asking for **all** bases of a positive fraction of the block's labels to enter later gaps by such a deadline is impossible. If requiring later heads, their full surviving orders must also be paid down as in §4.1. This argument does not remove earlier head appearances or earlier derivative hits.

**[OPEN] Scale boundary.** $R_N$ is much smaller than $H_i$. The near-full fresh-base log mass and positive-proportion radical of R12-O D1 remain **[CONDITIONAL — ES]**. Our proof needs no such conclusion. Many distinct bases can simply stay in denominators; neither (10) nor (11) forces the word to request them.


## 5. A switch with arbitrary first-return lag at one dormant prime

[PROVED — PAPER] There is a **fixed bounded alphabet of heads all above 42**, on $S_*=\{2,3,11,13,17\}$ with unit fees, with the following property. For any $w\ge0$ one can realize arbitrarily long finite **ordinary** prefixes with a derivative hit at 197 at row zero, no further mark there, and the first phase-preserving return of the residue at cut 8 exactly $8(w+2)$ rows later (take the prefix through at least that cut). One can instead avoid return for the entire prefix. On the corresponding infinite local words 197 is genuinely dormant after the hit. The same choices are possible on a second, **unbounded** profile with $a_{i+1}/a_i\to2^-$, again with ordinary replays only for finite prefixes. This is a deadline counterexample for a specified post-hit cut, **not** a violation of the post-cycle multiplier law on a fixed periodic word.

### 5.1 The finite state switch

[EXACT COMPUTATION] Use eight-row blocks of head residues modulo 197 equal to $O$, except that phase 2 is $16\cdot 2^{60u}$, $u=0,17,13$. Phase zero always has head residue 8. Directly applying (1) over this field gives:

|input $b$|$u$|output $b$|derivative zero phases|zero denominators or labels|
|---:|---:|---:|---|---|
|93|0|165|0|none|
|165|0|195|none|none|
|195|17|195|none|none|
|195|13|165|none|none|

[PROVED — PAPER] Thus start at 93, enter 165, move to 195, hold there for $w$ laps, return to 165, and repeat the latter itinerary as desired. Holding forever yields no return to 165. With finite waits repeated periodically, 165 is even on the eventual cycle of the scheduled blocks; the word period is not uniformly bounded as the wait increases. If desired take $b_0\equiv93\bmod197^2$ and the initial gap $\equiv11\bmod197^2$ so the initial depth is exactly one.

### 5.2 Realizing the switches without losing the high-head charts

[PROVED — PAPER] Here are the placement and local details, adapting [R12-O D3](../../round12/r12-O/report.md). Write $A_i=O_{i\bmod8}$ and fix $K$ a common multiple of $60$ and $197\cdot196$. At an even phase $A_i=2^e$ use
$$
 a_i=2^{e+60u_i+Km}\,3^{Kn},
$$
where $u_i$ is zero except at the switched phase 2. At an odd phase $A_i=p$ use $a_i=p^{1+Km}17^{Kn}$. Here $m\ge0,n\ge1$ are placement parameters, not labels. Euler's elementary residue rule gives the table mod 197 and the initial gap mod $197^2$. Adjacent supports are disjoint. The reductions at 11,13 and 8 are those of $O$; at 3 the two odd neighbors have product $-1$, and at 17 the even heads are squares ($2$ is a square, $Kn$ is even).

For each type the two available positive log increments have irrational ratio by unique factorization. Nonnegative combinations meet every interval of a prescribed positive width far enough out: take finitely many multiples of the first increment forming a sufficiently fine net modulo the second (pigeonhole gives a nonzero arbitrarily small rotation step in one direction), then add nonnegative multiples of the second. Fixed offsets and $n\ge1$ only change the threshold. Choose one head of every type in $[X,3X/2)$ for large $X$ for the fixed bounded alphabet. Alternatively, at stage $j$ take successive log increments in $[\log2-2\epsilon_j,\log2-\epsilon_j)$ with $0<\epsilon_j\downarrow0,\ \epsilon_1<(\log2)/4$. Start beyond all first thresholds, staying at each stage at least one row and until the next thresholds for all types are passed. The positive lower bound on growth ensures finite stages. In both cases $a_{i+1}<2a_i$, so the intended $r_i=a_{i+1}$ are in range.

At 11 and 13, in the blocks of §1 the first three row maps still have unit secants on a chosen simple disk. The last required divisibility at the terminal head of order $h$ therefore lifts to one subdisk modulo $p^h$. The last secant numerator is a unit; the block loses $h$ digits and maps onto the ring by the finite count. The short 11-guard works in the same way. At 3 and 17 take pairs of rows with heads $(a,B,c)$, $p^h\parallel B$. The condition on the first input is $x(x+B)+ac\equiv0\bmod p^h$. There are simple unit roots modulo $p$ by the neighbor products above and $-1$ square at 17. Lifting and counting give the same conclusion. An initial 3-head uses $b\equiv-r\bmod3^h$.

At 2 the first row uses $b\equiv a-r\bmod2^{v_2(a)+1}$ and maps onto the odds. An odd-start pair with $2^h\parallel B$, $h\ge3$, needs
$$
 x(x+B)\equiv a(B-c)\pmod {2^{h+1}},
 \quad\text{equivalently}\quad x^2\equiv-ac\pmod {2^{h+1}}.
$$
Indeed $B(x-a)$ vanishes there. The right side is 1 mod 8; adding $2^{j-1}$ toggles the next square bit at precision $j\ge3$. Choose one valid disk modulo $2^h$; secant orders 1 then 0 give loss $h-1$ and surjectivity onto odds. Inverting these blocks ensures unit outputs by choosing the next unit input, including across the joins. Thus the active paths exist for every switch sequence by nesting. At exterior primes all divisors are units. At 197 use the table; it never marks a label or a further derivative. At any finite horizon retain enough digits at the five active places and at 197 and apply CRT with $b_0>3a_0$. All fees, reducedness and oddness then hold as ordinary equalities, and the strict gap inequalities make the choices greedy. This last step, not a content substitution, supplies ordinary finite replays.

**[REFUTED]** No uniform return deadline at that cut depending only on 197, depth one, a fixed head cap, and the unit fee and additive identities holds for arbitrarily long finite high prefixes. This does not deny pigeonhole repetitions *somewhere*, or bounds depending on the period of a prescribed periodic word. For example with period $m$ the phase and residue modulo $p^k$ have at most $mp^k$ states at an exterior prime; only after cycle entry is a particular state guaranteed to recur within that bound. For a nonperiodic head word the phase modulo eight in the table does not encode the schedule. **[OPEN]** A bound deduced specifically from one fixed ordinary infinite start is not ruled out by the counterexample. Nor is the high construction itself such a start.

## 6. Reliability, progress and reproduction

### External-dependency reliability

|Input|Status|Exact use and checks|
|---|---|---|
|Schlickewei, $p$-adic Subspace Theorem, as stated in [Bilu, Astérisque 317, Thm. 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5)|Classical peer-reviewed theorem; linked source is an exposition|§2.2 only. Integer vectors $(X,1)$, sup norm $X$, fixed places including infinity, $\lvert p\rvert_p=p^{-1}$ extended to algebraic numbers, independent algebraic forms. Finite lists at fixed pullback depth; no statement uniform in moving lists.|
|[Matveev, Izv. Math. 64 (2000), II](https://doi.org/10.1070/IM2000v064n06ABEH000314), multiplicative statement in [Luca–Oyono, Integers 13 (2013), Thm. 2](https://math.colgate.edu/~integers/n33/n33.pdf#page=3)|Peer-reviewed theorem and published restatement|§4.3. Positive rational bases, real field degree 1; $B\ge\max(3,\lvert e_p\rvert)$ and exponent 1 for the cofactor if present. Take $A_j=\max(1,h(\gamma_j))$, also bounding absolute real log. The bound $1.4\cdot30^{t+3}t^{4.5}(1+\log B)\prod A_j$ for $-\log\lvert\Lambda\rvert$ implies (16); nonvanishing is (12).|
|[Bérczes–Evertse–Győry, Publ. Math. Debrecen 82 (2013), Thm. 2.2, (2.6)](https://publi.math.unideb.hu/paper/1797/download/10_5486_PMD_2013_5748.pdf#page=4)|Peer-reviewed explicit hyperelliptic theorem|§§2.2, 4.4 only. $\mathbb Q$, infinity alone, discriminant and finite norm product 1, no multiple roots, fixed degree $d\ge3$, integer $X,Y$ and nonzero integer twist. The coefficient/twist log height is the log maximum with 1. Taking logs of the bound on $h(X)=\log X$ gives (9).|
|Quadratic inversion, Cauchy coefficient estimate, CRT, elementary valuations and finite lifting|Standard elementary or classical facts|The inverse disk misses the real line, all inverse branches stay off it and are uniformly bounded. All nonunit divisions in the modular tests reserve input digits.|
|R11-O C2, R12-O revised, R12-F O12, R12-RT-O|Internal research notes, not external refereeing|Source of the questions, data and models. Relevant charts, finite witness, weight argument and overlap estimates rechecked or derived above.|
|Alpöge et al., EffectiveSubspace.lean, Dec 2026, per the supplied audit|Unrefereed and not independently verified here|**[CONDITIONAL — ES]** Quarantined. No use of R12-O (7)–(10), moving targets, or conditional radical conclusions in any proof or computation.|

### Mandatory six-tier classification

|Tier|Result|
|---|---|
|1. Full resolution|[OPEN] No resolution of Erdős #282 Odd Greedy.|
|2. Closing a full branch|[OPEN] **B:** U vs P unresolved. **F:** neither bounded-high nor unbounded is closed.|
|3. Excluding or constructing specific families|[PROVED — PAPER] Excludes two simultaneously thin residual slots in the stated blocks, bounded-alphabet late square twists of bounded support, and the rapid label-to-gap recycling family of §4.4. Constructs variable-delay local high words with ordinary finite replays, not infinite ordinary seeds.|
|4. New necessary condition|[PROVED — PAPER] Exact capture orders (4), disjoint first-entry factors (5)–(7), six-lap fork spacing, eventual heavier retention, joint entry congruence (11), resilient radical and scheduling bounds (15)–(17).|
|5. Equivalence|[PROVED — PAPER] On the reconstructed integer tail, late single-lap integrality distinguishes U from P. [REFUTED] Independent descent from endpoint division alone.|
|6. Finite calculation|[EXACT COMPUTATION] Four guarded minima and 64-bit exclusion, full fork levels, C2, capture, reflected periods, switch and additive controls. No extrapolation to L4.|

**What remains to test.** [OPEN] For B the missing information is the location, not the distance, of the two 13 children relative to the pair's fixed integer. One needs an absolute miss for every surviving pair, or a perpetually valid zero lift. For F one needs a reason to **demand** a later use of the separated bases, not just a bound on the price if used. Growing heads alone do not give that demand.

### Reproduction

[EXACT COMPUTATION] From the workspace root, with assertions enabled:

~~~sh
python3 -B theory-exploration/round13/r13-O/verify_r13_o.py
~~~

Observed exit 0. Standard library, integer and rational arithmetic only. The verifier checks finite instances, not the external theorems, asymptotic estimates, or infinite local and ordinary statements. The switch check is over the residue field; arbitrary placement and finite ordinary lifting are paper proofs.

~~~text
guarded minima (1..4 laps): [5767181, 63081551245, 2237777364276621, 27241900084549248349]
13 forks: 4095 parents; C2 fourth-symbol step: 47910207488 lifts 0,10
C2: n15 mod 121 = 110; b16 bits: 2043003 b16 mod 13: 12
quotients: 8 cuts, 2 laps at entry; reflected periods 1..4: [140, 79, 70, 62]
capture at w=1: laps to zero mod 13: [5, 4, 5, 1, 4, 2, 2, 3, 3, 2, 2, 4]
197 high-word switch: 93 -> 165 -> 195; hold 17, return 13
additive slot comparisons: 382
[EXACT COMPUTATION] R13-O PASS (finite checks only)
~~~
