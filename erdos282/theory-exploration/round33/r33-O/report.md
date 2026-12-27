SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R33-O | Full rough periods with a fixed congruence test on each of the five words

Suppose one of the five no-cancellation eight-row words of the original odd greedy iteration survives. Use the zero-based numbering in [R31](../../round31/r31-O/report.md). At the phase in this table write $X_i$ for the denominator at lap i, c for the following head, and $P$ for the one-lap polynomial. Put $D_i(t)=X_i+X_{i+t}+c=P^t(-X_i-c)-(-X_i-c)$ for $t>0$.

|word|phase|p|e|modulus M|
|---|---:|---:|---:|---:|
|0|6|11|2|1331|
|1|5|19|2|6859|
|2|6|19|1|361|
|3|7|37|1|1369|
|4|4|37|2|50653|

Here e is the p-order of the product of the heads, $M=p^{e+1}$. Let $\mathcal R_i$ consist of the distinct least lap periods of $-X_i-c$ modulo primes q outside the head primes with $q\nmid 2X_i+c$ and $q\not\equiv1\bmod M$. The actual orbit first enters its phase-marked cycle modulo q at the next row, by reflection; these are the private primes of R31.

**Theorem.** There are infinitely many i such that, for every fixed W, the **actual periods** $r>1$ in $\mathcal R_i$ which are squarefree and have all prime factors greater than W have a union of multiples of natural density one. Finite subunions have density arbitrarily near one. In particular their reciprocal sum diverges, by raising W. This is not density one of the periods.

Unlike [R32 §4](../../round32/r32-O/report.md) the test uses no cut-dependent period cofactor, nor any alternative phase. Some moduli have grown by one digit, weakening the prime condition. Unlike [R22](../../round22/r22-O/report.md) the precision is absolute, but this does not prescribe every cut. Neither the theorem nor the earlier prime-lag results bound the supply from above.

## 1. Finite families of even shifts

Write $C_i(t)=\operatorname{ang}_M(D_i(t))$, where the angular component removes all p-factors and reduces modulo M. By R31 the selected phases are clean: sufficiently late, $D_i(t)$ is a unit at every other head prime. All self-sums $2X_i+c$ are p-units. Each lap, on close enough inputs along the surviving branches, loses exactly e digits of agreement, and in any case loses at most e: use the product of the integral quadratic secants divided by the heads. For inputs agreeing through $e+1$ digits, all intermediate residues agree modulo p, so the losses are exact by the regular slopes of R31 (including word 2, whose phase-2 to phase-6 rows are regular by the full phase-2 slope).

Suppose the theorem fails, and discard a finite prefix so every cut fails. At each cut, for all sufficiently large W, the list of **all** W-rough periods $r>1$ in $\mathcal R_i$ has positive model miss probability, with the independent order model of [R21 §2](../../round21/r21-O/report.md). Indeed failure of the finite subunion property implies a positive miss at some cutoff for the squarefree list. The loss from nonsquarefree members at higher cutoffs is at most $\sum_{\ell>W}\ell^{-2}$.

At any fixed cut i, if t is sufficiently rough and no such period divides t, then $C_i(t)=C_i(1)$. At every good prime power, occurrence in $D_i(t)$ either never happens or is a divisibility test by the least period. For primes dividing $D_i(1)$ the orders at 1 persist, and we forbid the first absent power by excluding one prime factor of its period if it has one. For other nonprivate good primes capable of contributing, do the same at the first level; these primes divide $2X_i+c$. The finite exclusions are absorbed in W. Other contributions are 1 modulo M or are stripped.

Fix an interval of lap indices $0\le i\le B$ after reindexing the tail, and a desired number N of shifts. We can choose
$$ 0=K_0<K_1<\cdots<K_{N-1} $$
all divisible by the primes through $2N$, with arbitrarily large gaps, such that for every $a<b$, both signs and all these i,
$$ C_{K_a+i}(K_b-K_a\pm1)=C_{K_a+i}(1). \tag{1} $$
At an extension all earlier cuts are fixed. Choose W large for their controls and positive misses, larger than $2N$ and all differences between the distinct offsets $-K_a\pm1$. The gaps exceed two. At primes through $2N$ impose $K_b=0$ modulo the prime. At each remaining prime through W avoid the at most $2b$ forbidden classes $K_a\pm1$. CRT gives $K_b=Lk+D$ with $L$ the product of primes through W.

The forms $Lk+D-K_a\pm1$ are W-rough, and above W have distinct roots modulo each prime. Apply the simultaneous avoidance argument in R32 §4: at each form merge the finitely many lists for i, using positive correlation of decreasing events. For finite truncations, comparing each prime's disjoint roots with independent divisibility gives a positive joint lower bound independent of truncation (product of factors $1-O_N(\ell^{-2})$ times the full miss probabilities). For the tails, the weights $k^{-u}/\zeta(u)$ as $u\downarrow1$ give limsup error bounded by the model tail mass times a fixed constant for each form: for positive values the form is injective and at most $(L+|D-K_a\pm1|)k$. Finitely many nonpositive exceptions have vanishing mass. The constants are fixed before truncation. Thus arbitrarily large k work. No uniform control over future anchors, or infinite clique, is needed.

## 2. A periodic limit forced by two equal blocks

For each increasing B choose enough shifts in (1) that two **nonzero** shifts $K_a,K_b$ give identical residues through B digits at positions $0,\ldots,B+1$ (e.g. $N=p^{B(B+2)}+2$). Require gaps greater than B. Along a subsequence their translated sequences converge coordinatewise to the same p-adic sequence Y, by diagonal extraction in the compact residue spaces. The lap and all intermediate rows are continuous over the p-adics; integrality and the finite regular menus persist.

If $Y_i+Y_{i+1}+c=0$ for any i then $P(Y_i)=P(Y_{i+1})$ by reflection, hence Y is constant from $i+1$. Otherwise compare the positive-sign test at $K_a+i$ with the negative-sign test at $K_a+i+1$. The two tested sums tend to the same nonzero $Y_i+Y_{i+1}+c$. Angular components are locally constant there. The two lag-one sums on the right of (1) converge to the two adjacent sums at i and $i+1$, both nonzero. Thus Y has a constant adjacent colour.

In the latter case reduce the colour to the R32 modulus and apply its [adjacent graph](../../round32/r32-O/walk.py) and [reverse enumeration](../../round32/r32-redteam/audit_o.py). The necessary graph constraints use only regular lifts, so apply to this p-adic limit too. All recurrent edges reverse their symbol pairs. Hence the symbols are eventually 2-periodic; agreement of all future regular letters gives arbitrarily many digits backwards, forcing $Y_{i+2}=Y_i$ exactly on the tail. This also covers period one.

## 3. Restoring the lost digits

For every fixed i, comparison from the zero shift in (1) gives
$$ \operatorname{ang}_M(X_i+Y_{i+1}+c)
    =\operatorname{ang}_M(X_i+X_{i+1}+c) \tag{2} $$
whenever the left input is nonzero. This is a statement for all i after the limit has been taken. On the periodic tail the sum $Y_i+Y_{i+1}+c$ is constant. Its order v is at most e: higher agreement between $-Y_i-c$ and $Y_{i+1}$ implies their images $Y_{i+1},Y_{i+2}=Y_i$ agree modulo p, contradicting the self-sum being a unit. In particular that tail sum is nonzero.

There is a tail index i with $X_i\equiv Y_i\bmod p^{v+e+1}$. Indeed fix a tail coordinate j and use $i=K_a+j$ along the convergent subsequence. The shifts are even, so $Y_i=Y_j$, and $X_i$ tends to $Y_j$. Now one forward lap preserves at least $v+1$ digits. Both arguments in (2) therefore have **exactly** order v. Equality of their angular components restores $v+e+1$ digits of agreement of $X_{i+1},Y_{i+1}$. This inducts forever. But finite agreement of depth at least $e+1$ loses exactly e digits each lap, so the starting difference must be zero. The actual increasing integer sequence cannot be eventually 2-periodic. This contradiction proves the theorem.

The opening bound $2e+1$ for the exponent was unnecessary: carrying the actual order v along the entire periodic tail saves e digits. [Finite checks](restore.py) · [internal review](../r33-redteam/audit_o.py). The result remains a necessary condition on bounded words, not an exclusion of any word or the high-head branch.
