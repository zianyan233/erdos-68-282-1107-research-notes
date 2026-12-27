SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R34-O | Forcing nontrivial principal units without increasing the modulus

Use [R33](../../round33/r33-O/report.md)'s five candidate words of the original odd greedy problem, zero-based phases, strict increasing denominators $X_i$ indexed by laps, following head c and reflected periods. Retain its exact moduli $M=p^{e+1}$, with e the p-order of the product of the heads:

|word|phase|p|e|M|
|---|---:|---:|---:|---:|
|0|6|11|2|1331|
|1|5|19|2|6859|
|2|6|19|1|361|
|3|7|37|1|1369|
|4|4|37|2|50653|

**Theorem.** Suppose one word survives forever without cancellation. At infinitely many cuts i of its listed phase, the following assertion holds for every fixed W. Use only private primes q at that cut satisfying
$$ q^{p-1}\not\equiv1\pmod{p^{e+1}} . $$
Their distinct least lap periods of $-X_i-c$ modulo q, restricted to squarefree periods $r>1$ with every prime divisor greater than W, have multiples of natural density one. Finite unions suffice to approach density one arbitrarily closely. Here q is outside the head primes, divides some $D_i(t)=X_i+X_{i+t}+c$, and does not divide $2X_i+c$. The actual trajectory first enters its marked cycle at the next row modulo q.

In place of excluding one residue of q, we now exclude **all** $p-1$ lifted roots of unity of order dividing $p-1$. There is one per nonzero residue modulo p, by successive linear lifting using the unit derivative. In particular on words 2 and 3 the witnesses have nonzero Fermat quotient at the indicated p. No multiplicity-one assertion is made. The result does not prove the hypothesized survivor exists or rule it out.

## 1. Powered colours

Replace the colour of [R33 §§1–2](../../round33/r33-O/report.md) by
$$ C_i(t)=\operatorname{ang}_M(D_i(t))^{p-1}\bmod M, $$
where the angular component removes the p-power. We recall the interface to that argument because losing the first digit changes the rest of the proof. At the indicated clean phases every other head prime is absent, by [R31](../../round31/r31-O/report.md). On a sufficiently rough lag, private primes outside the displayed condition contribute 1 to this powered product. Old prime powers contributing at lag one are controlled by excluding the first new period of each, and nonprivate primes by the same finite exclusions. Thus, if the theorem fails, after a finite prefix each cut admits the same lag-one test as R33 with this colour: avoid multiples of its listed rough periods. The positive miss probability for all sufficiently high roughness cutoffs follows by bounding the model probability of a square factor beyond W by $\sum_{\ell>W}\ell^{-2}$.

Specifically, the R33 finite-shift construction uses only these facts and not injectivity of the colour. For each B impose the tests at $K_b-K_a\pm1$ from each earlier anchor $K_a+i$ for $0\le i\le B$, on an arbitrarily large finite list of even shifts $0=K_0<K_1<\cdots$ with large gaps. At each extension choose the cutoff for the previously fixed cuts; the CRT small-prime conditions and the finite-model avoidance with the weighted tail bound of [R32 §4](../../round32/r32-O/report.md) are unchanged. Two nonzero translates agreeing through B digits on the block exist by pigeonhole. Passing to a subsequence gives a common coordinatewise limit Y on the same regular p-adic branches. The two signs, tested a lap apart, give constant powered colour on the adjacent sums $Y_i+Y_{i+1}+c$. If one such sum is zero then the image of the reflected input equals that of the original, so the tail is constant instead. The comparisons from the zero shift give for every i
$$
 \operatorname{ang}_M(X_i+Y_{i+1}+c)^{p-1}
 =\operatorname{ang}_M(X_i+X_{i+1}+c)^{p-1}\pmod M \tag{1}
$$
whenever the left input is nonzero. These assertions apply simultaneously in the limit; there is no infinite list with a uniform bound on the finite exclusions.

## 2. Finite test for the limit

The original two-symbol test is insufficient after taking powers: it leaves branching in four of five cases. Instead observe L consecutive symbols at each position. Let $s=1$ on word 3 and 2 otherwise. A symbol is a residue modulo $p^s$ using the R31 regular menus: one initial letter on word 3, the initial and next post-division letters on the others. Each compatible window determines its first input modulo
$$ N=p^{s+e(L-1)} $$
by the unit secant and loss of e digits per lap, or directly by the finite lift enumeration. For a possible edge (shift the window by one), let z denote the sum of the two lifted inputs plus c modulo N. If $z=0$ allow any powered colour $C\equiv1\bmod p$. Otherwise let $j=v_p(z)$ and require
$$ C\equiv(z/p^j)^{p-1}\pmod{\min(M,N/p^j)} . $$
This checks only digits actually determined, including after a large cancellation. Keep C fixed along a path.

The [incremental check](refine.py) keeps only edges on cycles before adding each new symbol. This is necessary on a sufficiently late tail of an infinite path, since all other edges of a finite graph occur at most once. The [direct final-window audit](../r34-redteam/audit_o.py) omits this pruning, exhausts all windows with one extra symbol, and solves the lift by testing every next digit. Counts of recurrent vertices including their colours agree:

|word|alphabet|final L|recurrent vertices at L=2|at final L|
|---|---:|---:|---:|---:|
|0|8|3|174|64|
|1|24|3|1192|576|
|2|16|3|113|64|
|3|10|4|494|100|
|4|8|3|384|64|

Every final recurrent window has **identical first and third symbols**. On word 3, L=3 would still leave 20 non-reversing transitions. Thus the limit has eventual symbol period dividing two. Agreement at every future regular branch yields infinitely many digits of agreement at the current input by exact loss, hence $Y_{i+2}=Y_i$ on that tail.

## 3. Why the powered comparison restores the digits

On the periodic tail let v be the order of the constant sum $Y_i+Y_{i+1}+c$. As in R33, $v\le e$: if it were larger the images of $-Y_i-c$ and $Y_{i+1}$ would agree modulo p, forcing $Y_{i+1}=Y_i\bmod p$ and contradicting the unit self-sum. Because the translates are even and converge at every fixed tail coordinate, at some sufficiently late index i the actual and limiting values agree through $v+e+1$ digits.

Advancing one lap preserves at least $v+1$ digits. The two inputs of (1) thus have exact order v and their stripped units agree modulo p **before** using (1). For such units A,B the factor $(A^{p-1}-B^{p-1})/(A-B)$, interpreted as a polynomial, reduces to $(p-1)A^{p-2}$, a unit. Consequently (1) restores $v+e+1$ digits of agreement at $i+1$. Iterate. Any finite agreement at depth at least $e+1$ would lose exactly e digits per lap on these regular branches, so the initial agreement must have been exact. This contradicts strict increase of the ordinary orbit.

This establishes density one of the **multiples**, not density of the periods themselves. We have neither an upper bound contradicting this supply nor an exclusion on the high-numerator branch.
