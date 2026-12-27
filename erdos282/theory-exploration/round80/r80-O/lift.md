SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R80-O | The unique high cell admits arbitrarily many genuine laps, but finite seeds are sparse

The exception in [the 60-cell theorem](cell.md) is real at **every finite length**. Take
$$
 A=(684113,684116,684119,684122,684121,684122,684119,684116)
$$
and start the odd greedy algorithm at $A_0/b$, with b odd, $15\mid b$ and $b>3\max A$. A lap requests eight jumps with reduced numerator sequence $A_0,\ldots,A_7,A_0$. For every $L\ge1$ there are positive ordinary integer seeds giving L such laps. More precisely put
$$
 p_0=684113,\qquad
 R=p_0\cdot171029^2\cdot684119^2\cdot684121\cdot342061^2,
 \qquad M_L=30p_0R^L .
$$

* The exact number of seed classes modulo $M_L$ giving L laps is
  $\frac38(p_0-18)8192^L$.
* If the terminal denominator is **marked**, meaning $b_{8L}\equiv-3\bmod p_0$, the count is $3\cdot8192^L$. This condition is necessary to continue to another lap. It is not asserted sufficient for the same seed.
* Four or more laps require an initial denominator above $10^{129}$. This finite bound comes from the exact three-lap marked minimum, not from a random residue heuristic.
* In any interval of length B the number of positive integer seeds capable of continuing this particular word indefinitely is $O(B^{\log 2/\log 684121})$, exponent $0.05158922679\ldots$. The estimate does **not** imply emptiness.

## 1. Exact step equations

All steps in a lap must be uncancelled by the near equality of the heights, so from x to y the only possible choice and next denominator are
$$
 d=(b+y)/x,\qquad b'=bd .
$$
Conversely if the choices are odd integers and the fractions reduced throughout, these are the actual odd greedy steps: $0<y<2x$ makes d the least admissible odd integer. The lower bound on the initial b ensures freshness, since denominators increase and after each subtraction the new reciprocal $bd/y$ is greater than d.

At 2 the conditions are automatic for an odd initial b. From odd x to even y the quotient is odd. At the next step from y to odd z with $e=v_2(y)$ we need $b'+z\equiv2^e\bmod 2^{e+1}$. At $y=684116$ one has $e=2$ and the two neighboring odd residues are 1 and 7 in either order modulo 8; $b'\equiv 5/x\bmod8$ gives the claim. At $y=684122$ one has $e=1$, neighbors 1 and 3 modulo 4, $b'\equiv3/x\bmod4$. No odd prime apart from the five dividing the heads is needed for integrality or reduction. The condition at 3 and 5 is just retention by multiplication.

## 2. Five independent prime tests

Each odd prime p of the heads occurs to order one at its hit positions. On an input hit x, b is forced to be $-y\bmod p$. Between hits use $b'=b(b+y)/x$ over the residue field, with $p\nmid x$. Record positions modulo eight. The first menu counts acceptable initial b residues to reach the forced value at the first hit. Each transition menu counts residues **immediately after** one hit which reach the next forced value; the final entry counts the transition wrapping around the lap.

|p|hit positions|first|transition sizes|
|---:|---|---:|---|
|684113|0|1|8|
|171029|1,7|2|8,2|
|684119|2,6|4|2,2|
|684121|4|6|2|
|342061|3,5|2|2,4|

Every passing residue has all intermediate factors $2b+y$ nonzero modulo p along the regular steps. [Backward computation](cell_lift.py) inverts the quadratics. [Independent forward audit](lift_audit.py) enumerates every input modulo these five primes and checks the slopes on all passing paths.

To see why these small tables suffice at arbitrary precision, work backwards. Given the denominator after a hit modulo $p^k$, solve $v(v+y)=x b'$ modulo $p^{k+1}$ with $v=-y\bmod p$. Since $p\parallel x$, the right side is known, and the derivative $2v+y\equiv-y$ is nonzero. There is exactly one lift, obtained successively by a linear equation in each new digit. Between hits each selected regular branch lifts uniquely at the same precision by the checked slopes. Different choices give different initial residues: the forward equations recover the entire branch including the residue after each hit that has another p-digit available. Thus the menu sizes **multiply**, without assuming statistical independence.

For a marked word include the final 53 boundary as one more $p_0$ hit (53 is the offset, not the actual head). At the other primes there is no additional hit after the final input hit. In the displayed order the five counts and moduli are
$$
 (8^L,p_0^{L+1}),\quad(16^L,171029^{2L}),\quad
 (2\cdot4^L,684119^{2L}),\quad(3\cdot2^L,684121^L),\quad
 (8^L/2,342061^{2L}).
$$
A later denominator divisible by p cannot reach a future p-hit with nonzero residue. The forced values therefore guarantee reduction at every hit, including the final one. At the last input hit of a prime with no future hit, the output is unrestricted modulo that prime.

For an unmarked word require only that its terminal denominator is not divisible by $p_0$. Of the $p_0$ residues immediately after the last input hit of $p_0$, exactly 18 reach zero under the seven regular rows (same two checks). The last input hit lifts uniquely for each of the other $p_0-18$ residues. Thus replace $8^L$ in the first count by $8^{L-1}(p_0-18)$. Finally combine the five powers with $b=15\bmod30$ by CRT. This proves both exact counts and gives genuine finite trajectories. Even the single test at 684121 gives the interval estimate by taking $L=\lceil\log B/\log 684121\rceil$ for $B>1$.

## 3. Exact finite seed cost and witnesses

The least marked b at each of the first three lengths is below. All three exceed $3\max A$.

|laps|classes|least b|
|---:|---:|---|
|1|24576|1263724980094059563084883348482487718884838993485|
|2|201326592|28681752832150245641818825045638875278304053995840491500104023904642228388054584526037625|
|3|1649267441664|4365444859255068367219667713617289829410802981521466555365368858599791812502269448257174734952696444357352731033753152982225194775|

[Meet-in-the-middle search](short_seed.py) splits the CRT sums into the two powers of 171029 and 342061 versus the others. Sort the first partial sums modulo $M_L$; for every second partial sum test the first wrapped completion or the smallest first sum if none wraps. For $L=3$ the lists have $1048576$ and $1572864$ entries, not a trillion. [Second calculation](seed_cost.py) checks every local residue forward and verifies that the cardinalities exhaust the independently certified counts. It instead writes the result as $b=c+Bz$ with c given modulo the second product B, and minimizes z in the first modulus by cyclic successor search. Both computations give the same ordinary minima. Marking is forced by the next actual step out of the terminal $p_0$, which proves the lower bound for four laps.

The [generator](cell_lift.py) also produces seeds of 52, 97 and 457 decimal digits for 1, 2 and 10 laps respectively. [Independent audit](lift_audit.py) contains all three exact seeds and verifies 8, 16 and 80 steps. To avoid writing a doubly exponential final denominator, it begins with the product of the input heights times 30 and all distinct heights as modulus, and divides the modulus by the current height at each step. Knowing b modulo m and having $x\mid m$ determines the integrality of d and $b'$ modulo $m/x$. The retained factors allow a full reduction and parity test at every row. The one-lap witness was also run directly with ordinary integers (39259-bit final denominator).

**Limit.** One may lift arbitrarily long prefixes with compatible local data. This gives neither a single ordinary positive denominator for infinitely many laps nor a proof that there is none. In particular a uniform upper bound on residence from local congruences alone is false in the identified cell.
