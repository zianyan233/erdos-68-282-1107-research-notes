SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R80-O | Four-periodic numerators with arbitrary fee switching

This is an attempt to construct or constrain a genuine counterexample, not the classification of an already solved variant. The distinction between one infinite integer seed and a whole progression is essential.

**Result (paper plus exact finite census).** On the original fresh reduced odd greedy iteration, suppose the numerators repeat with period dividing four forever from the initial cut, and are at most 4000. No periodicity of cancellations or choices is imposed. In any interval of length $B\ge2$:

* at an interior cut (at least eight preceding rows of the same periodic numerator tail), the number of possible denominators is $O(B^{2/3})$;
* at the initial cut it is $O(B^{767/768})$.

The implied constants are absolute for this finite height range. In particular no arithmetic progression of starts can give this behavior from that cut, even allowing the pattern to depend on the start. The proof does **not** exclude a single such integer start, a transient of unbounded length before entering the pattern, or longer periods.

## 1. Reduction to at most two fee letters

Use
$$
 b+g y=x n,\qquad b'=bn/g=b(b+g y)/(g x),\quad 0<g y<2x
$$
at a step $x\to y$ of fee g, with odd n and b. Consecutive heads are coprime and of opposite parity. The only nonterminal heads are at least two. At $A\xrightarrow{g}B\xrightarrow{h}C$ the choices $n,n'$ obey
$$
 A(n^2/g)+h C=B(n+n').
$$
Here $g\mid n^2$ by the valuation rule in [R2](../../round2/r2-O/report.md). Write $g=s t^2$ with s squarefree, $n=s t v$. The left hand side is zero modulo $2B$. Since $hC$ is coprime to B, so are $s,v$. Consequently $-AC s\,{\rm sf}(h)$ must be a unit square modulo B for B odd, modulo $2B$ for B even. Replacing h by its squarefree part is valid because $h$ is coprime to B.

Write a lap as odd a, even b, odd c, even d, returning to a (here b is temporarily a head). The two odd-to-odd fee products P and Q satisfy $Pc<4a,\ Qa<4c$ and $Pc\equiv-a,\ Qa\equiv-c\bmod4$, as in [R9 §2](../../round9/r9-O/report.md). Hence $PQ<16$. If a and c are equal modulo 4 then $P=Q=3$. In each bridge the location of its 3 is unique: both placements would require $b<2a/3$ and $b>3c/2$ while $a<4c/3$ (similarly for d).

Otherwise both products are 1 modulo 4. At most one bridge can be expensive, and its direction, if present, is fixed by the strict inequality $5c<4a$ or its reverse. In fact one bridge must be expensive once the whole local context is present. Neither the all-one lap nor a single fee 9 is possible. In these cases all squarefree parts are 1. Put $O=ac,\ E=bd=2^j E_0$ with $E_0$ odd. The even centers give $O=3\bmod4$ and $O=7\bmod8$ if either even head is divisible by 4. The odd-prime conditions give
$$
 (-O/E_0)=1,\qquad (-E/O)=1
$$
in Jacobi notation. Reciprocity gives $(E_0/O)=1$, hence $(2/O)^j=-1$. But either $j=2$ or $O=7\bmod8$, impossible. These local tests hold for an individual lap: the cheap opposite bridge on both sides has fees one. In the equal-mod-four case the placements are already fixed.

Thus up to rotation the four fee patterns are
$$
 1115,\qquad 111(13),\qquad 1133,\qquad 1313 .
$$
If several letters are possible for the **same heads**, place the expensive bridge at $a\to b\to c$. The only pairs are 5 and 13 in the same location, or 5 and the double 3. Indeed $a<4c$ rules out two different locations for fees at least five; having both a 13 placement and a double 3 placement would require $b<2a/13$ or $b>13c/2$ together with $3c/2<b<2a/3$. No triple is possible. Align the letters so the potentially varying positions are consecutive within a block. A switch may be tried even if not actually realizable.

No prime in any fee used in this interior can divide a head. Such a prime enters or remains in the denominator, and its erasure would require at least its square in a subsequent fee, which is unavailable. Every odd head prime is a denominator unit throughout the interior: once in the denominator it could not reach its next head. These assertions are made after the possible initial partial lap. By eight preceding rows there is room for a complete covering label and the relevant local tests. More explicitly, in the opposite-class case the cheap bridge is forced from the inequalities on every complete odd bridge, and the four-center tests on an expensive bridge only use that bridge and the two neighboring cheap edges. For the equal-class case the placement inequalities apply directly on every complete bridge. An arbitrary initial partial bridge is not being assumed legal in both directions.

## 2. Counting classes at a diagnostic prime

We prove at each interior cut an $O(p^{2m/3})$ bound on the number of residues modulo $p^m$ for at least one fixed prime p per pattern or menu. Constants may absorb a bounded number of partial rows and labels. The argument counts possible inputs, not frequencies along an orbit.

At an odd prime power $p^e\parallel x$ of a hit, the hit input v is $-g y\bmod p^e$. Given the output u modulo $p^m$, solving $v(v+g y)=xg u$ gives at most one lift modulo $p^{m+e}$ with that residue, because the derivative is a unit modulo p. Between hits a simple root modulo p likewise gives one lift at unchanged precision. The last row into a p-head has derivative numerator $2v+g y=2v\bmod p$, a unit. Call a row critical if this derivative numerator vanishes modulo p.

**Repeated odd prime.** If p divides both opposite heads, hits are distance two and all intervening rows are regular. There are at most two inverse roots between successive hits. Thus per lap there are at most $4\ell$ choices for $\ell\le2$ allowed fee letters, and at least two p-digits gained. For $\ell=1$ this suffices for exponent $2/3$ even at 3. For $\ell=2$ it suffices at $p\ge5$. At 3 a repeated prime cannot meet a 5 letter: the two local tests at the opposite 3-heads multiply to require the full fee product a square modulo 3. For a switching lap the 5 is confined to one edge and all other variable fees are either 13 in that same position or divisible by 3 (the latter is excluded by 3 among the heads). Thus only a fixed letter can remain.

**Dyadic case.** If both even heads are divisible by four, a 5 or 13 letter is impossible since multiplying the two even-center congruences modulo eight requires $PQ=1\bmod8$. Placements are fixed. Suppose the dyadic orders u and v sum to at least five. From an odd head to the next odd head via an even one of order u, compare two legal input denominators in the same odd class modulo four. In the first row the secant numerator (sum of inputs plus raw gap) has order exactly one. In the second row it is odd. Thus the order of the difference changes by $1-u$. Inverting a prescribed output modulo $2^m$ gives at most two classes modulo $2^{m+u-1}$. Two pairs per lap give four choices and at least three digits gained. A partial first row only costs a constant: the odd-to-even secant argument or the unit secant numerator at an even input applies. **Both orders equal to two are not discarded.**

**Unique odd-prime hit.** Suppose p occurs on just one head, with $p^e$ its exact power. If no critical row is possible between hits for any allowed adjacent labels, the degree-eight regular composition gives at most $\kappa=\min(8,p-3)$ roots modulo p. At the first regular row with raw gap r the three distinct residues $0,-r,-r/2$ are forbidden by unit input, unit output and regularity. The sufficient inequality is
$$
 (\ell\kappa)^3\le (p^e)^2.                                           \tag{1}
$$
The mixed computation even uses $p-1$ instead of $p-3$. To count, fix the sequence of labels first and lift backwards from the forced residue at a late hit. There are at most $\ell^{n+O(1)}$ sequences for n laps, not $\ell^{2n}$ from treating the consecutive pairs independently. The digit gain is ne in those laps. The same calculation with the gains above applies to the two other cases. A terminal forced residue and a partial regular passage add only bounded factors, so rounding the number of laps up proves the asserted residue bound at any precision. The tests below forbid criticality even at an interior cut that starts midway through a regular passage. Taking precision just above $\log_p B$ gives the first interval estimate.

## 3. Two exact censuses

For the unique-hit test start at the p-head A. Absorb successive fees into the raw heights, writing the next five raw heights as $B,C,D,G A,Y$, with G the product of four consecutive fees. Thus $B=g_0 a_1,\ C=g_0 g_1 a_2,\ D=g_0g_1g_2 a_3,\ Y=Gg_4 a_1$. For mixed letters the next fee $g_4$ can differ from $g_0$. In these coordinates the scaled denominator transforms as $v\mapsto v(v+y)/x$ at raw heights x to y. The arrival at $GA$ needs scaled denominator $-Y\bmod p$. The two possible critical points start at B with $-C/2$ or at C with $-D/2$. Their images require respectively
$$
 C^2(C^2-4BD)^2+256B^4DY=0,\qquad D^3+16 C^2Y=0\pmod p.                \tag{2}
$$
A critical arrival from D is impossible. Failing both equations excludes every critical lift, regardless of reachability of the putative critical input.

For a fixed 5 letter one more filter is valid. If 3 divides only A then in the scaled unit rows the inputs at B and C must be C and D modulo 3, respectively (avoid zero at the following row). The second is also $-B$, and the input at D is $-C$. Thus the arrival at $GA$ is $1/D=-B$, forcing $G=1\bmod3$, impossible. The mixed census does not require this additional filter.

Remove the repeated-prime and dyadic cases just proved. Enumerate heads from 2 through 4000, requiring all strict size inequalities, adjacent coprimality, the unit-square tests at the four centers, and exclusion of fee primes from the heads. For the fixed 5 letter apply the preceding 3-test. For each fixed letter look for a prime passing (1) and avoiding both equations (2); for the mixed menu require one common prime with the same property for all four ordered pairs. The table counts the individual letters up to rotation, leaving a letter in the count even when it might switch. Mixed menus are charged in the row of the non-5 letter.

|fee letter|fixed after the local filters|fixed remaining after (1),(2)|mixed menus|mixed remaining|
|---|---:|---:|---:|---:|
|1115|83071169|28|0|0|
|111(13)|307677|4|26816|0|
|1133|19613517|13|471|0|
|1313|21951329|11|0|0|

All 56 remaining fixed words are **locally impossible**, not merely sparse. Independently enumerate all nonzero post-hit residues modulo p leading to the prescribed next hit, then every lift of each modulo $p^2$. For $e\ge2$ require the forced hit value at precision two. For $e=1$ divide once at the hit and require the resulting post-hit residue modulo p in the same list. Some p gives the empty result in every word. The first successful primes in increasing order, with multiplicities, are $3:3,5:13,7:14,11:11,13:5,17:2,19:2,23:2,37:1,41:1,127:1,269:1$. This is a test on a fixed repeating letter; all mixed menus were handled separately.

[First census](fourturn.cpp) rotates the fee word, precomputes squares directly and evaluates (2). [Second census](four_audit.cpp) starts with two odd heads, builds both bridges with all possible placements, checks odd prime signs and the dyadic class separately, and propagates the two critical values in the original unscaled variables. [Comparison and residual audit](switching.py) checks the totals and equality of all 56 exceptional words after rotation, rechecks each mixed menu and exhausts the prime-square tests. Run [four_check.sh](four_check.sh) locally with C++17 and Python 3.9 or newer.

## 4. Pulling back the first eight rows

For each fixed initial eight-step prefix the denominator at the interior cut is a rational polynomial F in the initial denominator, of degree $d=256$, by the exact equations. There are only finitely many prefixes. Let $P=D F$ be integral with $D>0$. The number of target classes for P modulo $p^m$ is still $O(p^{2m/3})$ for the diagnostic p, since multiplication by D cannot increase the count. Put $t=\lfloor(d-1)m/(3d)\rfloor$.

For inputs of derivative order $<t$, any solution modulo $p^m$ at one target c is within $p^{-m+t}$ of a p-adic root of $P-c$. Indeed Newton correction at a residual order m and derivative order j costs order at least $m-j$, keeps derivative order j and raises residual order to at least $2(m-j)>m$; iterate. There are at most d roots, giving $O(p^{2m/3+t})$ input classes.

For derivative order at least t let h be the p-order of the leading coefficient of $P'$ and take $r=\lceil(t-h)/(d-1)\rceil$ for large m. There are at most $d-1$ classes modulo $p^r$: otherwise interpolate $P'$ at d inputs in distinct classes. Each term of the leading coefficient then has order at least $t-(d-1)(r-1)>h$, impossible. This gives $O(p^{m-r})$ classes. Both exponents are at most $(1-1/(3d))m+O(1)$. Choose $p^m$ just above B. This establishes the initial-cut bound without a regularity assumption on the prefix.

**Boundary.** Power sparsity gives a negative test for an open family, not an exclusion of all isolated seeds. There is no claim that a survivor must have four-periodic numerators, or that 4000 is an absolute ceiling.
