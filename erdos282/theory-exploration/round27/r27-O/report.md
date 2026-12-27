SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R27-O | A growing terminal length for almost all first crossings

Use the original reduced odd greedy suffix and first crossings of [R26 §1](../../round26/r26-O/report.md). Fix an integer $1\le J\le 1\,002\,000$. Consider **any** segment with net numerator gain $G\to\infty$; let $E=\sum_i(a_{i+1}-a_i-J)_+$. For fixed $0<\rho<1/3$ take any integer $6\le m\le(\log G)^\rho$. Among the $G$ levels above the starting height up to the ending height, count those whose first crossing does not end with $m$ equal positive cancellation-free jumps, including the crossing jump itself. An upper bound, uniform in starting height, is
$$
 O_{J,\rho}\left((m+160)(1+E)+G(\log G)^{o(1)}
 \left[(\log G)^{-1/32}+m^2(\log G)^{-3/4}
 +m^{3/2}(\log G)^{-1/2}+m(\log G)^{-11/32}\right]\right).
$$
In particular the exceptional proportion tends to zero if $m(1+E)=o(G)$. Even if only $G/(1+E)\to\infty$, one can take the integer part of the minimum of its square root and $(\log G)^\rho$. This is level density, not time density. It does not follow by substituting a varying length into the fixed-length result of R26.

## 1. Test arithmetic and sieve

Write $L=m+160$, $R=JL$. Discard the first $3R+1$ levels and those having an excess jump in the last $L$ steps (or the whole prefix if shorter). For the last such jump of size $D$ from $a$, charge $(a,a+D+R]$; the total cost is $O_J(L(1+E))$. All remaining prefixes have length at least $L$, their last $L$ input heads lie in $[X-R,X)$ for level $X$, and every such step has $g=1$ by $g a_{\rm next}<2a$ and oddness of $g$. The jumps are odd. A test at a head $X-j$ forbids any prime dividing that head for which all members of a specified list of nonzero rational numbers are quadratic nonresidues. Exclude primes of bad reduction throughout.

If their square classes have binary rank $r$, the prime density is $2^{-r}$ unless an odd subproduct is a square, when it is zero. Indeed each nontrivial rational square class gives a nonprincipal quadratic character on the common unit group by quadratic reciprocity. The character image therefore has size $2^r$ and contains the all-minus vector exactly when all relations have even weight. Rational entries can be replaced by numerator times denominator.

For each prescribed collection of at most six **distinct offsets** with test densities summing to $s$, the number of compatible levels in any interval of length $G$ is at most $G(\log G)^{-s+o(1)}$. All moduli and bad primes here are bounded by $(\log G)^C$ for a fixed $C$: positive patterns have a fixed finite menu, and variable tests below use only bounded-degree polynomials in $d\le R$. To justify uniformity, fix any small $\epsilon>0$, take even $k$ just above $1000\log\log G$, and use primes
$$
 \exp((\log G)^\epsilon)<q\le z=G^{1/(4k)}.
$$
For each $q$ let $f(q)$ count forbidden offsets. These forbid distinct residues since $q>R$, **even for identical sign lists**. By [Siegel–Walfisz](https://mathworld.wolfram.com/Siegel-WalfiszTheorem.html) with exponent $A>C/\epsilon+1$, summing reduced residue classes and partial summation gives
$$
 S=\sum f(q)/q=s((1-\epsilon)\log\log G-\log(4k))+o(1).
$$
The summed exponential errors absorb all polylog factors. Upper Bonferroni to degree $k$ has interval counting error at most $6^k z^k$ by CRT and uniqueness of squarefree products. The main term divided by $G$ is at most $e^{-S}+\sum_{j>k}S^j/j!$, with negligible tail since $S\le 10\log\log G$. Letting the fixed loss be arbitrarily small gives the stated exponent, not an effective threshold. Densities are added only at distinct offsets.

## 2. Positive runs and the departure test

Recall [R26 §2](../../round26/r26-O/report.md). Through a middle head $y$ the jumps $u,v$ obey $u n_{\rm prev}^2\equiv v\bmod y$. A nonsquare product gives a density $1/2$ test there. For consecutive positive jumps with square adjacent products, write them as $e a^2$ for common squarefree $e$ and odd letters $a\le999$. A triple $a,b,c$ failing the square test on
$$ b^4\pm4(a^2+b^2)bc $$
gives density at least $1/4$ at the head before the third jump. The extra forbidden quadruple $(441,81,63,7)$ gives density at least $1/8$ there before its last jump, since its three discriminants admit simultaneous negative signs modulo 41. The [upstream graph verification](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/verification/experiments/r2_jump_graph.py) gives at most 27 nonconstant triples on a passing path. Hence any 150 such letters contain five identical successive ones: otherwise at most 28 groups of at most two constant triples are possible.

For five identical letters $a$ followed by $c\ne a$, reduce $a:c=x:z$. Passing the last triple requires one of $x^2\pm8xz$ square. At the head before the change, scale heads and denominators modulo its prime divisor by $1/(ea^2)$. The target denominator is $-(z/x)^2$ at zero. From head $-i$ the map on denominators is $T\mapsto T(i-1-T)/i$. Starting at the target, for $i=1,\ldots,5$ retain both rational preimages of $w$ when $(i-1)^2-4iw$ is square, and otherwise append that discriminant to one common list and stop that branch. If all listed values are nonsquares modulo the prime, only the rational branches can survive reduction: induct on depth, retaining repeated roots once. Bad primes include 2, primes through 5, divisors of scales, and all rational denominators involved.

[Exact enumeration](links.py) and [independent integer recursion](../r27-redteam/audit_o.py) find 296 possible ratios. Every tree dies with at most five entries and no odd square relation. Densities multiplied by 64 have histogram $2:1,\ 4:10,\ 8:283,\ 16:2$. In particular each departure gives at least $1/32$, without a splitting-field estimate.

Thus a positive block with 150 jumps followed by a change from the 150th to the 151st has a test of density at least $1/32$ at or before that change: either a graph failure or the first departure after a constant five. In particular remove levels not ending in six equal jumps by considering just the last 160 steps. A last descent there gives a negative-to-positive pair, with descent size at most $160J$ by first crossing. Otherwise a change within the last six gives the preceding argument. The offsets and patterns here have bounded cost depending only on $J$, proving the first logarithmic term.

## 3. A last descent in the longer block

If the last descent is $-d$, take its bottom $y$ and the following two jumps $v,w$. These exist since six equal final jumps are now guaranteed. At $y$ the test on $-dv$ has density $1/2$. At $y+v$, if $vw$ is nonsquare there is another pair test. Otherwise reduce modulo a prime dividing $y+v$: the denominator at $y$ is $\pm\sqrt{vw}$, and its predecessor satisfies $Z(Z-v)=(d-v)(\pm\sqrt{vw})$. Unless one of
$$ v^2\pm4(d-v)\sqrt{vw} $$
is square, this adds at least $1/4$. For fixed $v,w$ each nonconstant linear expression takes only $O_J(\sqrt m)$ square values for $1\le d\le R$. There are $O_J(m^2)$ choices of offset and descent in total, $O_J(m^{3/2})$ exceptional ones with just the first test. This proves the two middle terms.

## 4. A last positive switch

Otherwise let the final run have length between 6 and $m-1$. Its first $v$ follows $u\ne v$ at $y$ with at least 150 preceding positive jumps. Only $O_J(m)$ offsets and a fixed menu of local patterns are needed. If $uv$ is nonsquare, use the pair alone. Otherwise normalize $u/v=(x/z)^2$ with coprime odd $x,z\le999$. Besides the test at or before $y$ in §2, use centers $y+rv$, $1\le r\le5$. Scaling by $1/v$ and working backwards from $-1$ at the center gives children $-1,i$ at inverse row $i$ from $-1$. Kill the positive child $i<r$ at the next row by demanding that $-i(3i+4)$ be nonsquare. The remaining values at $y$ are $-1,r$. The final inverse row from head $-r-u/v$ has discriminants, multiplied by $z^2$,
$$ r(r+4)z^2+4x^2,\qquad -r(3rz^2+4x^2). $$
Use their simultaneous negatives with the preceding $r-1$ demands at this center. A failed sign test contributes zero.

* If $4x^2+5z^2$ is not square, centers $r=1,2,3$ together give at least $20/64$: the first gives $16/64$ or more, and whenever the second fails, the third succeeds. Adding §2 gives $22/64$.
* For the 279 other reduced nonconstant ratios the centers $r=2,\ldots,5$ together give at least $15/64$. The earlier test gives at least $8/64$. Indeed a graph failure suffices. Otherwise start from a departure after five identical letters. The 46 scaled ordered pairs of letters giving density below $1/8$ have forward closure of size 65 under $(a,b)\mapsto(b,c)$ for passing triples. None reduces to one of these 279 ratios. Hence a passing path to the current switch cannot start with such a weak departure.

Both finite claims are checked in the two implementations linked above; the closure even allows the forbidden quadruple. Summing with the uniform sieve gives the final term. All four exponents save a power of $\log G$ for $\rho<1/3$.

**Consequence and boundary.** Any prime $p\le m$ dividing the denominator at the start of the terminal run must divide its common rise: otherwise one of the $m$ input heads vanishes modulo this persistent prime. Thus the product of these distinct primes is at most $J$. This does not exclude exceptional levels, large excess, or the bounded cycles; it is not a termination proof.
