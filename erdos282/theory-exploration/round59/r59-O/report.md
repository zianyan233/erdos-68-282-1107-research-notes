SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R59-O | Four mandatory switches and an obstruction to fixed-modulus isolation

Keep the original odd greedy hypotheses of [R58](../../round58/r58-O/report.md): a fresh surviving suffix, unbounded numerators, all rises at most three, and $a_n<P<Q$ with sufficiently large primes $P^h Q\mid b_n$. Write $\delta=Q-2P^h$, $R=(1-1/P)Q$. In the near-loss branch $\delta^2<7R$ that report gives $h=1$, $P=1+\delta k$ with $20\mid k$, $\delta\equiv19\bmod20$, and $\delta^2>4R$.

We strengthen this to
$$
 \boxed{\quad 140\mid k,\qquad \delta\equiv39\ \text{or}\ 119\bmod140 .\quad}      \tag{1}
$$
In particular $P\equiv1\bmod140$. Moreover, at each of the four centers
$$ C_d=Q(P-dk)-3,\qquad d=7,10,13,16,$$
a common word of **actual numerators** must occur:
$$ C_d-6,\ C_d-3,\ C_d,\ C_d-1,\ C_d+2,\ C_d+5.                          \tag{2} $$
For $d=10,13,16$ this word is preceded by $C_d-9$. No assertion is made that the whole intervening climb is monotone. In particular every odd prime dividing any of the eight numbers $C_d,C_d-1$ is 1 modulo 3. Section 3 describes a precise limit of purely local tests; it does not give an actual prime pair or an orbit.

## 1. Synchronized return graph

Put $M=PQ$, $y=-Qk-1$. Use the five gaps $d=7,10,13,16,19$ at $T=M+dy$. As in R58 §3, $T$ and $T+d$ are forbidden multiples of P and Q respectively, $T\equiv1\bmod3$, and they are in the interior of the stretch with 3 present. The margin to $2P^2$ tends to infinity already at 7. Throughout each crossing word, every fixed prime $p>3$ is absent from the denominator once P is large enough depending on p: the [fixed-prime first-crossing bound](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/R2_AUDIT.md) §2 gives a finite gain threshold for that p, and no cost $g_i\ge p^2$ can occur on the remaining stretch because $g_i<9$. Apply only at 5 and 7 for (1)–(2). Thus the denominators and the choices of all steps of these words are units modulo 35. Each step has cancellation one by the bounded changes and large heights.

Repeat R58's last-entry argument, **keeping a single itinerary for both primes**. In offsets from T the entry is $-2\to1$ and exit $d-1\to d+2$. Try every internal offset strictly between 0 and d avoiding height 0 modulo 3. For signed incoming and outgoing odd jumps U,V at height Y keep $U\equiv V\bmod\gcd(2Y,8)$, and if all prime factors of $|UV|$ lie in $\{3,5,7\}$ require the Jacobi symbol $(UV/Y_{\rm odd})=1$. This is necessary by (2) of R58, and depends only on $Y\bmod840$ by reciprocity. Keep the denominator residue b modulo 35 as part of the state: for each odd change V at most 3, try **all** units f modulo 35 and require
$$ Yf=b+Y+V,\qquad b'=bf\pmod {35} .$$
This is a necessary-condition graph; missing all paths rules out the gap. Keep edges both reachable from entry and extendible to exit, allowing arbitrarily many returns.

[Forward computation](words.py) and [backwards edge computation](../r59-redteam/reverse.py) use $k,\delta\bmod840$ under the R58 restrictions including $(M,210)=1$ and $M+y\equiv1\bmod3$. The counts of surviving projections $(k,\delta)\bmod7$ after intersecting the gaps through each d are:

|through d|7|10|13|16|19|
|---|---:|---:|---:|---:|---:|
|pairs|23|16|6|3|2|

At 16 they are $(0,0),(0,1),(0,4)$; at 19 only $(0,0),(0,4)$ remain. Combining with the old classes gives (1). In the reverse implementation the input data reduce to 296 tuples $(k\bmod7,\delta\bmod7,M\bmod840,y\bmod840)$; 16 remain at 19. The [separate-prime probe](residual.py) is weaker and is not used to deduce the table.

## 2. Consequences for the real crossing word

For each of those 16 tuples, follow the surviving edges backwards from exit, fixing the next jump when applying the center tests. With offsets now from $C_d=T+d-3$, the exit is $2\to5$. For all four d through 16 the only possible predecessors in turn are $-1,0,-3,-6$, with the additional predecessor $-9$ for $d\ge10$. The reverse script checks all 64 cases. This does **not** claim absence of earlier loops at 13 or 16.

Write $C=C_d$, let f be the choice from $C-3$ and g the choice from C. Applying the doubled congruence at C and $C-1$ gives
$$ 3 f^2\equiv-1\bmod 2C,\qquad g^2\equiv-3\bmod 2(C-1). $$
Hence the odd prime claim by quadratic reciprocity, since neither center is divisible by 3. There is also an exact quartic restriction, not just two separate square conditions:
$$ (2f^2+f)^2\equiv-3\bmod (C-1). $$
Indeed $Cg=(C-3)f^2-Cf+C-1$. These tests are on moving moduli and are not covered by the construction below.

## 3. A simultaneous local escape, even for prime powers

Consider a test of the following specific form: choose any finite list of gaps $d\equiv1\bmod3,\ d\ge7$ and any fixed residue modulus m. At each gap demand the entry and exit rules, integer height restrictions, the parity and Jacobi tests, and the exact **uncancelled step equations modulo m**, with choices units and denominators 3 times units. The residues at one gap need not be connected by actual intervening steps to the next. Replace primality of P,Q by being units at the tested primes. This test cannot eliminate all candidates, even if all the listed gaps and primes are tested simultaneously.

Enlarge m to be divisible by 840. Take k an arbitrarily large multiple of m. Let $\delta=10k+a$ where $0\le a<m$ is 3 on the 2- and 3-parts of m, 4 on all other prime powers. Define P,Q,M,y as above. Then P,Q are coprime integers, both units modulo m, and satisfy the required mod 3 and mod 140 conditions. Also $\delta^2/R\to5$, and for every fixed gap the distance below $2P^2$ grows since $dQk/(P\delta)\to d/5>1$. Use the same word shape at every gap, rising by threes from $T-2$ to C, then taking $-1,3,3$. Its internal heights avoid 0 modulo three; the offsets between endpoints cannot hit further multiples of P or Q for large k. At the only two nonconstant turns $C\equiv2\bmod12$, $C-1\equiv1\bmod12$, giving the requisite mod-eight and Jacobi signs. Begin with denominator $-3$ and choice 1 until $C-3$. The last four choices, starting there, are given by this single CRT prescription:

|prime part|C locally|choices|denominators after those choices|
|---|---:|---|---|
|2,3|2|$1,-1,7,7$|$-3,3,21,147$|
|5,11|3|$2,-4/3,13/2,12$|$-6,8,52,624$|
|others|3|$1,-1/3,3,11/5$|$-3,1,3,33/5$|

Each rational row satisfies $Y f-b=Y'$ and $b'=bf$ exactly at the indicated formal C and all divisors are units at the assigned primes. Hence it works to every fixed power. [Exact CRT replay](escape.py) checks the step identities also at the large positive heights, modulo the requested modulus.

This is **not** a counterexample. In particular no simultaneous primality, full congruence at every divisor of the moving centers, compatible positive starting denominator or single trajectory joining the windows has been produced. Increasing only the fixed transfer modulus without enforcing one of these missing conditions cannot finish this branch.
