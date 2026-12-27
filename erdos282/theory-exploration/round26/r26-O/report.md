SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R26-O | Almost every crossing ends in equal jumps

This is about high reduced numerators on the original Odd Greedy trajectory. [The repository's R2 §6](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT_R2.md) already forces a long run of equal positive jumps **somewhere** on a sufficiently high climb, for rise cap $J\le1\,002\,000$. The three-letter graph is not new. Here we show that a run cannot change after its fifth letter at a typical height. This puts a long constant run **at the end** of the approach to almost every level, rather than somewhere in a specially engineered interval. We also give a quantitative gain estimate and a version charging excess rises.

## 1. Statement

Work on the fresh, reduced suffix, $a_i n_i=b_i+g_i a_{i+1}$, $g_i b_{i+1}=b_i n_i$, $g_i a_{i+1}<2a_i$, with $b_i,n_i,g_i$ odd. Fix an integer $1\le J\le1\,002\,000$ and a positive integer $m$. A crossing of $X$ from a starting index $s$ means the first index $v>s$ with $a_v\ge X>a_s$.

There is a set of exceptional positive **levels**, independent of the starting seed, meeting every interval of $W\ge3$ integers in
$$ O_{J,m}\big(W/(\log W)^\delta\big),\qquad \delta=1/(3\cdot32!), $$
such that if $X$ is not exceptional, $X-a_s>J(m+150)$ and all rises up to the crossing are at most $J$, then the **last $m$ jumps up to and including the crossing** are equal, positive and cancellation-free. Their common value may depend on the level and trajectory. In particular this holds for density one of the levels of any unbounded rise-capped suffix, simultaneously for any fixed finite list of lengths. This is not time density.

**Unrestricted transfer.** On any finite segment of net gain $G\ge3$, define $E_J=\sum_i(a_{i+1}-a_i-J)_+$. Among the $G$ levels between the initial and final heights (initial excluded), the number of failures of the terminal assertion is at most
$$ O_{J,m}\big(1+E_J+G/(\log G)^\delta\big). $$
Indeed only the last $L=m+150$ steps of an approach matter. If an excess jump of size $D$ from height $a$ is the last such jump in these steps, the level lies in $(a,a+D+JL]$. Sum these lengths, and discard also the first $JL$ levels. A crossing in fewer than $L$ steps outside those levels necessarily has such a jump. Thus along **any** sequence of finite climbs with $G/(1+E_J)\to\infty$, no global cap is required. This applies directly to record intervals of the [unrestricted inventory profile](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/updates/2026-12-22/global-prime-inventory-and-attacks/unrestricted-prime-inventory.md) when its record is unbounded.

A second conclusion, uniform in $m$, is that gain $\exp(O_J(m\log(2m)))$ suffices to force such a terminal run at some crossing. In the notation $E_J=\sum_i(a_{i+1}-a_i-J)_+$ on an arbitrary finite segment, let $P$ be a finite set of primes dividing every denominator on it with $\prod_{p\in P}p>J$ and $p_*=\max P$. Then
$$
 \frac{a_{\rm end}-a_{\rm start}}{1+E_J}
 \le \exp(O_J(p_*\log(2p_*))). \tag{1}
$$
This works without a rise hypothesis. For $J=3$ and a single larger prime the earlier [Crossing bound](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/updates/2026-12-19/main-r1-r3/CROSSING.md) at capped rises is better.

## 2. Tests using the actual middle height

Write $L=m+150$, $R=JL$. Ignore $X\le 3R+1$. The last $L$ inputs are in $[X-R,X)$, outputs at least $X-R$, so $g=1$ on these steps. Write $y=X-j$, $1\le j\le R$, for an internal middle height. A test has a fixed set of primes of positive natural density among primes, such that if **any** divides $y$, the corresponding pattern is impossible. We shall exclude levels for which some offset misses some required test. There are only finitely many tests for fixed $J,m$.

* If the jumps through $y$ are $u,v$, elimination gives $u n_{\rm prev}^2\equiv v\bmod y$. Starting at the positive crossing jump and going backwards, require $uv$ to be a square: a prime with nonsquare $uv$ dividing $y$ prevents the opposite. Indeed the test is needed for each odd $-R\le u\le J$, $1\le v\le J$ with nonsquare product. Adjacent heads have opposite parity, so no jump vanishes. All jumps are therefore positive and equal to $e a^2$ with one squarefree $e$ and odd letters $1\le a\le999$.
* For successive letters $a,b,c$ use $y$ just before the last jump, modulo a prime dividing $y$ and not $e$. Scale heads and denominators by $1/e$. The preceding denominator at head $-b^2$ is $\pm bc$ and its predecessor $Z$ satisfies $Z(Z-b^2)=-(a^2+b^2)(\pm bc)$. Thus at least one of
$$ b^4\pm 4(a^2+b^2)bc $$
must be an integer square if we impose the test for both nonsquares. Indeed two nontrivial quadratic characters are equal or independent, so both can be negative in a common reduced residue class. For the extra forbidden four letters $(441,81,63,7)$, the three inverse discriminants of R2 §6.2 are $-2821959,-3918815316,885822480$, all nonsquares modulo 41. Their signs persist on a fixed progression by quadratic reciprocity. The [upstream checker](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/verification/experiments/r2_jump_graph.py) rerun here verifies these integers, the split graph, and the bound of 27 nonconstant triples after deleting constant self-loops. Consequently the first 150 letters contain five consecutive identical ones: otherwise constant triples occur in at most 28 groups of at most two each. Primes in these tests have positive density by the [prime number theorem in progressions, Theorem 5.10](https://kskedlaya.org/ant/chapter-5.html), always at fixed modulus.

## 3. The new exit test

Consider five equal jumps $e a^2$ followed by $e c^2$, $a\ne c$. Test at $y$ just before the change. Scale by $1/(ea^2)$ modulo a prime not dividing $ea$. Now the five input heads are $-5,-4,-3,-2,-1$, and at zero the denominator must be $-(c/a)^2$. The row from $-j$ maps the scaled denominator $T$ to
$$ F_j(T)=T(j-1-T)/j. $$
Thus $F_1\circ F_2\circ\cdots\circ F_5(T)+(c/a)^2$ must have a root. This is a polynomial of degree 32, not a test that merely the final quadratic discriminant is a square.

Reduce the ratio by writing $a:c=x:z$ in coprime positive odd integers. The triple $(a,a,c)$ requires at least one of $x^2\pm8xz$ to be a square. The [exact enumeration](exit.py) leaves 296 nonconstant ordered ratios. For **each**, there is a prime $7\le q\le59$, $q\nmid xz$, at which the depth-five polynomial has no root. [Independent forward images](../r26-redteam/exit_check.py) check the same assertion without the backward search. The small witness is for the rational polynomial alone; the primes actually used for the row test discard divisors of $ea$.

Why do the witnesses suffice even if a discriminant vanishes? The polynomial has coefficients integral at the witness and unit leading coefficient, so all roots are integral there. Take any prime of the splitting field over the witness and lift the residue-field Frobenius in its decomposition group using the [residue exact sequence](https://www.mit.edu/~anser/files/18_785.pdf#page=41). This element fixes no root: otherwise reduction would give a root in the base prime field. This argument does not presume the witness unramified or the polynomial squarefree. Apply [Chebotarev in the polynomial fixed-point formulation](https://kskedlaya.org/slides/st-colloquium-umd.pdf#page=7) to the **distinct** roots. Away from finitely many primes the same no-root condition has prime density at least $1/32!$, since the permutation group has order at most $32!$. Therefore the departure is forbidden at every tested offset. After the first five equal letters the entire block to its end is forced constant.

## 4. Uniform level counting and the gain bound

For fixed $J,m$, each single test has prime density at least $\beta=1/32!$ (for the four-letter test at least $1/8$ by the common sign class in a character image). For any one offset, the missed levels avoid one residue class at every prime of this test. Here are details making the estimate independent of the starting height. Use an even integer $k$ just above $100\log\log W$, $z=W^{1/(3k)}$. For all sufficiently large $W$, the reciprocal sum $S$ of test primes up to $z$ is between $(\beta/2)\log\log W$ and $2\log\log W$ by partial summation. Upper Bonferroni truncation at $k$ costs at most $O(W^{1/3})$ in interval endpoint errors: the products counted are distinct integers at most $z^k$. The main part divided by $W$ is at most
$$
 \prod_{q}(1-1/q)+\sum_{j>k}S^j/j!\le e^{-S}+O((\log W)^{-2}).
$$
Taking the finite union over tests and offsets proves the assertion. Constants here depend on the length; no growing length is substituted into this estimate.

For the separate quantitative gain bound, avoid the growing list of negative tests by requiring $X$ divisible by $4\operatorname{lcm}(1,\ldots,R)^3$. At a last negative jump $-u$ followed by a positive $v$ through $y=X-j$, $4juv\mid X$. Then $y/j\equiv-1\bmod 4uv$ and $-uv$ cannot be square there by the Jacobi symbol, as in Crossing §1. All remaining tests have a **fixed finite menu depending only on $J$**. Assign a different prime $>R$ to each test at each offset and impose $X\equiv j$ at that prime. All can be selected $\ll_J (R+2)^2$ by the positive densities. CRT gives a progression of log modulus $O_J(R\log(2R))$, including the lcm. The next eligible level above the two initial size bounds is within the claimed gain. With $m=p_*$, a constant rise at most $J$ misses at least one prime of $P$ as a factor; its progression visits a multiple of that prime, impossible. Split at jumps larger than $J$ to deduce (1): there are at most $E_J$ cuts and the removed rises sum to at most $(J+1)E_J$.

**Limit.** Exceptional levels may still accommodate arbitrarily many switches, and the gain bound far exceeds the quadratic cost of losing a single large prime. An arbitrary high trajectory need not have bounded rises or small excess. No high branch has been eliminated in full.
