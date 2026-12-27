SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R20-O | A common upper clock for all five low odd words

Internal paper argument. Unlike R16–19, the finite-field part applies to **all five** cyclic, no-cancellation head words of the project's ceiling-42 reduction (using that classification as input, not reproving it):

    8 11 16 13 16 11  8 13
   19 20 29 20 19 34 25 34
   16 19 32 29 26 23 34 29
   23 24 25 36 23 30 37 30
   24 35 36 37 40 27 32 37

The rows are transcribed from [the project table](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/updates/2026-12-21/atg-witt-jets-and-carries/README.md). The conclusion prices modular periods, not the existence of an ordinary integer start. The high-head case is not covered.

## 1. Statement

Fix a listed word, any phase and a prime $q$ outside 2 and the head factors. Use the eight-row lap on the denominator. From **any** residue modulo $q$, let $\mu$ be the number of laps before cycle entry and $d$ the least cycle length in laps. Uniformly as $q\to\infty$,
$$
 \mu+d\ \le\ (2\log 2+o(1))\frac{q}{\log\log q}. \tag{1}
$$
All logs are natural except explicit base 2. The number of distinct **periodic states in total** at the phase satisfies the same bound. In particular for every exterior prime contributing a base period $d$ at a reflected cut of R19, $q\gg d\log\log d$. The same estimate controls the actual transient and period starting earlier. Counting rows instead of laps costs a factor eight.

For a **fixed** lap orbit and every large $Q$, after $O(Q)$ laps there is a common period $L$ modulo all allowed prime powers $q^e\le Q$ with
$$
                         \log L=O(Q/\log\log Q).                  \tag{2}
$$
This is an upper bound on the lcm of the actual least periods. It does not assert that a prescribed temporal shift works. The selected clock for prime powers can depend on the input.

## 2. The five exact critical portraits

Write $x=b_i/a_i$, $c_i=a_i/a_{i+1}$. Then $b_{i+1}=b_i(b_i+a_{i+1})/a_i$ conjugates phase by phase to $f_i(x)=x+c_i x^2$. The row's critical point is $-1/(2c_i)$ and its first image is $-1/(4c_i)$. At target phase $j$ use the positive magnitude $z_{j,t}$ of the critical image from $t$ rows back. Its recurrence is
$$
 z_{j,1}=1/(4c_{j-1}),\qquad z_{j,t+1}=z_{j-1,t}(1-c_{j-1} z_{j-1,t}).
$$
The [exact certificate](portrait.py) checks all 40 target phases. For each word, magnitudes through age six are positive and pairwise distinct at each target phase; all age-two magnitudes are less than $1/(2\max c_i)$, and every age-six magnitude is smaller than every age-one and age-two magnitude of the word. The interval $(0,1/(2\max c_i))$ is invariant and all magnitude maps are strictly increasing on it and strictly decrease the magnitude. Thus all ages are distinct: for a comparison whose younger age is 1 or 2 use the six tests and the age-six bound; otherwise pull equality back to younger age two by injectivity. This argument is over the rationals, not an order on the finite field.

For a fraction with absolute numerator and denominator at most $H$, a row has new bound $84 H^2$, before reduction. Initial magnitudes have height at most 168. Thus the log height at age $t$ is at most $10\cdot2^t$, and the nonzero cross difference for any two ages at most $h$ has log magnitude at most $\log 2+20\cdot2^h$. Take
$$
                 h=\lfloor\log_2(\log q)\rfloor-10.
$$
For sufficiently large $q$ every comparison through $h$ therefore survives reduction. Denominators are units at the allowed primes. This gives a growing depth **at every sufficiently large prime**, not just outside a separate density-zero set.

## 3. Binary tree argument over the function field

Take the composition $F=f_{j-1}\circ\cdots\circ f_{j-h}$ ending at phase $j$, over $\mathbb F_q$. Its generic inverse tree over $t$ is a binary tree with the last row inverted first. Over $\overline{\mathbb F}_q(t)$ the splitting group is the full automorphism group of this height-$h$ tree.

Here are the details. For each depth $s$ use the outermost $s$ rows. The chain rule makes the finite branch values precisely the corresponding critical images of ages $1,\ldots,s$: over an algebraically closed field suffix equations can be solved, and $q$ is odd. At the newly introduced value of age $s$, only the innermost critical point can ramify; none of its later images is critical or the value would equal a younger critical image. There is only one double point there and all other roots are simple. Over the Laurent series field at that value the simple roots lift by formal inversion. The double point gives two roots interchanged by changing the sign of the square root of the local parameter (the remaining unit in the quadratic leading term has a formal square root). Hence the geometric group contains one transposition of sibling leaves fixing all others. It projects onto the previous splitting group because the previous roots are images of the leaves. Inductively that group is transitive on parents, so conjugating supplies every sibling flip, the whole kernel, starting at depth one. Since the arithmetic group also preserves this tree, it cannot be larger; the extension is geometric. It is tame since its degree $2^{2^h-1}$ is a power of 2.

If $p_h$ denotes the proportion of full tree automorphisms fixing some leaf, then $p_0=1$, $p_{h+1}=p_h-p_h^2/2$ by conditioning on the root flip and two independent subtrees. Thus $p_h\le2/(h+2)$ by reciprocals. Apply [Juul, The image size of iterated rational maps over finite fields, Theorem 2.1, p. 5](https://arxiv.org/pdf/1706.07458#page=5) with **one iterate of the whole composition**, degree $2^h$, not with $h$ iterates of a single row. The geometric, tame case bounds the projective image by
$$
 p_h\big(q+6\cdot 2^{2^h-1}2^h\sqrt q\big).
$$
The error inside parentheses is $o(q)$ because $2^h\le\log q/1024$. Even the affine image therefore has at most $(2\log 2+o(1))q/\log\log q$ elements. Every periodic point belongs to that image by going back around the cycle. Every phase sample after $\lceil h/8\rceil$ laps also belongs to it. The $\mu+d$ distinct samples before the first repeat thus cost at most that image size plus $\lceil h/8\rceil$. This proves (1). The method is related to [Heath-Brown's single-quadratic bound](https://arxiv.org/abs/1701.02707); a 256-degree lap is not a single quadratic, and the critical-separation step above is essential.

## 4. Joining actual prime and prime-power periods

For primes $q\le Q$ the periods are at most $B=CQ/\log\log Q$ by (1), increasing the constant for small primes. Their lcm divides that of the positive integers up to $B$, whose logarithm is $O(B)$. For example all prime powers between $m$ and $2m$ contribute their prime once to the ratio of the lcms, which divides the central binomial coefficient by the factorial valuation formula. Sum over dyadic bounds.

For powers $q^e\le Q$ with $e\ge2$, only $q\le\sqrt Q$ enter. Take just the highest power per such prime: a deterministic map on at most $Q$ states enters a cycle by time $Q$ of length at most $Q$, and any return projects to every lower power. Their additional total log cost is at most $\sqrt Q\log Q$. This proves (2) without any assumptions on derivative units. It concerns one orbit, not a product over all possible starts modulo each prime power.

## 5. Joint-period consequence on the first word

Use [R19-O §§2–4](../../round19/r19-O/report.md) on the ordinary 13-unit branch. In its disjoint bands $W<m\le T=\exp((\log W)^{10})$ the selected minimal joint periods are $W$-rough. Even restricting to **squarefree** such $m$ preserves that report's lower bound along its common subsequence, with a possibly smaller constant: in one band the entire discarded reciprocal sum is at most
$$
 (1+\log T)\sum_{n>W}n^{-2}=O((1+\log T)/W).
$$
These errors sum to a finite number as $W$ advances to $T$. For each retained $m$ and any realizing tuple of $r$ first-entry primes, the component periods $d_j>1$ divide $m$ and are $>W$, and $\operatorname{lcm}_j d_j=m$. The primes are different because the actual first-entry rows differ. By (1), $\log\log d_j\ge\log\log W=(\log\log T)/10$, so
$$
 \prod_{j=1}^r q_j\ \ge\ (c\log\log m)^r m .
$$
If two component periods share a factor, the right side gains another factor $W\ge\exp((\log m)^{1/10})$ by the product/lcm ratio. The conclusion applies to a subfamily whose distinct reciprocal mass is $\gg_r\log\log\log T$ at the R19 subsequence of endpoints. It is a cost per realizing tuple, not a claim of disjointness across tuples.

**Unclosed gap.** This caps joint periods for a bounded supply of exterior primes and prices large periods in prime size. R19, however, gives no upper cutoff on those primes. Large primes can still pay the price. Neither (1) nor (2) excludes a positive integer tail.
