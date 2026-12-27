SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R42-X | Sign changes at actual returns

This uses [R41's early marker list](../../round41/r41-X/report.md), **not** the private state primes of [this round](report.md). Let $S_i$ denote the state after i subtractions, so a marker on $n_i$ tests $S_{i-1}$. Let h index the cut at $q^C$. For $x\ne0$ rational and odd prime p, let $\chi_p(x)$ be the quadratic sign of $x/p^{v_p(x)}$ modulo p. This is multiplicative and kills rational squares.

On the R41 good set each marker $p\equiv3\bmod4$ divides its root exactly once, never occurs again or earlier through the cut, and is outside q. Therefore
$$ \chi_p(S_j)=-1 \qquad (i\le j\le h). $$
Indeed $p^2S_j$ reduces to the negative of a unit square. Call a marker simple if the word terminates and **exactly two** later roots are divisible by p, at positions $u<v$ after h. Both have order one at p by [R40 §1](../../round40/r40-X/report.md). For a simple marker the sign stays negative through $S_{u-1}$, and is **positive** from $S_u$ through $S_{v-1}$, since only one p-divisible term remains in the exact finite sum. There is no sign assertion after $S_v$ and zero has no sign.

### Two deterministic bounds on a terminating continuation

Let t be the number of distinct u among all simple markers. Let b be the number of different early root positions i for which there are two simple markers p and s with the **same** u, both having v equal to the terminal position, and with opposite signs at $S_{i-1}$. Then:

* The rank of the positive late states starting at $S_h$ in $\mathbb Q_{>0}/\mathbb Q_{>0}^2$ is at least t. Take the ratios $S_u/S_h$ and one marker for each u ordered increasingly. Their signs form a triangular binary matrix: at its own marker the ratio has sign minus, and at any marker with a later first return the ratio has sign plus. No information after a second return is needed.
* All positive states together have rank at least $b+t$. For each of the b early positions use $\chi_p\chi_s$ from its specified pair. It is negative at $S_{i-1}$ and positive at **all** later positive states, because the two signs switch together and the second return is terminal. These certify b additional independent classes modulo the late span by testing the earliest selected position in any putative relation. This does not add t to the full early rank in [the main result](report.md).

### How many early positions have opposite signs before imposing the return pattern?

With probability tending to one, all but $o(L)$ positions of R41's early list have two markers of opposite signs at the preceding state, $L=\log\log q$. This does not say that their first-return positions coincide. To see it, R41 §§2–3 give a total absolute deviation of at most $L^{7/4}$ with probability tending to one for the all-classes rule. The target count at list position j is $(j-1)\log(3/2)/2+O(1)$. Ignore $j<L^{9/10}$; there can be at most $O(L^{7/4-9/10})$ further positions with fewer than $L^{9/10}/10$ markers.

For the rest fix a prefix through the current n. Count only prefixes whose markers have not appeared earlier; the repeats can be discarded globally by R41, and this prefix condition does **not** condition on their future behavior. The product M of these primes divides n and is prime to q and all earlier roots. As the numerator a runs through residues modulo M, $S_{i-1}=a/q-C_{i-1}$ is componentwise uniform modulo each p. Counting zero residues as failures, the fraction failing to have both a nonzero square and a nonsquare among the components is at most $2(2/3)^{\omega(M)}$. The inclusion-exclusion endpoint error for reduced inputs is at most $O(M2^{\omega(q)})$ per prefix. Since $n\le q^{1/20}$ and the total number of such prefixes is $O(q^{3/20})$ by R40, the summed error is negligible compared to $\varphi(q)$. The sum of the real prefix interval lengths is $O(L)$ by the number of list positions per start. Only now impose the future nonrepetition conclusion.

Thus, for example, if every marker returns simply on a single common pair ending at the last root, nearly all early positions give pivots **against the entire future**, not just against the states through the cut. This still supplies no upper bound on the rank of a general terminal trajectory. It is not a proof that the common pair is impossible.

[Grid test](signs.py) · [late sign tests](../r42-redteam/late.py)
