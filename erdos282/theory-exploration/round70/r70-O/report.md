SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R70-O | The cost of all cofactor mass at a given height

Keep exactly the hypotheses and dominant primes of [R69](../../round69/r69-O/report.md), indexing from a fixed sufficiently late J so $P_i$ increases, $P_i>a_i+3$, $P_i>g_i$, and
$$ 1.8\log P_i<\log P_{i+1}<2.2\log P_i\qquad(i\ge J). $$
This follows from (1) there and the choice recurrence. Write $d_i=P_i u_i$, $H=\max_{0\le j\le i+1}a_j$, $h=(DH)^{1/3}$. Then
$$
 \boxed{\log u_i\ll\log(2H),\qquad
 -O(\log(2h))\le\sum_{j=J}^i\log(u_j/g_j)\le O(\log(2H)).} \tag{1}
$$
The sum is **signed**. It bounds the net inventory of the entire history, not the number of recycling events. There is no assumption that i is comparable to the current record H. In comparison with R69, a long delay below a record is allowed without increasing this bound.

## 1. No extra large slots

Let j be the first index at least J with $P_j>2h$. For large i it exists, $J<j<i$ and $\log P_j\le 2.2\log(2h)$ since $H=O(i+1)$ and tends to infinity. Each $P_k$ for $j\le k\le i$ occurs in $b_{i+1}$: it enters at its choice, and even losing its first copy costs $g\ge P_k^2>h^2$ during the intervening history. At this cut any two different prime bases $p,r>3$ with selected orders e,f and weights $L_p=(e+1)\log p/2,L_r=(f+1)\log r/2$ above $\log(2h)$ satisfy
$$
 3\min(L_p,L_r)\le\log p+\log r+K,\qquad K=\log(6D).
$$
Indeed in [R68 §1](../../round68/r68-O/report.md) the initial height term costs at most $DH=h^3$ and the left exponential exceeds $8h^3$. This argument uses eventual unboundedness **after** the cut, not persistence forever.

None of these carried primes has exponent two or more. For $k<i$ use the selected square $P_k^2$ and $P_{k+1}$: the left side is $4.5\log P_k$ and the right at most $3.2\log P_k+K$. At k=i the current exponent is one since $P_i$ divides $d_i$ just once and cannot divide $b_i$ by $g_i<P_i$.

Any further exact power of weight above $\log(2h)$ and base above 3 cannot fit between consecutive carried primes: two applications of $L_{\rm next}\ge2L_{\rm prev}-K$ require a log ratio at least $4-3K/\log P_k$. It cannot follow $P_i$ either: every individual power in the cut is at most the maximum of the initial denominator and the choices through i, of log $(1+o(1))\log P_i$. Before $P_j$ there is room for at most one such power since two would imply $\log P_j\ge4\log(2h)-3K$. This one costs at most $2\log P_j$. All remaining powers at bases above 3 have base at most $2h$ and size at most $(2h)^2$. In particular **each** extra power has log $O(\log(2H))$. This alone would only bound their combined log by $O(h\log(2h))$.

### A dynamic product bound

At any late cut of numerator A, for any finite nonempty list of selected powers at different bases $p>3$ in that denominator, let W be the largest selected weight. Then the product Q satisfies
$$
 \log Q\le \log A + 2W + O_D(1+\log(2+W)). \tag{*}
$$
Track the list, starting at height $y=A$. While at least two entries remain and the two smallest **bases** p,r have $3pr\le y$, wait for the first loss below a selected order anywhere on the remaining list. It must occur by unboundedness and shifted crossing, at input below $y+3pr\le2y$. Delete the entire entries whose selected orders are breached at this step, even if only partially. If their product is F the cancellation is divisible by F times the product of their distinct bases, hence at least $5F$. The new height satisfies $y'<4y/(5F)$. Restart at this height with the survivors. Thus the product of all deleted entries is at most A, with no factor exponential in the number of events. This is a whole-entry variant of the loss bookkeeping in [R38](../../round38/r38-O/report.md).

At exit with at least two entries, $y<3pr$ for **every** pair of remaining bases. The first future loss below either of their selected orders occurs at input below $6pr$, hence the same weight inequality with K holds for every pair here **without a lower weight cutoff**. The bounded weights $L\le K+1$ have total log mass $O_D(1)$ since both bases and exponents are bounded. Larger weights number $O_D(1+\log(2+W))$ by doubling after subtracting K. The log mass preceding the last such entry is at most its base log plus K times that count by R69 §2. Adding the last gives at most $2W$ plus the error claimed. Zero or one survivors satisfy the bound immediately. This proves (*).

Apply (*) to just the extra powers at the original cut (no carried primes, no 3); $W=O(\log(2H))$. Thus the log outside 3 of $b_{i+1}/\prod_{k=j}^i P_k$ is $O(\log(2H))$. For $d_i$ a common factor with $b_i$ divides $g_i$. In particular $d_i/g_i$ need not be integral, but $\gcd(b_i,d_i)$ can be removed at cost at most $\log g_i$. At every shared base any positive residual exponent from $d_i$ after this removal occurs in $b_{i+1}$. At a carried $P_k$ with $k<i$ the old order is at least one and the final order exactly one, so no such residual is possible. Hence
$$ \log(u_i/3^{v_3(u_i)})=O(\log(2H)). \tag{2} $$

## 2. The missing base and the budget

If $3^{v_3(d_i)}\le h^2$ we are done for $u_i$. Otherwise $3^{v_3(b_i)}\le g_i\le h^2$, so $3^{v_3(d_{i-1})}\le h^2$ too: an order above that could not have been lost with $g_{i-1}\le h^2$. By (2) at the previous cut, $\log u_{i-1}=O(\log(2H))$. At the present cut the two selected bases $P_{i-1},P_i$ give $P_i\ge P_{i-1}^2/(6D)$. The fresh recurrence $d_i< a_{i-1}d_{i-1}^2$ thus yields $u_i<6D H u_{i-1}^2$, proving the pointwise estimate. By the maximum valuation law the log 3-part of $b_{i+1}$ is now $O(\log(2H))$ as well, since the bound applies to every sufficiently late choice with its own running maximum.

Finally
$$
 \sum_{k=J}^i\log(u_k/g_k)
 =\log\left(b_{i+1}/\prod_{k=j}^i P_k\right)-\log b_J-\sum_{k=J}^{j-1}\log P_k .
$$
The first log is between 0 and $O(\log(2H))$, and the omitted prime logs sum to $O(\log(2h))$ by geometric growth. This proves (1). In particular on **any** cancellation-free subinterval through this horizon the sum of log cofactors is $O(\log(2H))$ by subtraction. This alone does not control a series of drops, and is not a contradiction to infinite survival.
