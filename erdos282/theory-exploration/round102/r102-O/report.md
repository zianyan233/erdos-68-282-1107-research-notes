SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R102-O | Sparse concentration of derivative orders on large-height prefixes

Use the **original odd greedy iteration**, with a fixed fresh head A and unrestricted fees. Let S be any fixed finite set of primes containing two. For a prefix of n positive rows put
$$
 h_i=\log x_i,\quad H=\sum_{i<n}h_i,\quad
 E=\sum_{i<n}\log x_i^{(S)},\quad
 w_{p,i}=v_p(2b_i+r_i)\log p,\quad c_{p,i}=v_p(x_i)\log p .
$$
Here $x_i>1$ is the reduced head, $b_i$ the reduced denominator, $r_i=g_i x_{i+1}$ the raw gap, $g_i$ the fee, and $x^{(S)}$ means the part **outside** S. Logs are natural. Work on prefixes with
$$
                             n=o(H),\qquad E=o(H).                          \tag{1}
$$
The prefix condition is meant along any sequence of prefixes, even from different inputs. For infinite paths, conclusions under (1) can be restricted to **any subsequence** of cut lengths satisfying it. A finite number of allowed head primes and $x_i\to\infty$ suffice for (1), but sparse low returns, severe decreases and changing support outside S are allowed. No prime is required to occur with bounded gaps.

## Results

* **Every path, including each ordinary integer.** For any fixed $p\in S$ and $C>0$,
$$
                 \boxed{\displaystyle\sum_{i<n}\min(w_{p,i},C h_i)=o(H).}   \tag{2}
$$
More precisely for any fixed $\epsilon>0$, the rows with $w_{p,i}\ge\epsilon h_i$ have total head log weight $o(H)$. A same-place separation with a later large head order also holds (§2).
* **Thin-set alternative.** At each $p\in S$ there is an initial-coordinate set of p-adic Hausdorff dimension zero, depending only on A,S,p. Outside it, for **all** paths from that coordinate, along (1),
$$
                         \sum_{i<n} w_{p,i}\ \ge\
                              \sum_{i<n}c_{p,i}-o(H).                       \tag{3}
$$
Thus outside the finite union of these coordinate exceptions, for every fixed $C>0$,
$$
      \boxed{\displaystyle
            \sum_{p\in S}\ \sum_{i<n:\ w_{p,i}>C h_i} w_{p,i}
                                   \ge(1-o(1)) H.}                         \tag{4}
$$
In particular for **every** $r>1$ the weighted r-th moment
$$
                  H^{-1}\sum_{p\in S}\sum_{i<n} h_i(w_{p,i}/h_i)^r           \tag{5}
$$
tends to infinity. The spike mass in (4) is required even though its supporting rows have weight $o(H)$ by (2).
* **Ordinary interval bound.** Consider a family of ordinary surviving starts with (1) uniform for all sufficiently long prefixes. If for some fixed $r>1$ the moment (5) is uniformly bounded, then every interval of B consecutive integers contains at most $B^{o(1)}$ such starts as $B\to\infty$, uniformly in its location. The same holds if the left side of (4) is at most $(1-\delta)H$ for a fixed C and fixed $\delta>0$ uniformly for all sufficiently large n. In particular a pointwise bound $w_{p,i}\ll h_i$ for all $p\in S$ suffices.

The first assertion uses the fixed-dimensional p-adic Subspace Theorem as in [R90-O](../../round90/r90-O/report.md). The proof of (3) itself is elementary and uses the initial-coordinate method of [R101-O](../../round101/r101-O/report.md) with a different target. No assertion identifies an individual integer as outside the exceptional sets.

## 1. Normal windows cost no mass

For the exact rows
$$
 b_i(b_i+r_i)=x_i g_i b_{i+1},\quad (x_i,r_i)=1,\quad
 g_i=\gcd(r_i,b_i^2),\quad b_i+r_i=0\bmod x_i,\quad 0<r_i<2x_i,               \tag{6}
$$
we also allow profinite denominators, imposing the same divisibilities, oddness, reducedness and exact local valuations. A zero derivative is assigned infinite valuation. The first inequality of (1) and
$$
 \sum_{i<n}\log g_i\le n\log 2+\log A,\qquad
 \sum_{i<n}(h_i-h_{i+1})_+\le n\log 2+\log A                               \tag{7}
$$
make both totals $o(H)$. The second bound uses telescoping and $h_{i+1}-h_i<\log 2$. Also $\max_{i\le n} h_i\le n\log 2+\log A=o(H)$.

Fix a positive integer L. Any sets of indices of total weight at least $\rho H$ for fixed $\rho>0$ on infinitely many prefixes contain, after passing to a subsequence, indices i with $i+L<n$ and
$$
 h_i\to\infty,\quad h_{i+j}=h_i+o(h_i),\quad
        \log x_{i+j}^{(S)}+\log g_{i+j}=o(h_i)\quad(0\le j\le L).          \tag{8}
$$
Indeed discard the last L positions. The sum of the listed contaminations and downward jumps on all length-$L+1$ windows is $o(H)$ by bounded overlap. Their sum divided by $h_i$, plus $1/h_i$, therefore has weighted mean tending to zero on the index sets in question. Choose an index attaining at most that mean and use the upper jump bound. This proves (8) without imposing uniform smallness of fees or jumps at all positions.

## 2. From one exceptional center to the next

Fix $p\in S$, $\epsilon>0$ and a positive lag l. The starts i with $i+l<n$ satisfying
$$
            w_{p,i}\ge\epsilon h_i,\qquad
            \max(w_{p,i+l},c_{p,i+l})\ge\epsilon h_{i+l}                    \tag{9}
$$
have total head log weight $o(H)$. Otherwise take windows (8) with $L=l+1$ from that set.

On those windows $v_p(r_i)=o(h_i)$. For odd p, writing $W=v_p(2b_i+r_i)$, the exact gcd in (6) gives
$$
       v_p(b_i)\ge\min(W,v_p(r_i)),\qquad
       v_p(g_i)\ge\min(W,v_p(r_i)).
$$
Use (8) and $W\log p\ge\epsilon h_i$. At two, oddness of $b_i$ gives $v_2(r_i)=1$ as soon as $W\ge2$.

Put $k=i+l$ and start the critical-center comparison with
$$
                      U=-r_i^2,\qquad V=4x_i g_i
$$
at $i+1$, advancing up to k by $(U,V)\gets(U(U+r_j V),x_j g_j V^2)$ at intermediate rows j. As in R101-O §2,
$$
 v_p(V b_k-U)\ge 2v_p(2b_i+r_i).
$$
Therefore one of the two integers
$$
                        2U+r_k V,\qquad U+r_k V                             \tag{10}
$$
has p-order $\gg h_i$, according as (9) uses the derivative or the head order at k. Use $b_k+r_k=0\bmod x_k$ for the latter.

Here is the precise classical input, the small-sum lemma of [R90-O §1](../../round90/r90-O/report.md), deduced there by fixed-dimensional induction from the p-adic Subspace Theorem (Schlickewei; [Bilu, Astérisque 317, Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5)). For a fixed number of nonzero integral summands of log size $O(h)$ and outside-S log part $o(h)$, if a distinguished summand has p-order $o(h)$ and belongs to no zero subsum, then the order of the sum is $o(h)$. Only fixed primes and fixed lag are used; this report invokes the proof in R90-O, not a new or moving-target theorem.

Expand the chosen expression of (10), without cancellations. The unique extreme term is $d(-r_i^2)^{2^{l-1}}$ for $d=2$ or 1, of p-order $o(h_i)$. Every other term contains $x_i$. Since $x_i>2$ for large indices and $(r_i,x_i)=1$, **no subsum containing the extreme term can vanish**. All terms have log size $O_l(h_i)$ and outside-S log part $o(h_i)$ by (8), using its extra position to control $r_k=g_k x_{k+1}$. The small-sum lemma contradicts the lower bound from (10). This proves (9)'s scarcity.

For fixed L, discard from the high-derivative starts those followed in the next L rows by another one, at total cost $o(H)$ by the finitely many lags above. The remaining starts are more than L apart. Charge each to the L positions ending there; each such position has height at least $h_i-L\log 2$. Their intervals are disjoint. Dropping initial boundary positions and using (1) gives total high-derivative weight at most $H/L+o(H)$. Take L arbitrarily large. Finally split the sum in (2) at $w_{p,i}=\epsilon h_i$ and then send $\epsilon$ to zero. This proves (2), including for ordinary integers.


## 3. Positive digit demand and subexponential word count

For a fixed prime p define
$$
                  J_{p,n}=\sum_{i<n}\big(v_p(x_i g_i)\log p-w_{p,i}\big).
$$
We show that, outside a single p-adic set of Hausdorff dimension zero, $(J_{p,n})_+=o(H)$ on every family of valid prefixes from that coordinate satisfying (1). This is stronger than (3).

Fix the labels through row $n-1$ and let F be the composition of their maps (6), of degree $2^n$. If $J_{p,n}>0$, no derivative factor is zero. By the chain rule $v_p(F'(b_0))\log p=-J_{p,n}$. The output $F(b_0)=b_n$ is integral at p. Thus there exists a root $\alpha$ of F with
$$
                        v_p(b_0-\alpha)\log p\ge J_{p,n}.                 \tag{11}
$$
If the output is zero take $\alpha=b_0$; otherwise apply $F'/F=\sum_\alpha 1/(Y-\alpha)$ at $b_0$ exactly as in R101-O. This uses the **output denominator itself**, not a future critical-row test. In particular at threshold $J_{p,n}\ge\delta H$ there are at most $2^n$ initial residue classes, each of modulus at least $\exp(\delta H)$.

To count all labels, put $M=\lfloor H\rfloor$ and impose $n\le\theta(M+1)$, $E\le\theta(M+1)$, with $0<\theta<1$. For any given n:
* The outside-S parts of the n input heads have product at most $\exp(\theta(M+1))$. The number of lists is at most $\exp(2\theta(M+1))\zeta(2)^n$, by summing the square of this bound divided by the square of each product.
* The powers in S form an array of $|S|n$ entries of total exponent at most $(M+1)/\log2$. The count is bounded by
$$
                        \binom{\lfloor(M+1)/\log2\rfloor+|S|n}{|S|n}.
$$
* The n fees have product at most $2^n A$ by (7), so there are at most $A^2 4^n\zeta(2)^n$ lists. The final head has at most $2^n A$ possibilities. All raw gaps are now fixed.

Including the possible n and the $2^n$ root factor in (11), the logarithm of this count is at most
$$
             O_{A,S}\big(\theta\log(2/\theta)(M+1)+\log(M+2)\big),          \tag{12}
$$
using $\binom{u}{v}\le(eu/v)^v$ for $1\le v\le u$. No fixed head bound or pointwise stripping bound is needed.

For fixed $\delta,s>0$ take $\theta$ sufficiently small so that (12) is below $s\delta M/2$ for large M. The sum over M of the s-powers of the p-adic diameters in these covers is finite. If $J_{p,n}\ge\delta H$ occurs on arbitrarily long prefixes satisfying (1), the coordinate belongs to this limsup cover. Take arbitrarily small s, and then the union over $\delta=1/k$, $k\ge1$. This proves the dimension claim and hence (3). The simultaneous quantifier over label lists follows from using every list in (12).

Sum (3) over S, noting $\sum_{p\in S}\sum_i c_{p,i}=H-E$, and discard at most the totals of (2) to obtain (4). For every $r>1$ the moment (5) is bounded below by $C^{r-1}(1-o(1))$ from (4). Since C is arbitrary, this proves divergence. In particular if product Haar measure is used for profinite inputs, these consequences hold almost surely, since the coordinate projections of the exceptional cylinders have Haar measure zero.

## 4. Uniform counts on ordinary integer intervals

Suppose the family obeys uniform versions of (1) and the spike bound in the third result. The uniform bounded-moment case implies this bound for some C by $w\mathbf 1_{w>C h}\le C^{1-r} h (w/h)^r$. The estimate (2) holds uniformly: a failure on any sequence of prefixes would contradict §2. Therefore for all sufficiently long prefixes the total derivative sum over S is bounded above by $(1-\delta/2)H$. After increasing the threshold, this and $E=o(H)$ give
$$
                            \max_{p\in S}J_{p,n}\ge\eta H,\qquad
                                  \eta=\delta/(4|S|).
$$

For each path take the shortest prefix with $H\ge\eta^{-1}\log B$. This length tends to infinity uniformly as B grows, since $h_i\le\log A+i\log2$. At this stopping position $h_{n-1}=O_A(n)=o(H)$ uniformly, so $H=(1+o(1))\eta^{-1}\log B$. Use (12) for all resulting M, at a $\theta=o(1)$ allowed by the uniform envelopes. The possible choices of prime p cost a fixed finite factor. Every class in (11) now contains at most one ordinary input from the interval. The resulting count is $\exp(o(\log B))=B^{o(1)}$.

**A useful distinction.** The thin-set alternative requires only the subsequence condition. A uniform interval count was proved under uniform eventual conditions, not by transferring the ordinary integers from the Haar statement. The argument permits arbitrary non-square fees and does not assume that a particular p dominates at all times. It does not control paths whose large-height mass is carried mostly by changing primes, nor does it eliminate very large derivative spikes or excluded individual inputs.


## 5. Verification

Run **python3 -B check.py**. Direct integer digit and gcd replay supplied 60,752 rows with 23,949 sampled derivative-prime orders at least two. The two displacement divisibilities and the extreme-term identities were tested on 90,180 row pairs. The output-budget cover was compared against 34,981 observed word/prime/depth buckets, with maximum occupied classes $1,2,4,6,5,5$ for lengths 1 to 6. A separate recursion checked the exponent-array formula in 2,006 cases. These are finite diagnostics; they do not certify the analytic input used in §2.
