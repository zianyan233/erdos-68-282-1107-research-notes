SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R21-X | A cubic congruence from the recent roots alone

This is about the original rational square-greedy orbit. We use the notation and internal paper result of [R20-X](../../round20/r20-X/report.md). The arithmetic below through §3 uses neither bounded rank nor subpower numerators. It does not rely on any independence model for the roots.

## 1. Finite reconstruction lemma

At a strict step write $R_i=a_i/b_i$ in lowest terms, $n=n_i=\lceil R_i^{-1/2}\rceil$, and set
$$
 H=(a_i n^2-b_i)/\gcd(b_i,n^2),\qquad k=\gcd(H,n^2).
$$
For any $t\ge1$ with available history let
$$
 R_i=R_{i-t}-A/B,\qquad A/B=\sum_{j=i-t}^{i-1}1/n_j^2
$$
in lowest terms. Use any set $S$ containing 2. Superscript $(S)$ deletes those prime factors. **There are divisors $K\mid k^{(S)}$, $D^2\mid B$ with**
$$
 K\ge k^{(S)}/b_{i-t},\quad K\mid D^2,\quad \operatorname{rad}(D)=\operatorname{rad}(K),\qquad
 n=Dz,\quad A z^2\equiv -B/D^2\pmod K,\quad (z,D)=1. \tag{1}
$$
The possible $n$ for a specified $D,K$ lie in at most $2^{\omega(K)}$ classes modulo $DK\ge K^{3/2}$. Crucially the right side and the list of potential $D,K$ are computable **without the seed or the old denominator**: enumerate divisors of $B$ satisfying the stated constraints. The old denominator is needed only in the lower bound on size. $K=D=1$ is allowed if too much information was lost.

Proof. For each $p^f\parallel k^{(S)}$ put $e=v_p(n)$, $b=v_p(b_{i-t})$. By the reduced update the input order is $v_p(b_i)=2e$, $f\le2e$, and $v_p(R_{i+1})\ge f-2e$. Retain $g=\max(0,\min(f,2e-b))$ levels. The loss $f-g$ is at most $b$. When $g>0$, the sum $A/B$ has denominator order exactly $2e$ because the old state has order strictly greater than $-2e$. Also
$$
 v_p(A/B+1/n^2)=v_p(R_{i-t}-R_{i+1})\ge g-2e .
$$
Take $D$ to contain $p^e$ and $K$ to contain $p^g$ for these primes only. Multiply by $(B/D^2)D^2 z^2$ locally to obtain (1). Both coefficients are units. At an odd prime the unit square roots, if any, number two modulo every positive power: at precision one use the quadratic degree and at each next digit the linear coefficient $2z$ is a unit. Combine by CRT and multiply by $D$.

## 2. Candidate counts and the rank-free tradeoff

Fix the preceding $t$ roots, all at most $2N$. Then $B\le(2N)^{2t}$. For $n\in[N,2N)$ with $k^{(S)}/b_{i-t}\ge N^\alpha$, (1) gives at most
$$
 N^{o(1)}(1+N^{1-3\alpha/2}) \tag{2}
$$
possibilities, uniformly for fixed $t,\alpha>0$, even taking the union over all compatible older rational states. Indeed there are at most $\tau(B)^2$ divisor pairs and $2^{\omega(K)}\le\tau(B)$. For any $\delta>0$, $\tau(B)\ll_\delta B^\delta$ follows by using $j+1\le p^{\delta j}$ at all large primes and taking the bounded supremum of $(j+1)p^{-\delta j}$ at the remaining finitely many. Each residue class contributes at most $1+N/(DK)$.

This does not count seeds: given the actual incoming remainder the root is already unique. The point is a prediction from a **bounded list of previous roots alone**, including higher prior orders which may since have cancelled. A large next numerator need not yield this saving: $H=a_{i+1}k$, so only the quotient $H^{(S)}/a_{i+1}^{(S)}$ buys the precision in (1).

## 3. A pair or an actual triple

There is a sharper structural statement when $k^{(S)}=J^2$. For each $p^d\parallel J$, use $e,b$ as above, let $r_1\ge r_2$ be the two largest previous root orders in the $t$-window (pad with zeros), and put $c=\lceil b/2\rceil$. The following allocations, in units of exponents, satisfy
$$
 d\le c+u+v,\qquad
 v=\min(d,r_2),\qquad
 u=\begin{cases}\min(d,e-\max(c,r_2))&r_1=e>\max(c,r_2),\\0&\text{otherwise.}\end{cases} \tag{3}
$$
Indeed if $e\le c$ the old state can pay everything. Otherwise $r_1\ge e$ is necessary; if $r_1>e$ it must be repeated, for a unique higher order cannot cancel. At $r_1=e$ the inequality follows directly.

Each positive $v$ is supported on **two different earlier roots** both divisible by $p^v$, as well as $n$. Each positive $u$ has a unique earlier maximum $m=n_j$; isolating $1/m^2$ and $1/n^2$ gives
$$
 (n/p^e)^2+(m/p^e)^2\equiv0\bmod p^{2u}
$$
since all other contributions, including the old state and the final remainder, have order at least $2u-2e$. Thus $p\equiv1\bmod4$ (a unit of order four modulo $p$). For $p\equiv3\bmod4$ the triple alternative pays all levels not charged to the old denominator, **including when a higher earlier order intervened**.

Group positive $u$ by the responsible earlier index and $v$ by the two earlier indices (choose ties consistently). The product of the resulting prime powers across the $t+\binom t2$ bins is at least $J/b_{i-t}$ since $\prod p^c\le b_{i-t}$. Two bins can use the same prime; no claim of disjoint prime supports is made. For a pair bin of product $U$ let $E$ be the product of the full $p^e$ in it. Then $U\mid E$, $E\mid(m,n)$, and
$$ (n/E)^2+(m/E)^2\equiv0\bmod U^2. $$
So even a single previous root predicts at most $2^{\omega(U)}$ classes modulo $EU^2\ge U^3$ for that bin. A triple bin instead gives a common divisor of three different roots.

## 4. Consequence on the small-numerator branch

Let $\epsilon=10^{-20}$ and $t=160$. On an infinite trajectory $b_{i-t}\le n_i^{\epsilon/8}$ eventually, since $4.01(1.49)^{-160}<\epsilon/8$ by [R19-X (2)](../../round19/r19-X/report.md). If the remainder classes have bounded total rank and $a_i=n_i^{o(1)}$, enlarge any fixed $S$ by 2 and the prime support of a fixed class basis. The outside valuations of $k$ are even by the lcm update and coprimality. R20-X gives, in every sufficiently late eleven-state block, an index with $k^{(S)}>n_i^{\epsilon/2}$. At this index:

* $K> n_i^{3\epsilon/8}$; the recent-root sieve (2) retains at most $N^{1-9\epsilon/16+o(1)}$ candidate roots at scale $N$.
* $J/b_{i-t}>n_i^{\epsilon/8}$, so a pair or triple bin exceeds $n_i^{\epsilon/103040}$, since $8(160+\binom{160}2)=103040$.

For arbitrary rank, on a late window where the limsup condition of R20-X holds globally (strictly below $4/9$), at least $\lfloor W/11\rfloor-C^{1+|S|}D_W^2$ states either have $a_{i+1}^{(S)}>n_i^{\epsilon/2}$ or obey (1) with $K>n_i^{3\epsilon/8}$; $D_W$ counts the window's distinct classes. This is (B) of R20-X and the exact product formula, with $2\in S$. The bound can be vacuous for growing rank.

**Not closed.** The saving in (2) does not exclude the one root picked by the actual rational seed. No contradiction follows from multiplying candidate counts for overlapping windows. The triple and the large-numerator alternatives remain viable.
