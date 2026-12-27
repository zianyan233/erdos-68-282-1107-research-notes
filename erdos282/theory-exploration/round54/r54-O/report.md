SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R54-O | A thin exceptional set of prime pairs just above the first-loss threshold

This concerns actual odd greedy orbits, not the two-variable toy iteration. Write $L=\log X$. Fix
$$ 0<\rho<1/5,\qquad 0\le \kappa<\rho/2,\qquad C>0. $$
Among prime pairs
$$ X\le P<2X,\qquad Q=2P+\delta,\quad 0<\delta\le C\sqrt X L^\kappa, $$
the **union over all orbits and starting times** of pairs with $a_n<P,\ PQ\mid b_n$ on a fresh reduced suffix with unbounded numerators and subsequent rises at most three has size
$$
 \boxed{ O\big(X\exp(-c L^\rho\log L)\big) . }                           \tag{1}
$$
In particular, outside this many smaller primes, **no** such companion occurs. This does not exclude a sequence supported entirely on the exceptional pairs. In contrast to the [R53 individual gap](../../round53/r53-O/report.md), this uses many forced changes jointly, and includes both signs of the CRT displacement.

**Finite version without the rise cap.** Require the short CRT obstruction $z=\min(Z,3PQ-2-2Z)$ below to exceed $2P^2$ and take any segment from below P reaching $2P^2$ with P,Q persistent. Outside the same size exceptional set, rises bigger than three must cross levels in at least half of the disjoint intervals constructed in §2. Thus $\sum(\Delta a-3)_+\gg L^\rho$. This only concerns segments already satisfying the short-obstruction restriction; no independence of primes from the path is presumed.

## 1. Two short integer parameters

In the capped version [G8, §4](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/R2_GROWTH.md) and [R53 §1](../../round53/r53-O/report.md) give $z>2P^2$ and persistence up to the required crossing. Write $M=PQ$. Of the two reflected integers in $[0,3M)$ congruent to 1 modulo 3 with P and Q dividing the integer and its successor in either order, let Z be the lesser. Set $e=1$ if P divides Z and 0 otherwise. Put $y=Z-M$. The short test gives
$$
 -P\delta<y,\quad 2(y+1)<P\delta,\quad y+e=Qv,\quad
 \delta v=mP+2e-1 .
$$
Here v and m are integers, both nonzero. Indeed $P\mid\delta v+1-2e$; $m=0$ would require $\delta=1, |v|=1$, incompatible with the interval. Consequently
$$ |m|\ll L^{2\kappa},\qquad \sqrt X L^{-\kappa}\ll |v|\ll\sqrt X L^\kappa .$$
For fixed e,m it suffices to count integer points $(\delta,v)$ in the enclosing rectangle, since $P=(\delta v+1-2e)/m$ determines the pair. We may forget primality and even integrality of this quotient in the upper-bound sieve.

## 2. A family of forced changes

Put $D=\lfloor L^\rho\rfloor$. Take all d in $[D,2D]$ of the indicated class and set
$$
\begin{array}{c|c|c}
 &d\bmod 3&T_d\\ \hline
v>0&2&M-d(y+1)\\
v<0&1&M+dy
\end{array}
$$
Both $T_d$ and $T_d+d$ are forbidden numerator values since each is a multiple of one of P,Q. The lower one is congruent to d modulo 3. The intervals $[T_d,T_d+d+3]$ are disjoint and lie strictly between P and $2P^2$: their displacement below M is $\gg D X^{3/2} L^{-\kappa}$, greater than $M-2P^2=P\delta$ for large X, and $o(M)$. Their separations are $\gg X^{3/2}L^{-\kappa}$. Write J for their number, $J\sim D/3$.

Suppose no exceptional rise crosses any level of one such interval (input excluded, output included). Use the last crossing of $T_d$ before or at the first crossing of $T_d+d$, starting from the specified low input. The crossing steps are both +3: the forbidden level cannot be landed on, and one of the two ways to jump over it would join multiples of 3, against adjacent coprimality. For lower endpoint 1 modulo 3 the entry lands in lane 2 and exit starts in lane 1; for lower endpoint 2 these lanes are reversed. Thus the intervening word cannot consist only of rises by three. Between the crossings it stays strictly between the forbidden endpoints. All changes here have cancellation one by $g a_{\rm out}<2a_{\rm in}$ and oddness of g; positive rises are odd by the [fresh laws](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT.md).

Take the first departure from +3. At its center $T_d+j,\ 1\le j<d$, its signed jump V is either 1 or negative with $|V|\le d$. From [R42 §1](../../round42/r42-O/report.md),
$$ 3 d_{\rm prev}^2\equiv V\bmod(T_d+j). $$
So no prime at which $3V$ is a nonsquare can divide this center, and $3V$ is not an integer square. There are $O(D^2)$ choices of $(j,V)$ per unpaid interval, regardless of the number of steps or returns.

## 3. A sieve in the two parameters, not the original height

For a selected center write it as
$$ Q(P+k v)+c,\quad
 (k,c)=\begin{cases}(-d,j-d(1-e)) & v>0,\\ (d,j-de)&v<0.\end{cases} $$
Thus $k,c,c+k(2e-1)$ are nonzero. At a sufficiently large prime p, away from $\delta=0$, the change $(\delta,v)\leftrightarrow(P,Q)$ is bijective by $\delta=Q-2P,\ v=(mP+2e-1)/\delta$. The center vanishes just on
$$
 P Q^2+(-2P^2+kmP+c+k(2e-1))Q-2cP=0 .                                \tag{2}
$$
This curve contains $p+O(\sqrt p)$ residue pairs uniformly for $p$ above a fixed power of L. Indeed at $P\ne0$ the count over Q is one plus the quadratic character of
$$ B(P)^2+8cP^2,\qquad B(P)=-2P^2+kmP+c+k(2e-1). $$
This is not a constant times a square even over the algebraic closure: the two quadratics $B\pm\sqrt{-8c}P$ are coprime by the nonzero constant, and cannot both have zero discriminant since $km\ne0$. Apply the [multiplicative Weil bound, Kopparty Theorem 4](https://www.math.toronto.edu/swastik/courses/rutgers/finitefields-F13/polycharsum.pdf#page=5) of degree at most four. The fiber $P=0$ and the deleted line $Q=2P$ affect only $O(1)$ points by substitution. Two selected curves for different d intersect in only $O(1)$ points: subtract to obtain a linear equation in Q with coefficient affine in P, its leading coefficient in P nonzero. Unless the coefficient vanishes, substitution gives a nonzero polynomial of bounded degree in P since (2) has no rational-function root by that same discriminant. A vanishing coefficient gives at most two solutions as no whole fiber is present. Thus r active tests forbid $rp+O(r\sqrt p+r^2)$ pairs modulo p.

## 4. Accumulating the savings

Choose $\tau>0$ with $1-\rho-\tau>4\rho$. Fix $b=\lceil J/2\rceil$ unpaid intervals and their tests. Use even $K$ just above $1000 b\log L$ and primes
$$ \exp(L^\tau)<p\le X^{1/(10K)} . $$
For each of the b tests the reciprocal mass of primes at which $3V$ is nonsquare is $((1-\rho-\tau)/2+o(1))\log L$, uniformly by the [R27 §1 Siegel–Walfisz argument](../../round27/r27-O/report.md): the conductor is at most a fixed power of L, and $\log(10K)=(\rho+o(1))\log L$. No independence between characters is used. If $\nu_p$ counts forbidden pairs, §3 gives
$$ S=\sum \nu_p/p^2=((1-\rho-\tau)/2+o(1))b\log L .$$
Indeed the errors summed from the lower endpoint are negligible even for $b=O(D)$.

Use upper inclusion-exclusion through degree K on the rectangle. Counting a residue pair modulo $r$ costs the area divided by $r^2$ plus $O(\sqrt X L^\kappa/r+1)$, where side lengths can be taken to count integers. By CRT, each squarefree product r of at most K sieve primes forbids jointly at most $(C_1 b)^K r$ pairs, and $r\le X^{1/10}$. Thus summing all errors costs $X^{.6+o(1)}$ since $(C_1 b)^K=X^{o(1)}$. The main proportion is at most $\exp(-S)+\sum_{j>K} S^j/j!\le 2\exp(-S)$ by the size of K. The number of selections is bounded by $2^J(C_2D^2)^b=\exp((2\rho+o(1))b\log L)$. This leaves strictly positive saving in the exponent. The $O(L^{2\kappa})$ choices of m and the polylogarithmic area factor are absorbed, proving (1). If fewer than b intervals are unpaid, at least half are paid, and disjointness implies at least that many distinct integer levels crossed by rises greater than three. Each such rise v crosses at most $3(v-3)$ levels. This proves the finite version.

[Independent checks](../r54-redteam/report.md) · [Additional local test](switch.md)
