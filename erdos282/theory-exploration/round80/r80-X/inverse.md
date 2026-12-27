SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R80-X | A matching argument for any fixed prefix to the exact 3/2 row

This is the [candidate](candidate.md) branch. It is independent of [the main theorem](report.md). Use $b(R)=\max\{t:t^2\mid\operatorname{den}(R)\}$, including $b(0)=1$. All prefixes here are ordinary distinct-root square greedy choices in the original windows; there is no squarefree condition.

For fixed $k\ge3$, across all reduced starting denominators $q\le Q$ the number of inputs reaching the exact [R77](../../round77/r77-X/report.md) terminal row after k preceding ordinary choices is
$$
 \boxed{O_{k,\epsilon}\left(Q^{\,2-(23/17)(2/3)^{k-2}+\epsilon}\right).} \tag{1}
$$
For $k=3,4,5$ the powers are $56/51,214/153,734/459$. The length-dependent saving is not uniform; it is a count of fractions and no sublinear count of denominators follows. The inverse compression and thin-grid estimate below have separate applications.

## 1. A general compression

At a step $R_-\mapsto R=R_--n^{-2}$ let $a=b(R_-), b=b(R)$ and $d=n/\gcd(n,b)$. Then
$$ b d^2\mid n a.$$
At a prime where the orders of n and b differ, the order of a is exactly their maximum, by comparing the denominator orders in $R+n^{-2}$; equality of the orders only requires nonnegativity of the order of a.

For k steps with roots $n_i\asymp H_i$ from a starting square-part root $t\asymp T$, put $P_i=\prod_{j\le i}H_j$, $P=P_k$, $P_0=1$. If a family of right endpoints satisfies $\#\{R:b(R)\le X\}\ll_\epsilon X^{\beta+\epsilon}$ with $\beta\ge1/2$, the number S in this box satisfies
$$ S\ll_{k,\epsilon} Q^\epsilon (TP)^\beta. \tag{2}$$
Indeed the product D of the d's gives $b(R)D^2\ll_k TP$ by telescoping. For D in a dyadic range V there are $O_{k,\epsilon}(V Q^\epsilon)$ lists of d's by the divisor bound. Given a right endpoint and the list, each backward root is d times a divisor of the known right square-part root. All sizes are polynomial in Q for fixed k since every successive positive pre-root remainder has denominator at most q times the square of the previous root product. Summing the ranges uses $V^{1-2\beta}\le1$; epsilon losses here and below can be made arbitrarily small.

## 2. Recovering a whole matching

For the R77 row write $R=a/(b^2 c)$ reduced, c squarefree. We use the data of [R78 §2](../../round78/r78-X/report.md): fixing $p>r\ge1$, $d_0\mid p^2+2r^2$ and $e_0\mid16$, a,c and $b_0$ are fixed independently of the free scale $\lambda$,
$$
 4b=\lambda b_0,\qquad b\gg\lambda r^5 p^3,\qquad \lambda\ll p^2/r^9.
$$
Thus (2) with $\beta=3/5$ follows also from [R79](../../round79/r79-X/report.md). We improve it for k at least three to
$$
 S\ll_{k,\epsilon}Q^\epsilon (TP)^{7/15}(T P_{k-3})^{1/3}. \tag{3}
$$

Write $L=\operatorname{lcm}(b,n_1,\ldots,n_k)=bh$, $E_i=L/n_i$, and
$$
 C=a h^2+c\sum E_i^2,\qquad a_{\rm in}/q=C/(cL^2).
$$
That is, the input is $C/(cL^2)$; the letter a throughout the formulas is the **tail** numerator. We have $t\mid L$ and, at a prime with $\ell=v_p(L)>x=v_p(t)$,
$$ v_p(C)\ge 2(\ell-x)+v_p(c)-1\ge\ell-x+v_p(c). \tag{4}$$
Here p denotes any prime in valuation arguments, not necessarily the row parameter.

At each level $1\le j\le\ell$ mark the slots among $t,n_1,\dots,n_k$ divisible by $p^j$. At $j\le v_p(b)$ at least one slot is marked since $b\mid\operatorname{lcm}(t,n_1,\dots,n_k)$ by subtraction. At $j>v_p(b)$ at least two are marked: if there is only one, a unique denominator of maximal order among the input and the subtracted inverse squares would survive into R. Thus
$$ A=\frac{t\prod n_i}{b h^2}\in\mathbb N, $$
and its p-order counts the surplus beyond these minimum numbers of marks.

Use just the last three root slots, called 1,2,3 locally. On the first $\min(v_p(\lambda),v_p(b))$ levels, keep those where the only mark is root i among these three, and form $\alpha_i$ from one factor of p for each such level. On the levels above $v_p(b)$ keep those where the only marks are two such roots i,j, forming $\gamma_{ij}$ similarly. All discarded levels in these two sets cost a factor of t, of the earlier root product or of A, and the excess of $\lambda$ over the levels available in b costs at most 4. Thus
$$ \lambda h\ \mid\ 4 t\left(\prod_{i\le k-3}n_i\right) A \left(\prod_i\alpha_i\right)\left(\prod_{i<j}\gamma_{ij}\right). \tag{5}$$
The six factors on the right indexed by roots are pairwise coprime: mark sets at one prime are nested, so two distinct singletons, two distinct pairs, or a singleton below a pair are impossible at the same prime.

For each good layer outside t its factor contributes to $L/t$ and to every $E_j$ for absent j; its factor divides each root present. This remains true after grouping levels because the requisite exponents count the available levels. From (4),
$$
 \alpha_i\mid a h^2+c E_i^2,\qquad
 \gamma_{ij}\mid E_i^2+E_j^2. \tag{6}
$$
For the latter, $\gamma_{ij}\mid h$; at primes dividing it the order of $h^2$ is at least $v_p(\gamma_{ij})+v_p(c)$, so we can remove the factor of c even when that prime divides c.

View $\alpha_i$ as edge $0i$ and $\gamma_{ij}$ as edge $ij$ on four vertices. The three perfect matchings partition the six edges. By (5), for one matching $\alpha=\alpha_i$, $\gamma=\gamma_{jl}$, $\{i,j,l\}=\{1,2,3\}$,
$$
 \alpha\gamma\gg_k (\lambda h/(T P_{k-3} A))^{1/3}.
$$
Guess $\lambda/\alpha,h/\gamma$. Then $L'=L/(\alpha\gamma)$ is known from $4b=\lambda b_0$. And $E_i/\gamma,E_j/\alpha,E_l/\alpha$ all divide $L'$: for instance $\alpha\mid n_i$ and $\gamma\mid E_i$. Guess those divisors. Since $(\alpha,\gamma)=1$, (6) recovers both missing factors at divisor cost:
$$
 \alpha\mid a (h/\gamma)^2+c(E_i/\gamma)^2,\qquad
 \gamma\mid (E_j/\alpha)^2+(E_l/\alpha)^2.
$$
Both integers are positive. Now L is known and each root divides L.

Take dyadic $p\asymp Y$, $\lambda\asymp M$, $h\asymp H$, $A\asymp A_0$. The guessed pair has product $\ll_k (M H)^{2/3}(T P_{k-3} A_0)^{1/3}$, so the number of guesses costs this bound times a logarithm. At fixed r, after including choices of the row parameter p and absorbing divisor losses, this costs
$$
 \ll Q^\epsilon Y (M H)^{2/3}(T P_{k-3} A_0)^{1/3}
 \ll Q^\epsilon (M TP/r^5)^{1/3}(T P_{k-3})^{1/3},
$$
since $M r^5Y^3 H^2 A_0\ll_k TP$. Use $M\ll\min(Y^2/r^9,TP/(r^5Y^3))\ll (TP)^{2/5}r^{-37/5}$. The r sum converges, giving (3) after summing the polynomially bounded dyadic ranges.


## 3. A uniform thin-grid bound

On $Q\le q<2Q$, $t=b(\text{input})\asymp T$, fix **any** earlier prefix sum x. Suppose the next two ordinary choices have sizes H and K, with $H\ge2$. The number of reduced inputs consistent with this is
$$
 \ll \frac{Q^2}{T H^2}
 \left(\frac{H^3}{K^2}+\left(\frac{H^4 T^3}{Q^3}\right)^{1/7}+H^{-1/6}\right)
 \quad\text{if }Q/(T H)\gg1 . \tag{7}
$$
For definiteness one can take $Q/(TH)\ge1$. This does not assume that the final cell contains many fractions.

Fix the integer t and write $q=t^2 m$, numerator a, $r=a-t^2mx$. Now $m\asymp U=Q/t^2$, $r\asymp V=Q/H^2$ and $(m,a)=1$. Put $M=\sqrt{UV}$. Distinct fractions are spaced by at least $t^2/(4Q^2)$, so their number is $O(1+M^2)$. This suffices for bounded M in the stated range.

For large M choose a primitive integer vector $(b,c)$ with $\rho=c-t^2 b x$ and
$$
 L^{-1}=\max(|b|/U,|\rho|/V)\le 2/M.
$$
This is Minkowski's rectangle argument for the unimodular lattice $(m,a-t^2mx)$, or follows by translating a half-sized rectangle of area bigger than one into a fundamental cell and taking a difference. On a line in this direction the integer $D=br-m\rho=ba-mc$ is constant, nonzero (a primitive point parallel to the vector would be too small in the m coordinate) and $|D|\ll M^2/L$. For fixed D the points in the enlarged rectangle lie on an integer progression of length $O(L)$ since $(b,c)$ is primitive.

On it, parametrized by z with slopes $m'=b$, $r'=\rho$, use the phase $y=t\sqrt{m/r}$. Direct differentiation yields
$$
 y'=\frac{tD}{2\sqrt m\, r^{3/2}},\qquad
 y'''=\frac{y'}4 \left(3(b/m)^2+6(b/m)(\rho/r)+15(\rho/r)^2\right).
$$
The form is positive definite, so $|y'''|\asymp F/L^3$ with $F=H|D|L/M^2$. A standard third derivative bound on a subinterval of this progression, normalized by L, gives for integer $l\ge1$
$$
 L^{-1}\left|\sum_z e(l y(z))\right|\ll (lF/L^3)^{1/6}+(lF)^{-1/6}.
$$
Indeed use one translated Cauchy difference with shifts through $J\asymp L/(lF)^{1/3}$ in the nontrivial range $1\le lF\le L^3$. The differenced second derivative has size $\asymp j lF/L^3$ and constant sign. The second derivative bound gives a squared normalized sum $\ll J^{-1}+(J lF/L^3)^{1/2}+(L/(J lF))^{1/2}$, proving the formula. For the elementary second derivative estimate one partitions the monotone first derivative into strips around integers of radius the square root of the derivative-size parameter, bounding the intervening sums by first differencing as in [R35 §2](../../round35/r35-X/report.md).

Summing over $0<|D|\ll M^2/L$ bounds the absolute exponential sums over lines by
$$
 \ll M^2\big((lH/M^3)^{1/6}+(lH)^{-1/6}\big),
$$
using $L\gg M$ and summing $|D|^{-1/6}$. The actual points have $\lceil y\rceil-y\ll H^3/K^2$ by subtracting the first inverse square. Use a triangular majorant centered at zero of width comparable to
$$ \Delta=\max\{H^3/K^2,(H/M^3)^{1/7}\} $$
on the circle (for large $\Delta$ use the spacing bound). Its coefficients are $O(\min(\Delta,1/(\Delta l^2)))$, so the two frequency costs divided by $M^2$ are $O((H/M^3)^{1/6}\Delta^{-1/6}+H^{-1/6})$. This proves (7) on summing over t. We dropped coprimality only after removing the zero line D.

## 4. Combining the estimates

Write $s=\log_Q S$, $\tau=\log_Q T$, $h_i=\log_Q H_i$, $x_i=\log_Q P_i$, $A_i=(3/2)^i-1$. We suppress $O_{k,\epsilon}(\epsilon)$ errors in exponents (equivalently take limiting exponents along a subsequence of boxes with $Q\to\infty$, then let the divisor epsilons go to zero). Every depth gives the grid bound
$$
 S\ll P_{i-1}\left(T+\frac{Q^2}{T H_i^2}\right)
$$
by the same spacing after fixing the preceding roots and t. At $i=1$, $s\le2-\tau-2h_1$ since $H_1,T\ll \sqrt Q$ and the window is bounded. Whenever the second term bounds S for all levels through j, we obtain
$$ x_j\le A_j z,\qquad z=2-\tau-s.$$
If the first failure is $2\le i<k$, then $s\le x_{i-1}+\tau\le A_{i-1}z+\tau$. For $i=2$ this gives at most $5/6$ since $\tau\le1/2$; for $i\ge3$ it gives at most $2-2/(1+A_{i-1})$. Both suffice.

If all k second terms suffice, (3) gives
$$
 s\le B z+\tfrac45\tau,\qquad
 B=\tfrac7{15}A_k+\tfrac13 A_{k-3}
 =\tfrac{229}{180}(3/2)^{k-2}-\tfrac45.
$$
As $B>4/5$, this gives $s\le2-2/(1+B)$, stronger than (1) for $k\ge3$.

Otherwise put $x=x_{k-2}$, $h=h_{k-1}$. We have $s\le x+h+\tau$ and $s\le x+2-\tau-2h$. If $h+\tau\ge1$ the latter gives $s\le x+\tau$ and the earlier failure bound suffices. If $h=0$ the former gives the same. Otherwise apply (7), multiplying by $P_{k-2}$. Its first term returns the k-th grid's second term, already handled. The other two give respectively
$$
 s\le x+\tfrac{11}7-\tfrac47\tau-\tfrac{10}7 h,\qquad
 s\le x+2-\tau-\tfrac{13}6 h
$$
in the corresponding dominant case. Substitute $h\ge s-x-\tau$: the second bound gives $s\le x+12/19+7\tau/19$, no larger than the first's $x+11/17+6\tau/17$. Since $x\le A_{k-2} z$ and $A_{k-2}\ge1/2$, we conclude $s\le2-(23/17)(2/3)^{k-2}$. Summing dyadic boxes and then dyadic Q proves (1). The exponent still approaches two; we do not sum it over unbounded lengths.

