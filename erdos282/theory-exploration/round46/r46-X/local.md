SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R46-X | Local denominator process and the main scale

This is a finite-time probability calculation, not an independence assumption on the greedy algorithm. See [the transfer](transfer.md) for how it is used.

Fix a prime p. A state x is a rational number modulo rationals integral at p. Let $B(x)$ be the exponent of p in its reduced denominator; $B(0)=0$. Fix **any** entrance state. At each step pick independently an exponent e with
$\Pr(e\ge j)=p^{-j}$, $j\ge0$, and a uniform unit u to the precision needed. Subtract $p^{-2e}u^{-2}$; at e=0 the state is unchanged. This is the model for the p-part of a uniformly distributed root. Define
$$
 D_i=\max(B(x_{i-1}),2e_i)-B(x_i),\qquad Y_p(n)=\sum_{i\le n} D_i .
$$
This is the order lost against the **one-step least common multiple**, not against the product. A positive loss requires a tie $B(x_{i-1})=2e_i>0$. Conditional on the past,
$$
 \Pr(e_i=e,\ D_i\ge j)\le 8p^{-e-j}\quad(e\ge1,\ j\ge1). \tag{1}
$$
Indeed, for $j\le2e$ one prescribed unit inverse square is required modulo $p^j$. At an odd p there are at most two solutions by factoring the difference of squares. At 2 there are at most four: for two odd roots their difference or sum is divisible by $2^{j-1}$ because the smaller of the two orders is one, with small j immediate. The same probability bound $8p^{-j}$ for the conditional unit alone holds for any specified residue, including a nonunit (then there is no solution).

## 1. Lifetime of a possible tie

For every e the expected number of pre-step states with $B(x_{i-1})=2e$ is $O(\min(n,p^{e+1}))$. The trivial n bound is clear. For the other bound, let H be the maximum of previous root orders, zero for the empty prefix. The sum over i of $\Pr(H\le e)$ is at most $p^{e+1}$ by the geometric series. For $H=h>e$ condition on the past **orders** and all units except one attaining h. If the entrance order is greater than $2h$ the desired state is impossible. Otherwise the free unit must solve a congruence modulo $p^{2(h-e)}$, of probability at most $8p^{-2(h-e)}$. The sum of $\Pr(H=h)$ over i is at most $p^{h+1}$. Summing over h proves the claim. In particular
$$
 \mathbb E Y_p(n)\ll\sum_{e\ge1}\min(1,n/p^{e+1}). \tag{2}
$$
For $p\asymp\sqrt n$ the part with $e\ge2$ has expectation $O(1/p)$, and so does the amount in excess of one per positive drop at e=1, by (1).

## 2. Main term at primes comparable to the square root of the length

Let $a\sqrt n\le p\le b\sqrt n$ for fixed $0<a<b<\infty$. Uniformly in the entrance,
$$
 \mathbb E Y_p(n)=\mathbf1_{B(x_0)\le2}\big(1-e^{-n/p^2}\big)+O_{a,b}(1/p). \tag{3}
$$
It suffices to prove this for the count Z of e=1 drops **before** the first root of order at least two. Indeed the contribution after such a root from e=1 is at most
$$
 O\left(p^{-2}\sum_{h\ge2}p^{h+1}p^{-2(h-1)}\right)=O(1/p)
$$
by the preceding argument. If the entrance has order above two there is no Z.

Otherwise the leading residue $p^2 x\bmod p$ changes only at order-one hits before that stopping time, each change subtracting an independent uniform nonzero square. A landing at zero is exactly a drop, since the immediately prior residue then cannot be zero. If T counts such hits, including all of them if no higher order occurs, then
$$
 \mathbb E T=(p-1)(1-(1-p^{-2})^n).
$$
Given the order sequence, the expected number of zero landings is $T/p+O(1/p)$ uniformly. To see this, each of the first two probabilities is at most $2/(p-1)$. For $j\ge3$ the deviation at the j-th hit is at most $(\sqrt p+1)^j/(p-1)^j$. Indeed each nontrivial Fourier coefficient of the increment has modulus at most $(\sqrt p+1)/(p-1)$: the complete quadratic exponential sum has squared magnitude p by changing $(x,y)$ to $(x-y,x+y)$ in the double sum. Fourier inversion gives the deviation bound, summable from three onward for large p. Averaging gives (3).

Also $\mathbb E Z^2=O_{a,b}(1)$: the probability at any trial of a counted hit conditional on the past is $O(p^{-2})$, so two specified trials cost $O(p^{-4})$. This uses the original time steps, not the clock of unit hits.

## 3. Weighted aggregation

Let $n=r\to\infty$. In a model independent across primes conditional on fixed entrance data, for the central band the weighted variance of the sum of Z with weights $\log p$ is $O_{a,b}(\sqrt r\log r)$ by the elementary prime upper bound. By Chebyshev and the $O(1/p)$ expectation errors, this sum of $Y_p(r)\log p$ differs from the weighted main terms of (3) by $o_{\Pr}(\sqrt r)$. Here and below the subscript denotes convergence in probability after division by the indicated scale.

For the omitted ranges independence is not needed. The $e=1$ terms in (2) weighted by $\log p$ sum to $O(a\sqrt r)$ for $p<a\sqrt r$ and $O(\sqrt r/b)$ for $p>b\sqrt r$ when $a<1<b$. All $e\ge2$ terms together cost $O(r^{1/3}\log r)$: for $p\le r^{1/3}$ bound each sum by $O(\log r)$; above that use $O(r/p^3)$ and dyadic summation. Use [R40 §2](../../round40/r40-X/report.md) for $\sum_{p\le x}\log p\ll x$. Markov then allows $a\downarrow0,b\uparrow\infty$ after the limit in r.

## 4. A different quantity: the deficit remaining at a fixed time

Let $h=\max_{i\le r}e_i$ and $M=\max(B(x_0),2h)$. Conditional on the orders, if $h>0$ and $M=2h$, the probability that $M-B(x_r)\ge j$ is at most $8p^{-j}$, by leaving one unit of order h free. For $h=0$ or $M>2h$ the deficit is zero. Thus for $p\le r$ the mean total log deficit in this model is $O(\sum_{p\le r}\log(p)/p)=O(\log r)$. For $p>r$ the probability of **any** drop across the list is $O(r/p^2)$ by (1) and summation over e. Its sum over those primes is $O(1/\log r)$ by the prime upper bound. Unlike (3), this endpoint estimate does not sum the same valuation loss each time it is recovered and lost again.

The entrance may itself have lost part of an earlier maximum. If a larger or equal maximum occurs among the list roots this does not matter. The [transfer argument](transfer.md) separately controls the other case.
