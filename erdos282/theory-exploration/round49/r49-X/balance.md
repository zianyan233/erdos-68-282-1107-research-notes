SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Balancing the signs of previously fixed sums

This lemma handles the case where all terms absent from a subset are **before** the first sparse root. They are already fixed in a crossing cell. Randomizing the input numerator within that cell cannot randomize their sum. We use the original root intervals before fixing the cell. The two prime ranges use opposite orders of summation.

Set $L=\log\log q,\ P=\exp(L^4),\ Z=\exp(\log q/L^3)$. Let J count the roots through $q^{1/3}$. Use either all primes in $(P,Z]$ or just those 3 modulo 4, of reciprocal mass $(\lambda+o(1))L$, respectively $\lambda=1,1/2$. Write $\chi_p$ for the quadratic symbol extended by zero. After the fixed initial deletion K of [R38](../../round38/r38-X/report.md), apart from $o_K(\varphi(q))$ starts, **simultaneously for all nonempty subsets** of the first J roots with reciprocal-square sum R,
$$
 \sum_{P<p\le Z,\ \chi_p(-R)=-1}1/p
 \ \ge\ (\lambda/2-o(1))L. \tag{1}
$$
Use the chosen prime filter and omit primes of the denominator of R. As usual this probabilistic bound means that every fixed positive deficit in the coefficient is admissible. Deleting $\exp(O_K(L))$ further primes has negligible impact. The input conventions are those of [R43](../../round43/r43-X/report.md).

## 1. Single last digit

Fix any history just before the largest included root n. Write $R=A+1/n^2$ where A is the sum over any chosen subset of that history. If $A=0$, all inert primes outside n work. Otherwise $A=a/b>0$ in lowest terms and, on $T\le n<2T$ with T dyadic, use
$$
 t_n=b(a n^2+b), \qquad \chi_p(-R)=\chi_p(-t_n)\quad(p\nmid bn).
$$
We have $a,b,t_n\le T^D$ for a fixed $D=D_K$ enlarged as necessary, for large T. Indeed the product of earlier ordinary roots is polynomial in T by backward growth from $2T$, and the initial part is bounded in terms of K; use the squared product to clear denominators. This bound is needed for an entire band meeting the admissible child range.

For $T<(\log q)^{1000}$ the nonprincipal symbol of $-t_n$ has conductor of polylogarithmic size in q. With the inert restriction also use the symbol of $t_n$; if $t_n$ is square, all inert primes work. Otherwise $-1$ and $-t_n$ are independent square classes. Apply the Siegel–Walfisz input of [R27 §1](../../round27/r27-O/report.md) from $\exp((\log q)^\eta)$ to Z for any fixed $0<\eta<1$. The common modulus divides $8t_n$ and is a fixed power of $\log x$ or smaller throughout this interval. Partial summation gives at least $(1-\eta)\lambda L/2-o(L)$ in all cases. Bounded initial n are covered by the same argument. We do not claim an effective threshold.

## 2. Large T, small primes

Suppose $T\ge(\log q)^{1000}$. For $P<p\le\min(Z,T^{1/10})$ omit $p\mid ab$ (negligible reciprocal cost). The complete-period mean of $\chi_p(-t_n)$ over n has absolute value $1/p$, by counting solutions of a difference of two squares equal to a nonzero constant. For either filter the weighted sum of the centered variables has second moment over $[T,2T)$ at most
$$
 O\left(\sum_{p>P}p^{-2}+T^{-1}\sum_{p,r\le T^{1/10}}(pr)^{-1}pr\right)
 \ll P^{-1}+T^{-4/5}.
$$
Indeed distinct primes have zero complete-period covariance by CRT; a partial period has length at most pr. The weighted means cost $O(1/P)$. So for all but $O(T(P^{-1}+T^{-4/5}))$ n this part of the sign sum has absolute value at most 2. The intermediate range $T^{1/10}<p\le T^{4D+10}$ costs $O_D(1)$ by the harmonic prime estimate of [R40 §2](../../round40/r40-X/report.md).

## 3. Large T, large primes: sum in the other direction

First, no rational square class occurs more than $O_D(T^{1-1/12})$ times in the list of $t_n$ over this band. Fix any representative $t_*$ from the list. Take auxiliary primes $\ell\in[T^{1/10},2T^{1/10}]$ not dividing $2ab t_*$. There are $M\gg T^{1/10}/\log T$ by the ordinary prime number estimate (also the modulus-one case of the input above); removing those divisors costs $O_D(1)$. For a collision $t_nt_*$ square, the sum of $\chi_\ell(t_nt_*)$ is at least $M-O_D(1)$. Centering costs $O(M/T^{1/10})$. The mean square of the centered sum is $O(M+M^2T^{-4/5})$ by the same period calculation. This proves the multiplicity bound uniformly in the representative, and hence at most $O_D(T^{2-1/12})$ ordered pairs collide.

For any prime selection in $[R_0,2R_0)$ with $R_0\ge T^{4D+10}$, choose signs $e_n$ realizing the absolute values of the inner sums. Then
$$
 \frac1T\sum_{T\le n<2T}\left|\sum_{p\ {\rm selected}}\frac{\chi_p(-t_n)}p\right|
 \le\frac1{T\sqrt{R_0}}\left(2\sum_{\substack{R_0\le z<2R_0\\z\ {\rm odd}}}
 \left|\sum_n e_n\left(\frac{-t_n}{z}\right)\right|^2\right)^{1/2}
 \ll_D T^{-1/24}. \tag{2}
$$
Use Cauchy on the prime index, then enlarge the **nonnegative** sum to all odd integers, using the Jacobi symbol. Each collision in the expanded square costs $O(R_0)$. For every noncollision the product character on odd z is nonprincipal with period at most $8t_nt_m\le8T^{2D}$ by quadratic reciprocity, hence costs $O(T^{2D})$ even on an incomplete interval. This proves (2). No estimate for individual large-conductor prime progressions is used.

Take successive bands starting at $T^{4D+10}$, clipping the prime selection to $(P,Z]$ and the desired filter. There are $O(\log q)$ bands. Thus at most a fraction $O_D(T^{-1/24}\log q)$ of n have aggregate absolute sum greater than one. For the others, sections 2–3 give (1) with additive loss $O_D(1)$, since zeros and primes dividing $bn$ above P cost $O_D(\log q/P)$.

## 4. Transfer only once per exceptional child

For each history test all its $2^{O_K(1)+L/\log(3/2)}$ or fewer earlier subsets in each large dyadic band. The combined bad fraction in a full band is $O_K((\log q)^{-20})$ by the preceding bounds. Count the union of bad child prefixes **without** multiplying endpoint errors by the number of subsets. For a parent ending at ordinary root j, the sum of the bad child widths is at most
$$
 O_K((\log q)^{-20})\sum_{T\ge j^{3/2}/4,\ {\rm dyadic}}O(T^{-2})
 \ll_K(\log q)^{-20}j^{-3},
$$
because each full width is $O(T^{-3})$. The finitely many possible initial histories use the same sum starting at 1. The parent count $O_K(j^2/\log j)$ of R38 §1 makes the total real length $O_K((1+L)(\log q)^{-20})$. Each child prefix is an interval. Count even unreduced numerators, paying at most one endpoint per prefix. The total is at most q times this length plus $O_K(q/\log q)$ since child roots are at most $q^{1/3}$. This is $o_K(\varphi(q))$ by the R37 lower bound. Thus one may discard these bad histories before the sparse-cell analysis, with no independence assumption on future roots. Relative to this bound, the choice of the last included index costs nothing extra: each child was counted once in the parent sum.

[Finite sign check](signs.py) · [Review](../r49-redteam/report.md)
