SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R40-X | Counting low cancellation without any terminal-height cutoff

Use the [original square greedy rule](../../../../math-sprint-20261215/sync-erdos282-square-greedy-notes/docs/THEORY_REPORT.md) on $[0,\pi^2/6-1)\cup[1,\pi^2/6)$ and reduced starts $a/q$. A terminal word has last root N. Let W be the product of **all** roots before N and put
$$ G=qW^2/N^2,\qquad
 D(q)=\prod_{p^f\parallel q,\ f\ {\rm odd}}p^f
       \prod_{p^f\parallel q,\ f\ {\rm odd},\ p\equiv3\ (4)}p^{f+1}. $$
G is exactly the cumulative cancellation **before the terminal subtraction**: each subtraction at root n reduces the old denominator times $n^2$ by its cancellation factor, and the remainder just before the last step is $1/N^2$.

**Paper result.** $D(q)\mid G$. Let $u\to0$ with
$$ u\ge(\log\log q)^4/\log q,\qquad H=\log(1/u). $$
As q tends to infinity through arbitrary integers, the number of starts terminating at **any** height with $G/D(q)\le q^{2u}$ is at most
$$
 \boxed{\quad \varphi(q)\exp\!\left[-\left(\frac1{4\log(3/2)}-o(1)\right)H^2\right].\quad} \tag{1}
$$
Logs are natural. This is a restriction on the full product of nonterminal cancellations, not their maximum. For example it covers every fixed logarithmic power of q as an upper bound on $G/D(q)$, with an exceptional fraction smaller than any fixed inverse power of $\log q$. It does **not** rule out a late, very large cancellation.

The proof below does not require the late-phase lifting or distribution claims of R38–39. We use elementary prefix counting, a sieve on ordinary integer roots and exact valuations. The further conclusion in §5 explicitly uses R39.

## 1. Arithmetic of a terminal word

For each prime p put $f=v_p(q)$ and let M be the highest p-order of any root. Necessarily $2M\ge f$. If $2M>f$, multiplication of the exact sum by $p^{2M}$ and reduction modulo p forces at least two roots of order M. For an **inert** prime, here meaning $p\equiv3\bmod4$, it forces at least three: two nonzero squares cannot sum to zero there, since $x^2=-1$ contradicts Fermat's identity after raising to $(p-1)/2$.

Thus if f is odd, $v_p(G)=f+2v_p(W)-2v_p(N)\ge f$. For an inert p with $2M>f$ this improves to at least $f+2M$, hence at least $2f+1$ when f is odd. When $2M=f$ we have $v_p(G)\ge2v_p(W)$. In particular $D(q)\mid G$ and for every inert p **outside q** already dividing any preterminal root, $p^2\mid G/D(q)$. It follows that on the exceptional set in (1) **every preterminal root** avoids all primes in
$$ \mathcal P=\{p>q^u:p\equiv3\bmod4,\ p\nmid q\}. \tag{2} $$
We will only use early roots, not a conjecture about the prime factors of very sparse late roots.

## 2. Uniform integer sieve

For $T\ge q^u/4$ the number of integers in $[T,2T)$ avoiding (2) is
$$ \ll T \sqrt{\frac{u\log q}{\log T}}. \tag{3} $$
The constants are absolute. Here are details to fix the uniformity.

First $\sum_{p\le z,\,p\equiv3\ (4)}1/p=\tfrac12\log\log z+O(1)$. Indeed the product of primes in $(n,2n]$ divides $\binom{2n}{n}\le4^n$, so dyadic summation gives $\sum_{p\le x}\log p\ll x$, $\pi(x)\ll x/\log x$ and $\sum_{p\le x}(\log p)/p\ll\log x$. At $s=1+1/\log z$, the Euler products of $\sum n^{-s}$ and $\sum_{j\ge0}(-1)^j/(2j+1)^s$ give, on taking logs and subtracting, $2\sum_{p\equiv3\ (4)}p^{-s}=\log\log z+O(1)$. The first series is comparable to $1/(s-1)$ by integration and the second lies between $2/3$ and 1; products follow by absolute convergence and multiplicativity of the odd signs, with powers of degree at least two contributing $O(1)$ to the logs. Replacing $p^{-s}$ by $1/p$ up to z costs $O(1)$ by the log-weight estimate; the tail beyond z is $O(1)$ by summing over $[2^j z,2^{j+1}z)$ using the prime count bound.

Take $R=T^{1/8}$ and $Z=T^\kappa$ for a sufficiently small absolute $\kappa>0$. Use the squarefree d up to R composed of primes in (2) up to Z, including 1. Set
$$ B=\sum_d 1/\varphi(d),\qquad
 \lambda_d=d\sum_{r:\,d\mid r}\mu(r/d)\frac{\mu(r)}{B\varphi(r)} $$
on this divisor-closed set. Then $\lambda_1=1$, $|\lambda_d|\le d$. By inversion and $\sum_{r\mid n}\varphi(r)=n$,
$$ \sum_{d,e}\lambda_d\lambda_e/[d,e]
 =\sum_r\varphi(r)\left(\sum_{d:\,r\mid d}\lambda_d/d\right)^2=1/B. $$
Summing $(\sum_{d\mid n}\lambda_d)^2$ bounds the count by $T/B+O(R^4)$. In the unrestricted product $\prod_{p\in\mathcal P,\,p\le Z}(1+1/(p-1))$, normalize the weights $1/\varphi(d)$ to total one. The mean of $\log d$ is $\sum(\log p)/p\ll\log Z$, at most half $\log R$ by choice of $\kappa$. Thus B retains at least half the unrestricted mass. Omitting primes dividing q above $q^u$ removes reciprocal mass at most $(\log_2 q)q^{-u}=o(1)$. The preceding estimate for inert primes now gives $B\gg\sqrt{\log T/(u\log q)}$ (trivial if $Z\le q^u$), proving (3).

## 3. Prefixes with a variable entrance scale

Remove a first root 1 if present, which identifies the upper window with the lower one. Call a root ordinary here once a root in $5,6,\ldots$ has been skipped before it. From this point onward the chosen root n is given by the usual ceiling and the following residual is in
$$ [0,\Delta_n),\qquad \Delta_n=(n-1)^{-2}-n^{-2}<\min(4/n^3,(n+1)^{-2}). $$
The inequality follows directly for $n\ge5$. There are $O(n)$ possible prefixes through the first ordinary n: a subset of $2,3,4$ followed by a consecutive block beginning at 5, possibly empty, then n. For all ordinary prefixes ending at n, their count C(n) satisfies
$$ C(n)\le O(n)+\sum_{5\le j\le 2^{1/3}n^{2/3}+O(1)} C(j),
 \qquad C(n)\ll n^2/(\log n+2). \tag{4} $$
A preceding ordinary j requires $\Delta_j>1/n^2$. For the bound, with $Y=2^{1/3}n^{2/3}+O(1)$ the sum of $j^2/(\log j+2)$ to Y is
$$ \frac{Y^3}{3}\left(\frac{1}{\log Y+2}+\frac{1}{3(\log Y+2)^2}+O((\log Y)^{-3})\right)
 =\frac{n^2}{\log n+3+(\log2-1)/2+O(1/\log n)} $$
by integration twice and an endpoint error $O(Y^2)$. The denominator shift is strictly greater than 2, so the margin absorbs $O(n)$ in the induction. This extends [R37 §1](../../round37/r37-X/report.md) without a constant depending on the initial run length. Adding prefixes without skips, at most $O(V^3)$ possible prefixes have all roots at most V, including the empty prefix.

Take
$$ \rho=3/2+1/H,\qquad r=\lfloor\log(1/(20u))/\log\rho\rfloor,\qquad U_i=q^{u\rho^i}\quad(0\le i\le r). $$
In particular $U_r\le q^{1/20}$. Except for a negligible number of starts, the first root at least $U_0$ and the following $r-1$ roots exist, are ordinary and **preterminal**, and the i-th in this list (numbered from 1) is at most $U_i$.

* The starts taking every integer from 5 through $\lfloor U_0/2\rfloor$ lie in at most eight intervals of width $O(1/U_0)$ by the remaining mass bound $\sum_{j>m}1/j^2\le1/m$. To see the bound even after skips, a skip at $j\ge2$ leaves less than $1/j^2<\sum_{k>j}1/k^2$ and a subtraction preserves the mass inequality.
* Remove all terminations with roots at most $U_r$; there are $O(U_r^3)$ possibilities. For $0\le i<r$ discard any occurrence of a prefix through roots at most $U_i$ followed by an ordinary root $>U_{i+1}$. Its residual before this choice is at most $4/U_{i+1}^2$. By (4) the total interval length at index i is $O(U_i^3/U_{i+1}^2)=O(U_i^{-2/H})$. This covers jumps starting at the empty prefix as well. The remaining starts have the asserted list by induction.

Each interval of real length a contributes at most $a\varphi(q)+O(2^{\omega(q)})$ reduced starts by inclusion-exclusion. Here $2^{\omega(q)}=q^{o(1)}$ since the product of k distinct primes is at least $k!$, and $\varphi(q)\ge q/2^{\omega(q)}$. Hence the discarded fraction relative to $\varphi(q)$ is
$$ O\left(r\exp(-2u\log q/H)+q^{-4/5}\right)=\exp(-\omega(H^2)) $$
as an upper estimate, since $H\le\log\log q$ and $u\log q\ge(\log\log q)^4$. The notation in the last exponent means decay faster than $\exp(-cH^2)$ for every fixed c.

## 4. Multiplication of weights, not an independence assumption

For a word ending at ordinary n, use the **full** interval weight $\Delta_n$ even when earlier restrictions make its actual cylinder shorter. The sum of weights at the first selected root lies within
$$ \sum_{U_0\le n\le U_1} C(n)\Delta_n\ll1 $$
by (4) and $\log U_1/\log U_0=\rho$. We impose no sieve for this first root. From any ordinary root j on the list, the next root must exceed $j^{3/2}/2$. By dyadic summation of (3), the sum of full weights for admissible children avoiding (2) is at most
$$ \sum_{\substack{n>j^{3/2}/2\\ n\ {\rm avoids}\ \mathcal P}}\Delta_n
 \ll j^{-3}\sqrt{\frac{u\log q}{\log(j^{3/2}/2)}} . $$
Previous lower growth gives $\log j\ge (3/2)^{i-1}(\log U_0-2\log 2)$ at list index i. Since $\Delta_j\gg j^{-3}$, each additional step at index $i+1$ therefore multiplies the upper weight by at most $C_0(3/2)^{-i/2}$ with an absolute constant $C_0$. Actual clipped words are covered from above throughout. No normalized conditional distribution given an arbitrary clipped word is used.

Through the r-th root, each prefix determines its selection uniquely, and the total number of such prefixes is $O(U_r^3)$ by (4). Pass to reduced starts **only at the end**, with aggregate endpoint error $q^{3/20+o(1)}$. The surviving fraction is bounded by
$$ O(1)\,C_0^{r-1}\exp\!\left(-\tfrac14 r(r-1)\log(3/2)\right)+q^{-4/5}. $$
Since $r=H/\log(3/2)+O(1)$, this gives (1). Equivalently the same bound applies to the absence of any prime (2) from the early list, even if later steps run forever. The proof also gives a bound $O(\exp[-H^2/(4\log(3/2))+O(H)])$ for all sufficiently small u and sufficiently large q satisfying the lower threshold.

## 5. How late must a return be?

Fix any power C. Now use [R39 (1)](../../round39/r39-X/report.md) as an additional paper input. For a **fixed** small u and q sufficiently large, outside the exceptional early-list fraction above and an additional $o(1)$ fraction, a prime in (2) occurs in an early root and in **no other root through a prefix extending beyond $q^C$**. Indeed choose a fixed depth beyond the crossing with final root above $q^C$ by ordinary growth. Before the first repeat of p, the p-part of the reduced denominator acquired at its first occurrence persists; the repeat would cancel at least p, contradicting the R39 cumulative bound below $q^u$. Thus if terminal, at least two distinct later roots above $q^C$ must be divisible by that same prime by §1. In fact for any fixed positive integer d, all but an $o(\varphi(q))$ set of starts either do not terminate or have **d distinct inert primes**, each dividing an early root and at least two later roots above $q^C$. To see this, allow up to $d-1$ exceptions to the sieve test among indices 2 through r in §4. Each free step costs at most an absolute factor by summing $4/n^3$ above $j^{3/2}/2$; there are $O_d(r^{d-1})$ choices of positions and the lost exponent is $O_d(r)$. Thus the early failure bound still tends to zero as u decreases. At fixed u, R39 prevents repeats between those early positions, so the primes obtained are distinct. First take a limsup in q, then send u to zero. The d pairs of late indices need not be disjoint. The return times and primes may depend on the start. We do not use the R39 little-oh uniformly in a shrinking u.

For a prime denominator q equal to 3 modulo 4 there is also the direct $q^3\mid G$ condition, and no root through that prefix may be divisible by q, since the first such root would cancel at least q. At least three following roots must attain the maximal q-order in a terminating word. Nothing here rules out such later returns. [Examples](split.md) show that the low-G escape is real for special inputs, even for arbitrarily long words.

[Initial checks](tail.py) · [audit](../r40-redteam/report.md)
