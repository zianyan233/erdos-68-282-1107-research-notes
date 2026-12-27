SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Moving-height denominator retention on the original grid

This strengthens the fixed-number-of-sparse-steps conclusion in [R39](../../round39/r39-X/report.md). Use the original windows and notation of [R80-X](report.md). Write $W=\log q$, $H_*=q^{(\log\log q)^{1/5}}$. For each denominator q take all integer a with $a/q$ in the windows, **without** requiring coprimality. Then outside $O(q W^{-1/4})$ inputs:

* The first root above $H_*$ is reached. It and **all** roots m between $q^{1/10}$ and $H_*$ are strict.
* At each of these roots let P be the product of all roots through m, let $A/B$ be the positive reduced remainder just after m, and set $G=qP^2/B$. Simultaneously,
$$
 \boxed{1\le G\le \exp(\sqrt W),\quad
 \log(P/m^3)=O(\sqrt W),\quad
 \log(B/(q m^6))=O(\sqrt W),\quad
 \log(A/(q m^3))=O(\sqrt W).} \tag{1}
$$
Consequently for any **finite** continuation, with L the LCM of all roots after that cut, $B\mid L^2$ and
$$
 \frac{Q_*P}{\gcd(Q_*P,L)}\mid G,\qquad
 Q_*=\prod_{p^f\parallel q}p^{\lceil f/2\rceil}. \tag{2}
$$
Indeed compare prime orders in $qP^2=GB$ with $B\mid L^2$. In particular even for the cut just beyond the growing height, all but $\exp(O(\sqrt{\log q}))$ of the prefix factor product, in multiplicative terms, must occur again. No bound on L for an arbitrarily late continuation is asserted.

## 1. The coarse scale and the test to be transported

Use the first crossing of $Z=\lfloor q^{1/10}\rfloor$ and initial grids from [the main proof §1](report.md). Put $K=\lfloor W^{1/3}\rfloor$. Exclude the starts taking the whole run 5 through K; the loss is $O(q/K+1)$. All terms before the first ordinary choice after a skip at or beyond 5 now have roots at most K. Exclude also starts for which this first ordinary choice is above $\exp(W^{2/5})$, at cost $O(K(1+q\exp(-2W^{2/5})))$, by fixing the run and bounding the remaining interval.

For ordinary choices through Z we use the slightly stronger prefix estimate
$$
 W_{\rm pref}(n)\ll n^2/(\log n+2).
$$
In the main proof's induction this follows because the sum of $j^2/(\log j+2)$ up to $2^{1/3}n^{2/3}+O(1)$ equals
$$
 n^2/(\log n+5/2+(\log2)/2+O(1/\log n)).
$$
This is integral comparison and two integrations by parts. The slack absorbs the $O(n)$ first-run term. Thus before an ordinary choice of size M there are $O(M^2/\log(2M))$ possible prefixes. We need this stronger comparison only at the coarse scale.

For each root n test the nonnegative loss
$$
 \log\gcd(n,qP_{\rm old}),
$$
where $P_{\rm old}$ is the product strictly before n. At a subtraction from a reduced denominator b the cancellation out of $bn^2$ divides $\gcd(b,n^2)^2$, by comparing orders (in a tie use the entire product). This is at most $\gcd(n,qP_{\rm old})^4$ since $b\mid qP_{\rm old}^2$. There is also the initial loss $\log\gcd(a,q)$ when the input is not reduced.

For any integer $c\ge1$ with $\log c\le W^5$ we have
$$
 \sum_{p^v\mid c,\ v\ge1}\frac{\log p}{p^v}\ll (1+\log W)^2. \tag{3}
$$
Split at $p=W^6$, summing over all integers below the cutoff and using $\sum_{p\mid c}\log p\le\log c$ above it. Thus the initial loss has mean $O((1+\log W)^2)$ over the grid. The first run costs $O(K\log K)$ deterministically. On the retained ordinary prefixes $qP_{\rm old}$ has logarithm $O(W)$ through Z by (3) of the main proof and the bound on the initial run. For fixed prefix, the sum of the tested losses over roots $M\le n<2M$ is $O(M(1+\log W)^2)$ by (3), counting multiples from 1 to $2M$. Each n is used by at most $O(1+q/M^3)$ inputs on this prefix. The stronger prefix estimate and summing dyadic bands give total tested loss $O(q(1+\log W)^3)$ over all ordinary steps through Z. Also, discarding offsets smaller than $\exp(-W^{2/5})$ at any of those steps costs $O(Z^3+q\exp(-W^{2/5})(1+\log W))$ by the same interval count with length $O(q\exp(-W^{2/5})/M^3)$.

## 2. A version of the marked comparison with absolute cost

For the remaining steps take $u_{j+1}=u_j^7$ from [the main proof](report.md), now testing r steps with $u_r\le W^{1/500}$, thus allowing one extra transition also at the final test. Use the largest such r. This still gives a root **among** the tested steps above $H_*$ because $\log(3/2)/\log7>1/5$. At every stage $W/(20u)\le\log R\le uW$. In particular $\log R\ge u^{100}$ for all sufficiently large q.

On a current interval I we have the integer polynomial F recording the old factors. Initially it is the constant $qP_{\rm old}$ in one crossing cell. On a progression based at w with shift h, the next polynomial is
$$ F_{\rm new}(z)=F(w+hz)P(z), \tag{4}$$
where P is the integer ceiling polynomial from the main proof (here not the root product). At every target j counted in the comparison it has exactly the required value. Its degree at stage j is at most $\sum_{i<j}D_i\le u_j$. All polynomials are nonzero. Their coefficient 1-norms have log at most $W^3$: initial log is $O(W)$; each transition adds at most $O(u^2 W)$ since $\log(2+|w|+H)\ll uW$ and the logarithm of the coefficient norm of P is $O(uW)$ by Cauchy's bound. This also covers the initial w's on retained prefixes, which have size $O(q)$ since the prefix sum is bounded. Resultants below and polynomial values at integer arguments of the relevant sizes have log absolute value at most $W^5$ when nonzero, by the determinant expansion or direct evaluation.

Write $F=c f$ for positive content c and primitive f. Put $J=\lceil W^{1/10}\rceil$, $s=\lfloor W^{1/5}\rfloor$. Modify [the main proof §2](report.md) as follows, keeping its $H,V,L,R',D'$ and its dyadic groups:

1. Use shifts $h=2^s p$ with p an odd prime up to $H/2^s$. Their number $H_1\ge H^{4/5}$ for large q, since $\pi(x)\gg x/\log x$ (use $\binom{2n}{n}\ge4^n/(2n+1)$ and the power of each prime in it at most $2n$). In the top mark coordinate use $h^D\alpha_D/2$ modulo one, with target $1/2$ plus half the original interval. This halves the volume and makes the rounded leading coefficient odd; it works also for $D=1$. The same Fourier second moment proof applies with diagonal $1/H_1$ and integral top multiplier since h is even.
2. Enlarge each side of the outer mark by only $1/(100(D+1))$ of its width at either end relative to the inner mark. The translation errors in the main proof are much smaller; at the top coordinate there is no polynomial translation term from above. On each side use majorants and minorants obtained by expanding and contracting by $1/(100(D+1))$ of its width and convolving with a uniform interval of that radius. The product integral is within absolute constant factors of V, **not** just within $C^D$. For side length b the absolute Fourier coefficients are bounded by $O(\min(b,(D+1)/(b l^2)))$ for $l\ne0$. Thus the mean absolute deviation estimate of the main proof still holds with a factor $\exp(O(D\log(2D)))$ before absorption. In particular at each group the inner count is $\gg H_1 V$ and the outer count $\ll H_1 V$, except at $O(n_I R^{-\nu/4})$ points, with absolute comparison constants.
3. When f is nonconstant, discard a with $2^J\mid f(a)$. For a primitive polynomial of degree m, if $m+1$ distinct integer arguments are roots modulo d, their Vandermonde determinant is divisible by d by the adjugate applied to the coefficient vector. Therefore on an interval of N consecutive integers there are
$$
 O(m(1+N d^{-1/\binom{m+1}{2}})) \tag{5}
$$
such roots, by subdividing into pieces of smaller diameter. The discarded fraction is $O(\exp(-W^{0.08}))$ as $m\le u\le W^{1/500}$. Constant f is a unit. Disallow also shifts whose odd prime p divides $f(a)$; at most $O(W^5)$ per retained a, negligible against $H_1V$.
4. Of all outer-marked w for a fixed group, use only those with $X(w)\in[0.99M,2.01M]$ and $\theta(w)\in[0.9\delta,2\delta]$, as ensured by the translation. Each w belongs to at most an absolute constant number of such enlarged groups. Therefore the sum over all groups of the number of usable pairs divided by their $H_1 V$ is $O(n_I)$. The exceptional w in step 2 contribute at most $O(n_I(1+\log R)R^{-\nu/4+5u^{-4}})$ even using the trivial $H_1$ bound.

Consequently, if a loss at a target a is at most a nonnegative loss at each representing j, with that latter loss having mean at most E over the L integers of each resulting pair, its mean on I is
$$
 \le C E + O(\exp(-W^{0.07})) \tag{6}
$$
for an **absolute** C, provided losses are bounded by $W^{10}$. Indeed each retained a has $\gg H_1VL$ triples and the sums of pair weights are as in step 4. The error includes all discarded bases, endpoints and first offsets below $2R^{-\sigma}$, and we can give any loss value within the bound to undefined tests after a stop. One may use (6) for indicators too. This comparison avoids an exponential-in-degree accumulation of errors.


## 3. Bounding the new loss

At this stage set $n=\lceil X(a)\rceil$. It suffices to control $\log\gcd(n,|f(a)|)$ and $\log\gcd(n,c)$ separately. Summing over all divisors of a large resultant is too costly here. We instead charge each prime power its logarithmic weight.

**Primitive part.** If $m=\deg f\ge1$, fix a resulting pair of §2 and write $U(z)=f(w+hz)$. Its content divides $h^m$ by substituting $(x-w)/h$ and clearing $h^m$; it also divides $f(w)$. At the original a producing the pair, $f(w)\equiv f(a)\bmod h$, so by step 3 its content divides $2^J$ and $v_2(f(w))<J$. With odd leading coefficient $P_D$,
$$
 \mathcal R=\operatorname{Res}(U,P)\equiv\pm f(w)^D P_D^m\not\equiv0\pmod{2^s}.
$$
Indeed reduce the Sylvester determinant keeping its full dimensions, and use $DJ<s$. Each gcd of U and P at an integer divides $|\mathcal R|$, by the adjugate or the integral resultant Bézout identity.

Write $U_*$ for the primitive part. At a prime power $p^v$ its root fraction is
$$
 \ll m\left(L^{-1}+\min(p^{-1},p^{-v/b_m})\right),
 \qquad b_m=\binom{m+1}2.
$$
Use (5) and the elementary bound of m roots modulo p. The sum of the minima over $v\ge1$ is $\ll b_m/p$ by grouping v into blocks of length $b_m$. Thus the mean over j of $\log\gcd(|U(j)|,|P(j)|)$ is
$$
 \ll J + m L^{-1}\log|\mathcal R|
       +m b_m \sum_{p\mid\mathcal R}(\log p)/p
 \ll W^{0.11}
$$
by (3). If $U(j)=0$ or $P(j)=0$ the resultant still bounds the gcd, and both cannot vanish. Equation (6) gives the same order of magnitude for the current primitive loss. This step is empty for constant f.

**Content.** Set $B_0=R^{40u^{-4}}$. For $d=p^v\mid c$ with $d\le B_0$, divisibility of n requires $\|X(a)/d\|\le1/d$. Its proportion is $O(1/d+R^{-\nu/2})$ by the one-dimensional tent majorant from the main proof with Fourier cutoff H. For bounded d use the trivial bound. For the Fourier terms apply [mean.md §3](mean.md) with the single multiplier $l/d$, $1\le l\le H$: its proof still applies since the lower bound $1/d\ge R^{-1/(1000u)}$ fits in the leading coefficient margins, and there are no other Taylor summands at that order. The tail $O(d/H)$ is negligible. Weighted by $\log p$, these terms cost $O((1+\log W)^2)$ by (3).

For $d=p^v\mid c$ with $d>B_0$, use the marked triples. On a resulting pair, either $p^{\lceil v/2\rceil}\mid P_D$ or, after stripping the content of P, divisibility by d requires the primitive part of P to vanish modulo at least $d^{1/2}$ (a power of p). The latter case costs
$$ O\left(D(L^{-1}+d^{-1/(D(D+1))})\right) $$
in proportion by (5), negligible in (6).

To treat the former case without any independence assumption, fix the shift h. The real function $h^D\alpha_D(w)$ is monotone; its magnitude is at most $\exp(O(D))h^D R^{1/2}$ by Cauchy and its derivative has absolute value at least $\exp(-O(D))h^D R^{-1/2}$ by admissibility. Its nearest integer $P_D$ on our pairs is **nonzero** by parity. For $d_*=p^{\lceil v/2\rceil}$ there are at most $\exp(O(D))h^D R^{1/2}/d_*$ available nonzero multiples. Each can occur on at most $1+\exp(O(D))R^{1/2}/h^D$ integers w. Since $h^D\le R^{1/4}$, the count is at most $\exp(O(D))R/d_*$. Even before enforcing the other marks, summing h, dividing by $n_I H_1V$ and summing groups costs
$$
 \ll (1+\log R)\exp(O(D))R^{5u^{-4}}/d_*
 \le R^{-10u^{-4}}.
$$
Here $d_*>R^{20u^{-4}}$. This bounds the exceptional-pair contribution directly in the triple count. All large-power errors remain negligible after weighting and summing because $\log c\le W^5$. Thus the mean new loss is $O(W^{0.11})$ uniformly for every stage.

## 4. Iteration and the true denominators

For later losses transport F by (4) and apply (6) to the sum at subsequent steps. Since $r=O(1+\log\log W)$, the factor $C^r$ is at most a fixed power of $\log W$. The total tested log-gcd loss on the r-step run has mean $O(W^{0.15})$ on each initial progression. The bound $W^{10}$ needed above holds since all tested polynomial values and phases have the indicated log-size bounds and there are at most r tests. The same comparison for indicators discards offsets below $\exp(-W^{2/5})$, including zero, at any of these stages with total exceptional fraction $O(\exp(-W^{0.06}))$; at the current stage use the single-coordinate tent and (C) directly before pulling later tests back. There are $O(M^2/\log M)$ prefixes per dyadic band and $O(q/M^2)$ integer points across its progressions per prefix. Over $q^{1/10}/2\le M\le q^{1/5}$ the sum of $1/\log M$ over bands is bounded. Hence these mean estimates cost only an absolute factor on the full grid.

Combining §1, the deterministic initial-run contribution and Markov's inequality, the total accumulated log cancellation through all the tested cuts is at most $\sqrt W$ outside $O(q W^{-1/4})$ starts. This proves the first assertion of (1). On the retained set the number of ordinary steps through these cuts is $O(1+\log W)$ by the geometric growth in [the main proof](report.md). The starting ordinary root has log at most $W^{2/5}$ and the preceding product has log $O(K\log K)$. At each tested strict ordinary step n with successor m, (4) of that proof gives
$$ |2\log m-3\log n|\ll 1+W^{2/5} .$$
This bounds the change of $\log(P/m^3)$ from one step to the next. Telescoping gives $O(\sqrt W)$ in total. If $q^{1/10}$ is an integer, the root equal to Z itself is covered by the coarse steps. Now $B=qP^2/G$ and the residual immediately after m is $m^{-3}\exp(O(1+W^{2/5}))$ by its own offset bound. These prove the remaining assertions of (1).

**Limit.** A future LCM can be arbitrarily large relative to these controlled prefix quantities under the present argument. The result does not force any of the actual tails to be infinite.

