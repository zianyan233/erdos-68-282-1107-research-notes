SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R37-X | Pass the first sparse cell on the original grid

Fix the original square greedy problem on $I=[1/20,1/12]$. For each integer $q\to\infty$ use **all** $a/q\in I$ in lowest terms, with equal weights. Write $n_i=\lceil R_i^{-1/2}\rceil$, $R_0=a/q$, $R_{i+1}=R_i-1/n_i^2$ while $R_i>0$. All roots are distinct and increasing, starting at 4 or 5. Let J be the first index with $n_J>q^{1/3}$, and put
$$ n=n_{J-1},\quad m=n_J,\quad r=n_{J+1},\quad
 P=\prod_{i=0}^J n_i,\qquad R_{J+1}=A/B\quad\text{reduced}. $$

**Theorem.** With probability tending to one, these indices exist and $R_{J+1}>0$. In probability,
$$
 m=n^{3/2+o(1)},\quad q^{1/3}<m\le q^{1/2+o(1)},\quad
 r=m^{3/2+o(1)},\quad P=m^{3+o(1)},
$$
$$
 \boxed{\quad G:=qP^2/B=q^{o(1)},\qquad B=q m^{6+o(1)},\qquad A=q m^{3+o(1)} .\quad} \tag{1}
$$
Also $J-\log_{3/2}\log q$ is bounded in probability. The $o(1)$ assertions mean convergence within each fixed exponent tolerance, not a simultaneous rate for every tolerance. The result includes prime, prime power and arbitrary composite q.

This is not iteration of a box estimate on an unverified input distribution. The prefix length grows, and the last subtraction tested is at a root whose ordinary cell has width $O(m^{-3})$ at or below grid scale. We work one step earlier and use a phase on the **original** arithmetic grid. Compare the different two-step box in [R36](../../round36/r36-X/report.md).

**Implication for every possible terminating continuation of such a start.** If L is the lcm of the subsequent roots starting at r, then $B\mid L^2$, so
$$ Q_* P\mid GL,\qquad Q_*=\prod_{p^e\parallel q}p^{\lceil e/2\rceil} .$$
Indeed $qP^2\mid G L^2$ implies $qP^2\mid (GL)^2$. Thus the tail must recover $\ge Q_* m^{3-o(1)}$ in lcm, with exact divisibility, not just a magnitude requirement. In particular for prime q this costs at least $q m^{3-o(1)}$. This does not rule out recovery late in a long tail; no upper bound on L is being assumed.

## 1. Weight of the prefixes and the thin boundary band

A prefix ending in root N has a residual interval within $[0,\Delta_N)$, where
$$ \Delta_N=(N-1)^{-2}-N^{-2}=2N^{-3}(1+O(1/N))<4N^{-3} .$$
Each prefix defines an interval by intersection of translated digit intervals, with possibly clipped ends. Since the next root exceeds $N^{3/2}/2$ and is strictly larger, the product of roots through N is $O(N^3(\log N)^{O(1)})$. Indeed the number of terms is $O(1+\log\log N)$ by iteration from the first root at least 5 (or separately at 4), and each backward log is at most $2/3$ times the following log plus $O(1)$.

Let $W(N)$ count possible root words ending at N, over all lengths. A predecessor j must satisfy $\Delta_j>1/N^2$, so $j\le 2^{1/3}N^{2/3}+O(1)$. We claim
$$ W(N)\ll N^2/(\log N+2) .\tag{2}$$
For $N>5$ bound $W(N)$ by the sum of the predecessor counts. Put $Y=2^{1/3}N^{2/3}+O(1)$ at this upper cutoff. By integrating the increasing summand (or differentiating the expansion),
$$
 \sum_{4\le j\le Y}\frac{j^2}{\log j+2}
 =\frac{Y^3}3\left(\frac1{\log Y+2}+\frac1{3(\log Y+2)^2}
 +O((\log Y)^{-3})\right)
 =\frac{N^2}{\log N+3+(\log 2-1)/2+O(1/\log N)}.
$$
The shift is strictly larger than 2. This proves (2) by induction after increasing the constant for small N. In particular the total number of words up to N is $O(N^3/\log N)$, not merely $N^{3+o(1)}$.

For any interval of length Z in the integer a coordinate, the reduced count is at most
$$ 2Z\varphi(q)/q+\exp(O((\log\log q)^2)) .\tag{3}$$
Here are elementary details for composite q. For $w=\omega(q)\ll\log q$, use inclusion-exclusion through an even order $k=20\log\log q+O(1)$, which gives an upper bound by the alternating binomial identity. The endpoint cost is $O((1+w)^{k+1})$. The excess in the length coefficient over the full product is bounded by $(\sum_{p\mid q}1/p)^{k+1}/(k+1)!$ by the next, lower, truncation. The sum is at most $\log\log q+O(1)$ by harmonic comparison. Also $q/\varphi(q)\ll\sqrt{\log q}$ by bounding the product with the factor for 2 and those for the first w odd integers starting at 3 (take logs). The truncation error is therefore negligible. Over the full interval I the reduced count is $\varphi(q)/30+O(2^w)\sim\varphi(q)/30$ by ordinary inclusion-exclusion.

Fix $0<\delta<1/24$ and put $U=q^{1/3-\delta}$. The fraction of starts ever having a root in $(U,q^{1/3}]$ is
$$ O(\delta)+o(1) \tag{4}$$
with absolute constant. Up to $V=q^{1/3}\exp(-(\log\log q)^3)$ use (3) per word with $Z=q\Delta_N$. The length sum divided by $\varphi(q)$ costs $O(\sum_{U<N\le V}1/(N\log N))=O(\delta)+o(1)$ and the endpoint errors total $o(\varphi(q))$ by (2). From V to $q^{1/3}$ count even nonreduced grid points by $q\Delta_N+1$. Their number is $O(q(1+(\log\log q)^3)/\log q)=o(\varphi(q))$. No assumption that the last subcritical prefix has many points is needed.

## 2. A phase estimate on a fixed prefix

Fix a small constant $0<\eta<\delta$, and work first with $q^\eta\le N\le U$. Take $0<\epsilon<\delta$. For every occurrence of such a root, S denotes the residual after it, m' the following root and $D$ the square of the product of all roots through N. Outside a power-saving number of grid points, simultaneously at **every** such occurrence,
$$
 S\ge N^{-3-\epsilon},\qquad
 m'-S^{-1/2}\ge N^{-\epsilon},\qquad (m',qD)<N^\epsilon .\tag{5}
$$
All constants and savings here can depend on the three fixed parameters. To discard small S (including zero), sum $qN^{-3-\epsilon}+1$ over prefixes using (2): this is $O(q^{1-\eta\epsilon}+q^{1-3\delta})$.

On a remaining dyadic interval $S\asymp Y$, let $T=qY\gg q^{2\delta}$. Within the prefix $S=a/q-C$ with C its exact sum. For the rounding test use the phase $f=S^{-1/2}$ and the arc $\|f\|\le N^{-\epsilon}$. For an overlap failure take a divisor $d\mid qD$ at least $N^\epsilon$, use $f=S^{-1/2}/d$ and $\|f\|\le 1/d$ since $d\mid m'$. There are $q^{o(1)}$ candidate divisors per word by the product bound. Write $d=1$ for the rounding test. The phase scale is $F=Y^{-1/2}/d\ll q^{1/2}$ and the derivatives in a satisfy
$$ |f^{(j)}|\asymp_j F/T^j\quad (j\ge1). $$

If $F<q^\delta$, count monotonically by the first derivative. An arc radius R costs $O((1+F)(1+RT/F))$. For the overlap test $R/F=\sqrt Y$ and $R\le q^{-\eta\epsilon}$; for rounding $F\gg1$ and $R\le q^{-\eta\epsilon}$. This gives $O(Tq^{-\kappa})$ for some fixed $\kappa>0$, including phases of scale below one.

If $F\ge q^\delta$, choose a fixed integer $k\ge4$ with $1/k<\delta$. At frequency $1\le h\le q^\rho$, $0<\rho<1/4$, let $G'=hF$, $H=\lfloor T(G')^{-1/k}\rfloor$. Uniformly $H\gg q^\delta$, $H\le T$. The exponential sum normalized by T, on any subinterval, has absolute value M satisfying
$$ M^{2^{k-2}}\ll_k H^{-1}+(G')^{1/k}/T+(G')^{-1/k}\ll_k q^{-\delta/k} .$$
To verify this, use the translated Cauchy estimate of [R35 §2](../../round35/r35-X/report.md) $k-2$ times, each time squaring the mean bound by Cauchy. The remaining normalized sums are averaged over positive shifts $r_i<H$. Their phase has second derivative of constant sign, size $\lambda\asymp_k G'\prod r_i/T^k$ by integration. The direct second derivative bound $O_k(\sqrt\lambda+1/(T\sqrt\lambda))$ averages to the last two terms using the means of $\sqrt{r_i}$ and $1/\sqrt{r_i}$. All intersections may be shorter than T. The proof of the second derivative bound in R35 uses only the derivative size, sign and interval length upper bound.

Choose $\rho<\eta\epsilon$ also. The normalized squared geometric sum of length $\lfloor q^\rho\rfloor$ is bounded below by a positive constant on the target arc, by the sine formula. Expansion therefore gives $O(Tq^{-\kappa})$ for a possibly smaller fixed $\kappa>0$. Summing over divisors, Y and words is legitimate since $\sum_Y T\ll q N^{-3}$ for each word and $\sum W(N)N^{-3}\ll1+\log\log q$ up to U. This proves (5) without independence, also when the actual cylinder is clipped.

## 3. Accounting on one orbit

Discard additionally all starts whose residual after any root $N<q^\eta$ is below $q^{-4\eta}$, including zero. The cost by (2) is $O(q^{1-\eta}+q^{3\eta})$. Thus the first root at least $q^\eta$ exists and is at most $2q^{2\eta}$. In conjunction with (4),(5), the orbit reaches m from a predecessor n in the tested range, with no skipped test between this entrance and n. Indeed termination at any tested root is excluded and the roots strictly increase. The same tests exclude termination at m. They imply
$$ \log m'=\tfrac32\log N+O(\epsilon\log N+1),\qquad
 \log r=\tfrac32\log m+O(\epsilon\log m+1) $$
where the second bound uses $R_{J+1}=(m-x)(m+x)/(m^2x^2)$ with $x=S^{-1/2}$ at N=n. Summing the first relation through n telescopes to $\log P=3\log m+O((\epsilon+\eta)\log q+\log\log q)$ by the product bound for the initial part.

For each subtraction of $1/w^2$ from a reduced fraction $A'/B'$ the factor cancelled from $B'w^2$ is at most $(w,B')^4$: for $L=A'w^2-B'$ the gcd is $(L,w^4)=(L,(B')^2)$ as in [R36 §1](../../round36/r36-X/report.md). Before the tests apply, charge at most four times the sum of the logs of roots through the entrance root, $O(\eta\log q+\log\log q)$. Thereafter every following root through m costs at most $4\epsilon\log N$ by (5), since the current denominator divides $qD$. The product of all cancellations is G. This gives $\log G=O((\epsilon+\eta)\log q+\log\log q)$ and hence (1) after taking q large at fixed parameters, then making $\delta,\eta,\epsilon$ arbitrarily small. No uniform power saving through the band (4) is claimed.

## 4. Length of the prefix

The deterministic upper bound $J\le\log_{3/2}\log q+O(1)$ on reaching m follows from the growth lower bound through n. For the reverse bound outside a set of arbitrarily small relative size, fix a small $\delta$ and a large fixed $N_0$. For $N_0\le N\le U$ remove every word occurrence with $S<N^{-3}(\log N)^{-2}$. By (2),(3) the cost relative to $\varphi(q)$ is $O((\log N_0)^{-2})+o(1)$. For the finitely many smaller words discard $S<\xi$, at cost $O_{N_0}(\xi)+o(1)$. Outside these and (4), up to m we have for $L_i=\log n_i$,
$$ L_{i+1}\le(3/2)L_i+O_{N_0,\xi}(1+\log L_i). $$
First this gives $L_i\le C^{i+1}$ with fixed C, then division by $(3/2)^{i+1}$ and summation gives $L_J\ll_{N_0,\xi}(3/2)^J$. Since $L_J>(\log q)/3$, the lower bound follows by choosing $\delta$, then $N_0$, then $\xi$. This is tightness in probability, not a deterministic lower bound for every start.

[Prefix recurrence](words.py) · [original grid](grid.py) · [review](../r37-redteam/audit_x.py). The continuation can still recover its denominator at arbitrarily high roots; controlling those exact recoveries remains open.
