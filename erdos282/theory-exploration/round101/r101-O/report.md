SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R101-O | A square-root exponential envelope at every prime, without a head restriction

Let A be a fixed fresh head above one on the original odd greedy iteration. For n positive rows before termination write $x_i,b_i$ for the reduced head and denominator, $r_i=g_i x_{i+1}$ for the raw gap, and
$$
                     W_{p,i}=v_p(2b_i+r_i).
$$
No restriction on head support, trajectory height, fee size, or frequency of losses is made in this report.

**Ordinary integer result.** Put $R=2^n A$, $K=4(1+\log_2 R)$ and $L_n=(2A)^{2n}2^{n(n-1)}$. For $n\ge1$ and integer $T\ge2$, outside at most
$$
                     2^n L_n\bigl(R+3B\,2^{-T}\bigr)                       \tag{1}
$$
initial denominators in **any** interval of B consecutive integers, every fresh surviving n-row prefix satisfies
$$
   \boxed{\displaystyle
           \sum_{i<n} W_{p,i}\ \le\
                4\exp(1)\,n\,\max(K,T+1)\,2^{\sqrt{2n}}
                              \quad\text{for every prime }p\le R .}         \tag{2}
$$
This includes all primes of the heads, fees and raw gaps of the prefix. For example for fixed A, $T=3n^2$ and $B\ge2^{3n^2}$ the exceptional fraction is at most $2^{-2n^2+O_A(n)}$; the bound in (2) is $O_A(n^3 2^{\sqrt{2n}})$. The same estimate with no $R$ term applies to **product Haar probability** of an exception, replacing B by one and allowing all primes with no upper cutoff. Thus almost surely (2) with $T=3n^2$ holds eventually simultaneously for all primes.

**Single-place strengthening.** At each fixed p the initial p-adic coordinates outside a set of Hausdorff dimension zero obey (2) with $T=3n^2$ for all sufficiently large n, **simultaneously over all possible label lists**. Even a relaxation testing the recurrence at p only suffices.

**Deterministic implication.** An ordinary trajectory exceeding (2) at any particular p (not necessarily $p\le R$) must have a close approximation of its initial denominator by a preimage of a critical center, specified precisely in §2. The preimages have uniformly bounded conjugates, are algebraic integers after multiplication by two, and are all outside the positive real ray. This implication and the envelope are elementary. The coefficient $\sqrt2$ is sharp for the two abstract inequalities used, not claimed sharp for actual greedy paths.

These results control anomalous concentrations of powers of an individual prime in the derivative numerators. An exceptional initial coordinate may be an ordinary integer. Even universal validity of (2) would not itself prove termination.

## 1. Root proximity measures fresh precision, not the whole derivative order

On a row use
$$
      0<r_i<2x_i,\quad (r_i,x_i)=1,\quad
      b_{i+1}=b_i(b_i+r_i)/(x_i g_i),\qquad g_i=\gcd(r_i,b_i^2) .            \tag{3}
$$
Fix a numerical label list with $x_0=A$, each input head above one, $g_i\ge1$ and $r_i=g_i x_{i+1}$ obeying the indicated size and coprimality requirements. Let $F_i$ denote composition of the first i maps in (3), starting with $F_0(Y)=Y$, and put
$$
                        P_i(Y)=2F_i(Y)+r_i .
$$
Its degree is $2^i$. For $b=b_0$ with no exact center on this prefix, the chain rule gives
$$
 \begin{split}
 E_{p,i}
   &:=v_p(P_i(b))-v_p(P_i'(b))\\
   &=W_{p,i}+\sum_{j<i}\bigl(v_p(x_j g_j)-W_{p,j}\bigr)-v_p(2).
 \end{split}                                                               \tag{4}
$$
Over the algebraic closure with the p-adic valuation,
$$
         \frac{P_i'(b)}{P_i(b)}=\sum_{\alpha:\,P_i(\alpha)=0}
                                 \frac{1}{b-\alpha}
$$
with multiplicity. The nonarchimedean triangle inequality implies there is a root with
$$
                          v_p(b-\alpha)\ge E_{p,i}.                         \tag{5}
$$
This is a **one-sided** statement; no separation bound between the roots or simple-root lifting is needed. In particular $E_{p,i}\ge T$ costs at most $2^i$ classes modulo $p^T$ for b. Each disk about an algebraic center intersects $\mathbb Z_p$ in at most one class, by comparing two points to the center. Include exact roots in the same cover, considering the earliest such occurrence.

The preimages are also restricted at the ordinary place. At the terminal center $-\frac12 r_i$ the absolute value is below $x_i$, and twice the center is integral. At any inverse step $z(z+r_j)=x_j g_j u$ with $|u|\le4x_{j+1}$,
$$
                 |z|\le\frac{r_j+\sqrt{r_j^2+16x_j r_j}}2<4x_j.
$$
Also $2z$ solves a monic equation with coefficients $2r_j,-4x_jg_j u$, both algebraic integers if $2u$ is one. Thus $2\alpha$ is integral and $|\alpha|<4A$ at **every** complex embedding. A nonnegative real point cannot reach the negative center by (3). In fact $\Re\alpha<2A$: for a first inverse step, $\Re z\ge2x_j$ would imply $|z(z+r_j)|/(x_j r_j)>4$ when $0<r_j<2x_j$. The bound for $i=0$ is immediate.

## 2. Pairwise spacing and the logarithmic budget

The second ingredient is the squared comparison of [R10-O §5](../../round10/r10-O/report.md). For $0\le i<j<n$ start the orbit of the critical center by
$$
                 U=-r_i^2,\quad V=4x_i g_i
$$
at time $i+1$. For every later step $t<j$ replace
$$
                 (U,V)\longmapsto (U(U+r_t V),\,x_t g_t V^2).
$$
Then
$$
                     \min(2W_{p,i}, W_{p,j})\le v_p(2U+r_j V).             \tag{6}
$$
Indeed $V b_{i+1}-U=(2b_i+r_i)^2$ initially, and the difference at each step is multiplied by $V b_t+U+r_t V$. This argument works for any local integral trajectory, without canceling any factors. The integer $2U+r_j V$ is nonzero: take a prime of $x_i>1$. At that prime $U/V$ starts with negative order (at most $-3$ at two) and the order at least doubles in magnitude after every subsequent division. It cannot equal $-r_j/2$.

With $M=\max(2,|U|,V)$ one has $M_{\rm initial}\le4R^2$ and $M_{\rm next}\le2R^2 M^2$. Bounding the last expression in (6) by $\log_2((2+R)M)$ therefore gives
$$
                        \min(W_{p,i}, W_{p,j})\le K\,2^{j-i}.               \tag{7}
$$

**Budget lemma.** Let $w_0,\ldots,w_{n-1}\ge0$ satisfy (7) with the w's in place of W, and suppose $w_i\le H+\sum_{j<i}w_j$ with $H\ge K>0$. Then
$$
                           \sum_{i<n}w_i \le 4\exp(1)\, nH 2^{\sqrt{2n}} .
                                                                            \tag{8}
$$
To prove it, set $S_i=H+\sum_{j<i}w_j$. The factor $S_{i+1}/S_i$ is at most two. Call a row large when $w_i\ge S_i/n$, with the large positions $i_1<\cdots<i_m$. All other factors together are at most $(1+1/n)^n\le\exp(1)$. Thus
$$
  L:=\log_2(S_n/(\exp(1)nH))\le m,\qquad
       S_{i_r}\ge S_n/(\exp(1)2^{m-r+1}).
$$
For $1\le r<m$ both entries in the pair $i_r,i_{r+1}$ are at least $S_{i_r}/n\ge H 2^{L-(m-r+1)}$. Consequently (7) implies
$$
                n\ge\sum_{k=2}^{m}(L-k)_+\ge (L-2)_+^2/2 ,
$$
where the second inequality integrates the decreasing positive part on $[2,\infty)$. This proves (8).

For sharpness in this abstract lemma set $H=K=1$ and put $w_{j(j+1)/2}=2^{j-1}$ for $1\le j\le m$, all other entries zero, ending immediately after the final nonzero term. Each such term doubles $S_i$, and the spacing to the next term is $j+1$, more than required by (7). Thus $\log_2 S_n=m=\sqrt{2n}+O(1)$. No greedy realization is claimed.

Apply (8) with $w_i=W_{p,i}$ and $H=\max(K,T+1)$. If $E_{p,i}<T$ at every row, (4) gives the required bound for $w_i$ by the preceding sum. Thus a failure of (2) requires (5) with precision at least T at some $i<n$ (or an exact root). In particular if for an individual input the sum along an unbounded sequence of n is at least $2^{(\sqrt2+\epsilon)\sqrt n}$ for fixed $\epsilon>0$, then at those n for large n one can take $T=\lfloor 2^{\epsilon\sqrt n/2}\rfloor$. At a fixed p and with no exact center, the witness indices must go to infinity. This is an ordinary-input necessity, not a Haar assertion.

## 3. Union over words and primes

At step i, $x_i\le2^i A$ and specifying $r_i,g_i$ determines the next head. Even counting each independently up to $2^{i+1}A$ gives at most $L_n$ numerical words of length n. Thus all roots of all $P_i$ for these words and $0\le i<n$ cost at most $2^n L_n$ classes per prime at precision T. Each class contributes at most $B/p^T+1$ ordinary integers in I. Use
$$
             \sum_p p^{-T}\le2^{-T}+\int_2^\infty u^{-T}\,du\le3\cdot 2^{-T}
$$
to conclude (1).

For product Haar measure on the initial prime coordinates, include all primes and charge each such class by $p^{-T}$. The resulting upper bound on the event of an exception at n is $3\cdot 2^n L_n 2^{-T}$. This is for unconditioned product Haar measure, intersected with validity of the initial state if required; a fixed initial restriction of positive measure costs a constant factor. With $T=3n^2$ the sum converges. For a single p, at this same threshold the sum of the s-powers of the cover diameters is bounded by
$$
                         \sum_n 2^n L_n p^{-3s n^2}.
$$
This only converges automatically for sufficiently large s. To obtain dimension zero without weakening (2), one more step is needed.


Instead remove the limsup of root covers at horizon j with threshold $\lceil j^{5/2}\rceil$, using **all** possible words at each such horizon. The diameter sums converge for every positive s. Remove also the countable set of exact roots. At each remaining initial coordinate the simultaneous implication for all possible prefixes is
$$
              W_{p,i}\le c+(i+1)^{5/2}+\sum_{k<i}W_{p,k}                    \tag{9}
$$
for a fixed finite c depending on that coordinate and A. Indeed apply (4)–(5) at horizon $i+1$ for all sufficiently large i; the finitely many earlier indices have finite menus and no exact root.

Here is why the larger fresh budget in (9) still gives the eventual bound (2) with $T=3n^2$. Put $l=\lfloor n^{2/3}\rfloor$ and $H=K+c+l^{5/2}$, enlarging c to be positive. Use $S_i=H+\sum_{j<i} W_{p,j}$. Through the first l rows the factors are at most two. If $S_l\ge n^6$, every later factor is at most $2+2n^{-7/2}$ for large n by (9). The product of the extra factors relative to two is less than two. In §2 use the same large-row test; $S_{i_r}\ge S_n/(2\exp(1)2^{m-r+1})$ now holds, and the same sum gives $S_n\le8\exp(1)nH2^{\sqrt{2n}}$. Here $H=o(n^2)$, sufficient for (2).

If $S_l<n^6$, apply (8) to the suffix of length $n-l$ with initial budget $n^7$ and the same pair bound K; the fresh costs plus the entire preceding sum fit. This gives
$$
           \sum_{i<n}W_{p,i}\le n^6+4\exp(1)(n-l)n^7 2^{\sqrt{2(n-l)}} .
$$
The saving in the exponent is of order $n^{1/6}$ and dominates all fixed polynomial factors. This proves the claimed dimension-zero exception for the same $T=3n^2$ as in the Haar conclusion.


## 4. Verification and boundary

Run **python3 -B check.py**. Independent unnormalized coefficient expansion and formal differentiation on 8,485 ordinary starts test 24,110 polynomial and chain identities, including 5,998 nonunit fees. The squared-center divisibilities pass on all 29,477 available pairs. At precision two, 2,829 nonempty label/prime menus gave maximum observed class counts $1,2,4,4,6$ at degrees $1,2,4,8,16$ respectively. The triangular abstract examples were also checked through $m=128$.

The per-prime envelope counts digits, **not** the sum of their log weights over primes. A large moving prime can contribute substantial log weight with a single digit. The ordinary interval result is finite-horizon and most useful on intervals long compared with $2^{n^2}$. In particular replacing B by a single fixed starting denominator would not give a useful test; there is no inference from the Hausdorff assertion that any specific ordinary input is generic.
