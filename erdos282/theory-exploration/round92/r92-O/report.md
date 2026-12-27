SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R92-O | Sharp word growth, exact ordinary denominator classes

We count actual n-row fresh reduced odd greedy segments. Fix an initial head A above one and a set S of K odd primes; the reduced numerators must exceed one and use only primes in S and possibly two. A word lists the $n+1$ heads and n cancellation factors, not the digits. All logarithms below are natural.

**Theorem.**

* For $K\ge2$ the number of different words with square cancellation factors is at most
$$
             \exp\!\left(\frac{K-2}{2}\,n\log n+O_{K,A}(n)\right).
$$
No lower growth bound is required. With at most F nonsquare factors, add $(3F/2)\log n$ to the exponent.
* For every $K\ge3$ some fixed S and A achieve the leading term with $O(n)$ error, using **only unit fees**. For $K\ge4$ they can do so with every ratio in any given interval $(\rho,2)$ for fixed $1<\rho<2$, choosing A sufficiently large. One can instead require the ratios to tend uniformly to two, with $o(n\log n)$ error.
* For the four-prime template of [R91-O](../../round91/r91-O/report.md) with explicit congruence restrictions, and its K-prime extension here, we also count **all** ordinary starting denominators producing a fixed word. For even $m\ge2$, $n=2m+1$ rows, write $P=\prod_{j<n}x_j$ with $x_j$ the j-th head. Above $3A$ there are exactly
$$
                 \boxed{12\cdot 2^{(K+1)m}\text{ classes modulo }14P}  \tag{1}
$$
of such denominators, not just an exhibited nonempty class. The count gives two-sided interval estimates for ordinary starts in §5.

This is finite-prefix growth. Many ordinary inputs at every length, even in each sufficiently long interval, do not give one ordinary input valid at all lengths.

## 1. Support cost on adjacent heads

Set $h_j=\lfloor\log_2 x_j\rfloor$ and let $s_j$ be the number of different prime factors of $x_j$, **including** two. Set
$$
              d_j=\max(0,s_j-1-\mathbf1_{\{v_2(x_j)=1\}}) .
$$
In particular a head 2 has cost zero. With fixed support, exact dyadic type (odd, order one, or order at least two) and height bin, the number of possible values is at most $(h_0+n+2)^{d_j}$: choose all but one free exponent; the bin ratio two leaves at most one choice for the last. For a head 2 the value is fixed.

Consecutive supports are disjoint, so ordinarily $d_j+d_{j+1}\le K-1$. To address passages through 2 set $e_j=d_j$ except when $j<n$, $x_{j+1}=2$ and $d_j>0$, in which case set $e_j=d_j-1$. At any interior pair with square fees on the three incident rows,
$$
                            e_j+e_{j+1}\le K-2.                       \tag{2}
$$
If the even head has order one and exceeds two this is immediate. If it is divisible by four and the two supports partition all $K+1$ primes, orient the four heads as even, odd, even, odd with the tested pair in the middle. Each outer head's support is then contained in that of the middle head of the same parity. This violates [R88-O §1](../../round88/r88-O/report.md). For a pair entering 2 the definition of e saves a dimension if needed. A pair leaving 2 must have next head 3, also of cost zero.

The number of height-bin words is at most exponential in n for fixed A. Indeed $b_j=h_j+1-h_{j+1}\ge0$ and $\sum b_j\le h_0+n$. At a step entering 2 one has $b_j=h_j$. The extra factor $h_j+2$ for the exponent omitted in $e_j$ thus costs only $\exp(O_A(n))$ in total. Supports and types also cost only exponentially many choices.

The number of fee words is at most $(2^n A)^2(\sum_{g\ge1}g^{-2})^n$, by $\prod g_i<2^n A$ and summing the inverse-square weights. At most $3F$ interior pairs can fail the square-fee hypothesis. Summing (2), allowing these and the two endpoint pairs to have cost $K-1$, gives
$$
                2\sum_{j=0}^n e_j\le (K-2)n+3F+O(K).
$$
Using $h_0+n+2$ for each of these exponent choices proves the upper bound. It also bounds the leading exponent for any collection with endpoint gain $2^{n-o(n)}$, as then $F=o(n)$ by the product inequality.

## 2. Filling the exponent dimensions

An elementary count will be useful. For s distinct fixed primes, with the s exponents independently constrained to fixed positive arithmetic progressions, the number of products in $(T,wT)$ is at least $c_w(\log T)^{s-1}$ for any fixed $w>1$ and all sufficiently large T, provided $s\ge2$. Choose $s-2$ exponents independently so that each prime-power log is between $(\log T)/(4s)$ and $(\log T)/(2s)$. For the two remaining factors the two log steps have irrational ratio. A fixed finite block of multiples of the first step modulo the second has circular gaps less than $\log w$ (the elementary pigeonhole argument in R91-O §2). The same holds on every translate of that block. Varying the first exponent over disjoint blocks in a range of length proportional to $\log T$, with both remaining exponents kept positive, gives the last linear factor. Unique factorization separates the choices.

For $K=3$ use the fixed first head and word template of [R88-O §5](../../round88/r88-O/report.md). At level u, each of P,Q there belongs to an interval of fixed ratio and has two positive exponent choices subject to fixed residues. For every u the allowed exponent classes are nonempty by that report. Adding multiples of 12 independently to both exponents for P, or of 10 for Q, preserves their required residues and odd exponent. The finitely many possible classes give a uniform positive constant in the elementary count. Thus each of the two odd positions per four rows has at least $c u$ choices for large u, independently. The construction there realizes **each** of these finite words. Multiplication gives $\frac12 n\log n+O(n)$ for the logarithm of the count, using a fixed choice on any incomplete last group of four rows.

Now let $K\ge4$. Start with the R91-O four-prime template and adjoin $K-4$ distinct primes congruent to 1 modulo 56, collectively denoted by E. Such primes are plentiful even by the following elementary argument. For t a multiple of 56 and all previously chosen primes, a prime dividing
$$
 (t^{28}+1)/(t^4+1)=t^{24}-t^{20}+t^{16}-t^{12}+t^8-t^4+1
$$
does not divide t. Its order for t is 8 or 56. In the former case $t^4=-1$ modulo that prime, making the displayed quotient congruent to 7, impossible since $7\mid t$. Thus the order is 56.

Start with odd $X_0$, then $Y_0,X_1,Y_1,\ldots$. Use the following **restricted template** throughout:
$$
 \begin{array}{ll}
 X_i=3^{2+10a}5^{5+10b}\displaystyle\prod_{p\in E}p^{20e_p} & (i\text{ even}),\\[2pt]
 X_i=3^{2+2a}11^{1+2b}\displaystyle\prod_{p\in E}p^{20e_p} & (i\text{ odd}),\\[2pt]
 Y_i=2^{c_i+20a}7^{d_i+20b},\quad
 (c_i,d_i)= (4,8),(3,6),(4,3),(3,11),(4,18),(3,16),(4,13),(3,1)
       &\text{cyclically}.
 \end{array}
$$
Here $a,b\ge0,\ e_p\ge1$ are chosen anew at each position. At the old primes the required residue conditions are unchanged, including $X_i=9\bmod11$ for even i and $X_i=\pm1\bmod5$ for odd i. At each added prime p the odd heads vanish, and $-Y_i Y_{i+1}$ is a unit square since $-1,2,7$ are all squares there by reciprocity. Thus the same local inverse chains are available. Below we count all their branches.

With any fixed $1<\rho<2$ the count at a next head y in $(\rho x,2x)$ is $\gg (\log x)^{s-1}$ where $s=K-2$ on odd heads and $s=2$ on even heads. Choose A sufficiently large to start. Since $\log x$ grows at least linearly in the row index, multiplying over the rows gives the claimed lower exponent with $O(n)$ error. One may require the ratios to tend to two by taking the intervals $(2-1/(k+1),2)$ for successive k, increasing k sufficiently slowly. More precisely for each k wait until the uniform lower size threshold for all its phases is reached even with the lower growth factor $3/2$, and until the minimum lower-count constant over the phases is at least $1/\log(j+2)$ at the current index j. Take increasing finite switch indices meeting these requirements. This loses at most $O(n\log\log(n+3))$ in the log count. Every odd and even phase can always be extended; to realize arbitrary prefix lengths one may extend to the lengths of (1) and then restrict.

## 3. Removing the extra critical branch

Consider now any fixed word in the restricted template satisfying $0<x_{j+1}<2x_j$, through $Y_m$ with m even and positive. At each odd support prime p, an ordinary unit-fee realization requires the denominator to be a p-unit up to and including the last p-head, because denominators multiply by integer digits and the last p-head must be reduced. Use
$$
                       b(b+y)=x b'                                  \tag{3}
$$
on each row $x\to y$.

At a p-head a prescribed output determines a unique unit residue of b, beginning with $b=-y\bmod p$, a simple root. For the gaps between p-heads at 5 and 11 divide all residues by $Y_i$ as in R91-O §3. For i even at 5 and i odd at 11 the relevant five heads are
$$
    1,\ t=X_{i+1}/Y_i,\ k=Y_{i+1}/Y_i,\ 0,\ l=Y_{i+2}/Y_i .
$$
The first three inverse rows require
$$
              w=s(s+t),\quad z=w(w+k)/t,\quad z^2=-kl ,
$$
with $s,w,z\ne0$. Direct substitution gives all possible roots:
$$
 \begin{array}{c|ccc|c|c}
 p&t&k&l&\text{simple s}&\text{critical s}\\\hline
 5&1&2&3&1,3&2\\
 5&4&2&3&2,4&3\\
 5&2&3&3&1,2&4\\
 5&3&3&3&3,4&1\\
 11&2&1&-1&3,6&-\\
 11&9&1&-1&5,8&-
 \end{array}
$$
Here critical means at least one derivative is zero along the gap. All critical cases in the table have $2s+t=0$ at the first row.

In fact **none of those critical residues lifts even one more digit**. Use unscaled variables at five. If $2b+X_{i+1}=0\bmod5$ at $Y_i$, completing the square forces the following two denominators modulo 25 to be
$$
              w_*=-X_{i+1}^2/(4Y_i),\qquad z_*=w_*(w_*+Y_{i+1})/X_{i+1}.
$$
As $25\mid X_{i+2}$ the next test is $z_*^2+Y_{i+1}Y_{i+2}=0\bmod25$. But the cyclic Y residues modulo 25 are
$$
                      16,17,13,19,9,8,12,6.
$$
For the four even i and each of the ten possible lifts of $X_{i+1}=\pm1\bmod5$, the left side is **5** modulo 25, as checked by [census.py](census.py). These are forty small integer substitutions. This obstruction uses both the higher-power residue and the hypothesis on the exponents of five. A calculation using only simple roots without this exclusion would give a lower bound, not an exact census.

## 4. Exact ordinary census

For each odd prime p and a terminal p-unit requirement only if $p\mid x_n$, count admissible initial residues modulo $p^{\sum_{j<n}v_p(x_j)+[p\mid x_n]}$. At the terminal position use all p-units modulo p if required, otherwise the single unrestricted class modulo one. Go backwards on (3): if the output depth is d and $q=v_p(x)$, solve the congruence modulo $p^{d+q}$. At a p-head the unit solution begins at $-y\bmod p$ and is unique even if $d=0$. On gaps of nonzero heads all the simple inverse chains above lift with exactly one choice per simple chain for each fixed target; the target at the zero head has the required residue because it has an outgoing row. After the last p-head no restriction is required at this p. Distinct target classes have disjoint preimages, as division by x loses at most q digits. This proves the following factors:

* At 3 and at each of the $K-4$ added primes every X is a p-head. The m intervening Y's give two simple roots each as $-Y_iY_{i+1}$ is square (at 3 the Y residues alternate). Count $2^m$ at each prime.
* At 5 the $m/2$ full gaps give $2^{m/2}$ by §3.
* At 11 the $m/2-1$ full gaps give two each. The initial partial gap $X_0,Y_0,X_1,Y_1$ reduces to $9,1,0,-1$. The initial unit inputs satisfy $(b(b+1)/9)^2=1\bmod11$, giving the four simple possibilities $1,4,6,9$. Count $2^{m/2+1}$.
* At 7 the last $X_m\to Y_m$ has six possible unit inputs modulo seven since its output is only required to be a unit there. The preceding m rows at $X_i$ each give two simple roots using $-X_i X_{i+1}$ square at 7. Count $6\cdot2^m$.

At two take terminal depth one with the odd class. The last $X_m\to Y_m$ is automatic on odd inputs. A row $Y_i\to X_{i+1}$ has a unique odd inverse per prescribed output class, by its odd derivative, and it adds $v_2(Y_i)$ digits. The input residue there is $-X_{i+1}\bmod8$. On the previous row $X_i\to Y_i$, (3) is a square-root test for a number $1\bmod8$, using $X_iX_{i+1}=7\bmod8$. At every depth at least three this gives exactly four roots (two pairs separated by half the modulus; exactly one in each pair lifts, with two lifts). Thus the dyadic count is $4^m$.

The product modulus is $14P$ since $x_n=Y_m$ has support $2,7$. The product count is
$$
             2^{m(K-3)}2^{m/2}2^{m/2+1}(6\cdot2^m)4^m
                       =12\cdot2^{(K+1)m}.
$$
These congruences are sufficient as well. For any positive representative above $3A$, every needed input is a unit at its head primes, so (3) gives divisibility of $b+y$ by x at the full required powers. The odd input and output denominators force the integer digit $(b+y)/x$ to be odd. The required unit condition at every next head ensures no reduction. There are no other head primes, and the raw gap selects the least permissible digit. Freshness persists. This proves (1) with density $(6/7)2^{(K+1)m}/P$.

## 5. Counting actual denominators in each interval

Fix $1<\lambda<2$, choose $1<w<\min(\lambda,2/\lambda)$ and a sufficiently large fixed initial A in the template. Require
$$
                     A\lambda^j\le x_j<w A\lambda^j .
$$
Every adjacent ratio is then strictly between one and two. As in §2 the number of template words is $\exp(((K-2)/2)n\log n+O(n))$; this time the intervals are predetermined by the index. For $n=2m+1$ as above put
$$
                    B_n=\left\lceil14(wA)^n\lambda^{n(n-1)/2}\right\rceil.
$$
For **every** interval of $B_n$ consecutive integers entirely above $3A$, the number of starting denominators giving one of these words with unit fees is
$$
                   \exp\!\left(\tfrac{K-2}{2}n\log n+O(n)\right).
$$
Indeed $B_n/(14P)$ is at least one and at most $w^n+1$. By (1) each word contributes at least its full residue count and at most $(w^n+2)$ times that count. Distinct words are disjoint for a fixed start by determinism. This estimate is for the stated restricted template, not all S-supported denominators. In particular the relative density in these intervals tends to zero.

## 6. Tests

[census.py](census.py) first checks all residues needed to remove the critical cases. It then lists **all** local inverse roots one digit at a time, not pruning critical residues, and replays every CRT representative of two five-row examples. The four-prime example yields $16,4,2,24,4$ choices at $2,3,5,7,11$ respectively, hence 12288 ordinary starts in one period. Adding 113 gives four additional choices and 49152 starts. These finite examples check the count, not the asymptotic lower multiplication. The exact position and size of a finite-word cylinder do not determine whether its nested continuation has any positive ordinary integer.

