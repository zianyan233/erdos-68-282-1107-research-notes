SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R18-O | Simultaneous prime first returns at many fixed cuts

**Internal paper argument, conditional on survival of the indicated head word, not on a prime tuples conjecture.** Use [R16-O §§1–4](../../round16/r16-O/report.md) and the U/P distinction there. The question is whether the eight-head ordinary tail $a=(8,11,16,13,16,11,8,13)$, $b_{i+1}=b_i(b_i+a_{i+1})/a_i$ can continue forever. Let $X_k=b_{8k+4}$,
$D_{k,n}=X_k+X_{k+n}+11$, $L_{k,n}=D_{k,n}/13^{v_{13}(D_{k,n})}$, $B_{k,p}=L_{k,p}/L_{k,1}$. A hit means $B_{k,p}^{12}\not\equiv1\bmod 13^5$. Set $M=13^5$.

## 1. Quantifiers

On U there is an absolute integer $h$ and an increasing sequence of **fixed** cuts $k_1,k_2,\ldots$, starting arbitrarily late, with the following property. For every $r\ge1$, on a common sequence of dyadic scales $T\to\infty$ (eventually for this $r$), at least
$$
 c_r T/(\log T)^h
$$
distinct primes $T\le p<2T$, $p\equiv1\bmod M$, hit **every one** of the first $r$ cuts. The $c_r>0$ need not be uniform. This gives exponent of convergence 1 for each such finite intersection of prime periods: the sum of $p^{-\sigma}$ diverges for every $\sigma<1$, with no assertion at 1. For every sufficiently large such $p$ these hits require at least $r$ different exterior primes, first entering at different rows, each with exact phase-marked period $8p$. On P sufficiently late cuts give no hits for these prime lags.

There is also an all-large-scales version with a **finite menu** of cuts depending on $r$: at least $c'_r T/(\log T)^h$ primes each hit at least $r$ members, not necessarily the same members. Neither version assumes that an individual prime works at infinitely many cuts. R17's reciprocal divergence for general rough indices does not give these simultaneous prime-index bounds.

## 2. Prime input with constants independent of the number of cuts

Apply [J. Maynard, Dense clusters of primes in subsets, Hypothesis 1 and Theorem 3.1](https://arxiv.org/pdf/1405.2593#page=2) with $\alpha=1,\theta=1/3,B=1$, positive integers and all primes. Fix a sufficiently large **constant** $h$, put $F=h!$, and take the $h$ forms
$$
 L_j(n)=Mn+1+MFj,\qquad 1\le j\le h.
$$
They are admissible: for primes at most $h$ the shifts coincide and at primes dividing $M$ the values are 1; for larger primes not dividing $M$ at most $h$ classes are forbidden. The coefficient and size limits eventually hold. The two integer conditions follow by counting residue classes. For the prime condition each allowed class modulo $q$ gives a reduced class modulo $Mq$, in a fixed shifted interval of size $Mx$. The expected share is $\phi(M)/\phi(Mq)$. Bombieri–Vinogradov with any fixed logarithmic saving applies since $Mq\le Mx^{1/3}$; replacing the main term by the actual total divided by $\phi(Mq)/\phi(M)$ costs at most the fixed-modulus PNT error times $O_M(\log x)$ on summing (use $\sum_{q\le y}1/\phi(q)\ll\log(2y)$). Thus Hypothesis 1 holds even with the fixed $100h^2$ saving. The normalized prime density tends to 1 in the theorem's units, so $\delta=1/2$ works. Choose $h$ once so $C^{-1}\delta\log h\ge2$ and all lower bounds on $h$ hold.

Consequently $\gg x/(\log x)^h$ integers in $[x,2x)$ yield two primes. Take $x=\lceil T/M\rceil$; omit $O_h(1)$ inputs at the upper end to fit in $[T,2T)$. Choose one pair per successful input by a deterministic rule. A prime appears at most $h$ times since its form index determines $n$. All differences belong to the **fixed finite** set $\mathcal D=\{MF,2MF,\ldots,(h-1)MF\}$. This is not a lower bound for a preassigned gap.

## 3. Paying for the same period repeatedly

At any fixed difference $d\in\mathcal D$ there are arbitrarily late centers $k$ with
$X_{k+1}\ne X_{k+d+1}\bmod 13^6$.
Otherwise the six-symbol coding is eventually periodic at distance $d$; unit secants losing one digit per four rows give equality of two positive integers to every precision, impossible by strict real growth at equal phases. By the [R16 five-test certificate](../../round16/r16-O/probe.py), five nonhits centered at $k$ for lag $p+d$ identify $X_{k+1}$ with $X_{k+p+d}$ modulo $13^6$. Five centered at $k+d$ for lag $p$ identify $X_{k+d+1}$ with the same value. Hence at least one endpoint of every such prime pair pays a hit among these ten tests.

Form infinitely many ordered finite groups $G_1,G_2,\ldots$ of cuts, each containing such a ten-test set for **each** $d$. Require each new set to start after all earlier sets end, possible since $\mathcal D$ is finite and witnesses are arbitrarily late. For any pair each group has at least one endpoint hit. On the first $2r-1$ groups one endpoint therefore hits at least $r$ different groups. Prime multiplicity at most $h$ proves the all-large-scales version.

For the stronger fixed-prefix conclusion, order the pairs within each dyadic scale by input, with multiplicity. For **each** group record one hit deterministically by its endpoint label (left/right) and actual cut, a finite alphabet per group. At each scale descend a tree, choosing the most frequent next symbol among the rows retained so far, breaking ties deterministically. A prefix of length $j$ keeps at least a fraction $\prod_{\ell\le j}(2|G_\ell|)^{-1}$ of all pairs. Pass to an infinite subsequence of scales on which the first symbol agrees, then a nested infinite subsequence for the second, and so on; take an increasing diagonal. On the limiting branch one endpoint label occurs infinitely often. Keep just its cuts in order. For every fixed $r$, take the prefix ending at its $r$th occurrence. Along the diagonal that prefix eventually agrees, so all retained pairs give the **same endpoint per pair** hitting those $r$ prescribed cuts. Divide the count by $h$ for repetitions. Nothing is asserted about the rate of stabilization.

## 4. Exterior primes and boundaries

For fixed cuts and sufficiently large $p$, R16-O §2 gives exact cancellation of inherited factors at each cut. Briefly, reflect at $z=-X_k-11$. The eight-row map sends $z$ to the successor of $X_k$, so $D_{k,p}$ is a return difference. For an exterior prime $q$ dividing $D_{k,1}$ the geometric derivative sum modulo $q$ is nonzero for primes $p>q$; hence its valuation does not increase. The primes 2 and 11 are units on the late tail, and 13 was stripped. Remaining prime divisors have least lap period $p$, hence $q\ge p$, and $p>2X_k+11$ separates the reflected point and the actual point modulo $q$. Since a cycle has a unique periodic predecessor, the actual point first enters at the next row. Every hit needs at least one prime with $q^{12}\not\equiv1\bmod M$; a given $q$ cannot have different first-entry rows or different exact periods on the same phase-marked orbit. The finite-cut threshold is taken **after** fixing the prefix.

The missing opposite inequality concerns the frequency of simultaneous first entries for one genuine integer orbit. Counting primes up to $2T$ is not an upper bound for contributing $q$; it is the periods $p$ that lie in that range. Other words and high heads are untouched.
