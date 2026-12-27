SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R17-O — A two-lag covering law for complete return products

**Paper result with finite certificate.** Work with the same eight-head orbit and reconstructed positive integer tail as [R16-O §§1–2](../../round16/r16-O/report.md). The phase-four values are $X_k=b_{8k+4}$, $X_{k+1}=P_4(X_k)$ for the lap of $b\mapsto b(b+a_{i+1})/a_i$, $a=(8,11,16,13,16,11,8,13)$ cyclically. U means an ordinary tail with 13-units throughout; P means eventual capture at 13. Neither existence nor exclusion of U is assumed as a conclusion.

## 1. From selected primes to all lags

For a fixed sufficiently late $k$ put $z=-X_k-11$. For $n\ge1$ write
$$
 D_{k,n}=P_4^n(z)-z=X_k+X_{k+n}+11,\quad
 L_{k,n}=D_{k,n}/13^{v_{13}(D_{k,n})},\quad
 B_{k,n}=L_{k,n}/L_{k,1}.
$$
These are positive integers, including the last quotient (see §2). Call $(k,n)$ **marked** if $B_{k,n}^{12}\ne1\pmod{2197}$.

* On P no sufficiently late cut is marked at any lag.
* On U there are arbitrarily late blocks $K$ of seven consecutive cuts such that **for every $n\ge1$ some $k\in K$ is marked at $n$ or $n+2$**. In particular some fixed cut per such block has marked lags of upper natural density at least $1/14$.
* Factor the complete stripped returns into exact prime-power return products $L_{k,n}=\prod_{m\mid n}H_{k,m}$ as below. For infinitely many **fixed** cuts $k$ on U, and for **every** finite real $Z\ge2$,
$$
  \sum_{\substack{m>1,\ P^-(m)>Z\\H_{k,m}^{12}\ne1\bmod2197}}\frac1m=\infty.       \tag{1}
$$
Here $P^-(m)$ is the least prime divisor. Thus no reciprocal-summable exceptional list of return indices, even supplemented by all multiples of a finite set of primes, explains the full products. This does not restrict the sum just to prime indices or count each prime-power layer as a new rational prime.

## 2. Factorization and P control

At 2 and 11 every $D$ is a unit by the odd inputs and the late residue 9 modulo 11. The active prime 13 is removed. For $q\notin\{2,11,13\}$ and $e\ge1$ let $d_{k,q,e}$ be the least positive return time of $z$ modulo $q^e$ under $P_4$, or infinity if there is none. All denominators are units. As soon as $z$ returns it is on a cycle, so $q^e\mid D_{k,n}$ iff $d_{k,q,e}\mid n$. Set
$$
 H_{k,m}=\prod_{q,e:\ d_{k,q,e}=m}q .
$$
This is finite as it divides $L_{k,m}$. Each exponent level contributes one copy of $q$, including when several levels return together. This proves the asserted factorization, equivalently Möbius inversion, and $B_{k,n}=\prod_{m\mid n,m>1}H_{k,m}$. No period-dependent exclusion list is used.

On P, by [R14-O §2.1, (3)](../../round14/r14-closeout/revised_O.md), $X_k$ is eventually divisible by 169 and $X_{k+1}-X_k$ by $13^3$. Hence all $D_{k,n}$ are 13-units congruent to $D_{k,1}$ modulo $13^3$. Every $B$ is 1 there. By induction over divisors, so is every $H_{k,m}$ for $m>1$.

## 3. A joint test that forces a local two-lap repetition

As in R16-O, six four-row symbols (bits, alternately coding residues $(6,9)$ and $(4,11)$) specify a unique phase-four residue modulo $13^6$. The secants on the continued disks have unit numerator and lose one digit at the single division by 13 per block. Equality for arbitrarily long strings gives equality of integers at the starts.

Compare streams $X_j$ and $Y_j=X_{j+n}$. Unlike a one-lag test, **use $Y_{j+2}$ as well**. Take an eight-bit word $u$ from $X$, ten bits $v$ from $Y$. Decode six-bit windows at offsets $0,2$ of $u$ as $x,t$, and offsets $0,4$ of $v$ as $y,y'$. For both $w=y,y'$ compare
$$
        (x+t+11)_{\rm unit}^{12},\qquad (x+w+11)_{\rm unit}^{12}
$$
modulo $13^{\max(0,\min(3,6-h,6-h'))}$, where $h,h'$ are the respective orders, truncated at six. An unknown unit is a wildcard; a test cannot reject a genuine unmarked pair. Retain edges from $(u[:-2],v[:-2])$ to $(u[2:],v[2:])$ passing both comparisons. Repeatedly drop edges with no entering edge at the source or no exiting edge at the target, simultaneously.

[Certificate](lag.py) and [independent check](../r17-redteam/audit_o.py): **12587 → 115 → 20 → 16**, stable. The 16 edges have $u=aa$ for four bits $a$ and $v=(aaa)[2:]$. If all fourteen checks at lags $n,n+2$ were unmarked on seven consecutive cuts centered at $j$, the middle edge survives three rounds by the path condition, forcing $X_j\equiv X_{j+2}\bmod169$. On U there must be arbitrarily late failures of this last congruence: otherwise the two-symbol blocks are eventually periodic of period two laps, forcing equal integers at distinct laps by the secant property. The positive orbit grows strictly at equal phase. The seven cuts around each failure therefore give the all-lag covering law. Counting $n\le T$ gives at least $T/2$ marked pairs among these seven cuts up to lag $T+2$; take a subsequence for one fixed cut.

## 4. Divergence for rough periods

Fix one such seven-cut block. Let $S$ be the union of its sets of integers $m>1$ with $H_{k,m}^{12}\not\equiv1\bmod2197$. For every $n$ some $m\in S$ divides $n$ or $n+2$, by the factorization and the covering law. Suppose for some $Z$ the reciprocal sum on the $Z$-rough part of $S$ converged. Choose a **fixed** larger $W$ making the sum for $P^-(m)>W$ less than $1/4$. Put $Q=\prod_{p\le W}p$. There is a class $a\bmod Q$ avoiding $0,-2$ at each prime (these coincide at 2). Restrict to $n\equiv a\bmod Q$. Any covering $m$ is now $W$-rough. For each such $m$, the two divisibility tests together cover at most $2T/(Qm)+2$ integers up to $T$, by coprimality. Only $m\le T+2$ enter. A set with convergent reciprocal sum has counting function $o(T)$ by cutting off a fixed initial segment then bounding by $T$ times the tail sum. Hence the cover accounts for at most $T/(2Q)+o(T)$ of $T/Q+O(1)$ integers, impossible. Fixing $Q$ before taking the limit is essential.

If every one of the seven cuts had a convergent rough sum for *some* threshold, the maximum of these seven thresholds would contradict the union result. This proves (1) at one fixed cut for all thresholds. Choose disjoint arbitrarily late blocks to get infinitely many such cuts. The density and divergence conclusions need not use the same cut.

## 5. What reaches distinct exterior primes

At a fixed cut from (1), write $d_q=d_{k,q,1}$. As $e$ increases, finite periods form a divisibility chain. The sum of reciprocals of its **distinct** members is at most $2/d_q$. Each nontrivial $H_{k,m}^{12}$ needs at least one prime $q$ with $q^{12}\not\equiv1\bmod2197$ occurring at that level. The primes with $d_q=1$ are a finite set and can contribute only a convergent sum of distinct-index weights. Thus for every $Z$,
$$
 \sum_{\substack{q\notin\{2,11,13\},\ 1<d_q<\infty,\ P^-(d_q)>Z\\ q^{12}\not\equiv1\bmod2197}}\frac1{d_q}=\infty .
$$
Here $q$ runs over **distinct primes**. Deleting the finite divisors of $2X_k+11$ does not change divergence. As in R16-O §2, the actual input and the reflected point are then distinct with the same successor, so the ordinary trajectory first enters at row $8k+5$ with exact phase-marked period $8d_q$ modulo $q$.

This is an obstruction at fixed integer inputs, not an assertion that the displayed sum must converge. In particular $d_q\le q$ goes the wrong way for such an upper bound. No bounded-prime-gap theorem is needed here. The result complements, rather than subsumes, R16's assertion restricted to prime periods. High heads and the other low words remain undecided.
