SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R32-O | Private periods must have divergent harmonic mass

Keep [R31](../../round31/r31-O/report.md)'s numbering, test pairs, and notation on any one of the five hypothetical surviving no-cancellation words of the original odd problem. Here indices in a single phase count **laps**, and $D_i(t)=b_{i+t}+b_i+c$ with $c$ the next head. For a test pair with modulus $M=p^h$ let $\mathcal R_i$ consist of the **distinct** least lap periods of $-b_i-c$ modulo private primes $q\not\equiv1\bmod M$. A private prime is outside all head primes, divides some $D_i(t)$, and does not divide $2b_i+c$. Thus it is tied to a first cycle entry one row after this cut and cannot be reused at another cut.

**Theorem.** Some pair in the word's row below has infinitely many cuts $i$ at each of which there exists an integer $d\ge1$ such that
$$
 \sum_{\substack{s\text{ squarefree},\ (s,d)=1\\ds\in\mathcal R_i}}\frac1s=\infty . \tag{1}
$$
The multiplier can depend on the cut. In particular periods supported on any fixed finite set of primes, even allowing this set to vary by cut, cannot supply these witnesses. Infinitely many primes for one period are not counted as extra weight.

|word|phase : modulus|
|---|---|
|0|6 : 121|
|1|5 : 361|
|2|6 : 361 or 4 : 841|
|3|7 : 37|
|4|4 : 1369 or 0 : 1369|

This is stronger than R31's infinitude but does not prove unbounded order at a **specified** prime, nor rule out an ordinary survivor. We change the period question in the [opening probe](candidate.md): address sparse period sets, not a uniform bound on p-parts.

## 1. A simultaneous shift lemma

Suppose (1) fails for every d at all sufficiently late listed cuts. At a clean test, $D_i(t)$ is a unit at the other head primes. Write $C_i(t)$ for its angular component modulo $M$ after removing all factors p. For **any finite list** of late clean probes $(i,t,\sigma)$ with $t>0$ and $\sigma=\pm1$, there exist arbitrarily large common shifts K satisfying
$$ C_i(K+\sigma t)=C_i(t) \tag{2} $$
for every probe. This need not hold on an entire arithmetic progression.

For each good prime power $q^a$, divisibility of $D_i(t)$ is precisely divisibility of t by a least return period, or is impossible. Indeed reflection at the first row preserves the first output and all lap polynomials are integral at q. In computing $C_i$ only primes not 1 modulo M matter. Include among a finite control set the nonprivate ones capable of appearing (divisors of $2b_i+c$) and all such divisors of $D_i(t)$. Taking K divisible by the periods through one power beyond each valuation at t, whenever these periods exist, preserves those valuations at $K+\sigma t$. This works for both signs.

Let F be the number of probes. Choose a cutoff $P>4F+2$ exceeding all t. For every probe and $d\mid t$, by convergence choose a common cutoff Y sufficiently large that the sum of the tails in (1) beyond Y over the entire list of these choices is less than $1/4$. Set $K=Lk$ where L includes the control moduli and each $L/t$ is divisible by every prime through $\max(P,Y)$. We may and do require that every prime of L divides every $L/t$ by increasing exponents. Now
$$ K+\sigma t=tZ,\qquad Z=(L/t)k+\sigma,\quad (Z,L)=1. $$
Among $1\le k\le N$, discarding nonsquarefree Z for any probe loses at most
$$ FN\sum_{\ell>P}\ell^{-2}+O_{L,F}(\sqrt N)<N/4+o(N), $$
since each prime square with prime outside L selects one class and $Z=O_L(N)$.

Any new contributing prime then has least period $r=ds$, $d\mid t$, $s\mid Z$, $s>1$ (otherwise it was already controlled). Hence s is squarefree, coprime to d and exceeds Y. For each such s, divisibility of Z removes at most $N/s+1$ possible k. The sum of the first terms is below $N/4$, and the accumulated ones are $o(N)$: a set with convergent reciprocal sum has $o(B)$ members through B, by splitting at a fixed large cutoff, and only $s=O_L(N)$ occur. The union bound is over **periods**, not primes. Remaining k give (2).

## 2. Reflection without eventual periodicity

Use the finite determining probes in R31 §§2–3. We recall precisely what is needed. A symbol at a cut is its residue modulo M, equivalently the initial letter mod p and the next post-division letter for $h=2$; for word 3 it is just the initial letter. Cleanliness and the regular menus are as in R31. The directed collision argument there uses only local residue comparisons, not repetition, to give a finite earlier probe set distinguishing all sufficiently late symbols:

* On words 0,1 and 3 use the indicated phase. A deterministic periodic itinerary is already impossible by repeated loss of a digit. In the two-opposite-letter case with a constant next block letter, include the two probes with different one-lap successors.
* On word 2 use phase 6 if distinguished; otherwise the restricted phase-2 alphabet in R31 makes phase 4 clean at 29 and distinguishable. On word 4 use phase 4 unless phase 0 is constant modulo 37, when phase 0 itself is clean and reads both digits directly.

Take all determining probes after the cutoff in §1. For any finite segment of sufficiently late symbols, include the probes to each of its positions with positive sign in (2). The shifted segment then repeats exactly. For any sufficiently late i, take such a segment starting at i long enough to force
$$ b_{i+K}\equiv b_i\bmod p^{v_p(D_i(1))+h}. $$
This requires only finitely many symbols: each regular block loses one digit forward, hence gains one when comparing backwards. For word 2 at 19 the phase-2 letters determine subsequent full laps there; from phase 6 to phase 2 there is a regular single division. Include **also** $(i+1,1,-1)$ in this same application of (2). Then
$$
 C_{i+1}(1)=C_{i+1}(K-1)
 =\operatorname{ang}_{p^h}(b_{i+K}+b_{i+1}+c)=C_i(1).
$$
So the adjacent colour is constant on the tail. The sign and the common shift matter: we never assumed actual negative lags, or periodicity from sparse support.

## 3. A finite adjacent-colour certificate

Let $J=p^e$ where e is the number of dividing factors in a lap (one on word 3 and word 2 at 19; two otherwise). For a consecutive symbol pair $(a,b)$ the input residue $T(a,b)\bmod JM$ is unique if possible: lift a through e extra digits and require the next lap to give b modulo M. The first symbol fixes the regular branches through the lap. This works also when only one factor is lost from two observed digits: incompatible pairs must be discarded.

At fixed unit colour C form the graph of symbol pairs with edges $(a,b)\to(b,f)$ only when
$$
 T(a,b)+T(b,f)+c\equiv C p^j\pmod{\min(JM,Mp^j)}
$$
for some $0\le j\le h+e$, using j equal to $h+e$ to allow zero modulo JM. Equivalently strip the observed p-order and compare all available digits up to h. This is a necessary test, not a claim of lifting an arbitrary path.

[Forward enumeration](walk.py) computes transitive closure and keeps only edges whose head reaches the tail. [Independent backward lifting](../r32-redteam/audit_o.py) generates compatible inputs by successive inverse digits and enumerates simple cycles directly. The counts below sum the recurrent vertices over colours in the last column.

|word, phase|symbols|pairs|recurrent coloured vertices|
|---|---:|---:|---:|
|0,6|8|64|64|
|1,5|24|576|576|
|2,6|16|128|64|
|2,4|4|16|16|
|3,7|10|100|100|
|4,4|8|64|64|
|4,0|8|64|64|

In every case **every edge on a cycle goes to the reversed pair**. An infinite path in a fixed finite graph eventually uses only such edges, hence the symbols have eventual period dividing two. The regular digit loss then forces two distinct increasing integer inputs to agree at every p-adic precision, impossible. This contradicts the assumed convergence and proves (1).

**Boundary.** This does not convert harmonic divergence into a density, specify a witness progression, or give an upper bound on the supply from a genuine orbit. No conclusion on the high-numerator branch follows.

## 4. Upgrade: density one for multiples after removing d

In fact the same conclusion holds with (1) replaced by:

> For every fixed W, the squarefree $s>1$ with all prime factors above W, $(s,d)=1$ and $ds\in\mathcal R_i$ divide a set of positive integers of natural density one. Finite sublists suffice to get arbitrarily close to one.

This is about multiples of s, not the periods themselves. Unlike [R22](../../round22/r22-O/report.md), the congruence precision is fixed in advance, but we do not prescribe the cuts and may have to remove d. [R23](../../round23/r23-O/report.md) on prime lags does not impose the same fixed non-1 residue on the witness prime.

Here is the stronger form of §1, adapting [R21 §2](../../round21/r21-O/report.md) to several different linear forms. Use independent prime orders with tails $\Pr(V_\ell\ge a)=\ell^{-a}$. Model divisibility probabilities are limits of finite-union densities. Suppose the upgrade fails at every sufficiently late candidate cut for every d. For each of the finitely many choices $(i,d)$ in §1 we may choose W so large that even the list of **all** W-rough $s>1$ with $ds\in\mathcal R_i$ has positive model miss probability. Indeed failure of the squarefree claim gives a positive model miss at some cutoff (model probability one gives the claimed finite approximants). At larger W the loss from permitting nonsquarefree members is at most $\sum_{\ell>W}\ell^{-2}$. Increase W commonly past the control prime factors, twice the number of probes, all t and all nonzero differences between the signed offsets.

Take L supported on primes through W and divisible enough for the controls and so every $A=L/t$ contains all primes through W. Each $Z=Ak+\sigma$ is automatically W-rough. To get (2), suffice it that each form avoids the associated lists, since a new prime would give $ds$ with $d\mid t$ and $s\mid Z$, $s>1$. Merge lists for identical forms. Their model miss probabilities remain positive by positive correlation of decreasing events, first on finite approximants and then by limits. For any prime above W the remaining r distinct forms have distinct roots modulo that prime, since the signed offsets are distinct and L is a unit there.

For finite sublists, simultaneous avoidance by k has a natural density bounded below by a fixed positive number independent of the truncation. To see this compare with r independent model vectors at each relevant prime. On the all-zero pattern the likelihood ratio is $(1-r/\ell)/(1-1/\ell)^r=1-O_r(\ell^{-2})$; on a single positive coordinate it is $(1-1/\ell)^{1-r}\ge1$, also for capped orders. Other patterns are forbidden. The product of the lower factors is positive. In the independent model the probability of no collision is bounded below by a positive product (loss at most $\binom r2/\ell^2$ for large primes). It is positively correlated with missing all finite lists by coordinatewise monotonicity, as in R21. The independent list miss probability is at least the product of the positive full-list misses. CRT proves the bound.

Finally sample k with weights $k^{-u}/\zeta(u)$, $u\downarrow1$. For each finite truncation, periodic-set probabilities tend to natural densities. For a **single** model list the limsup mass of the difference between the full multiples and finite multiples under these weights is at most the difference of the two model probabilities, by domination of the prime order tails $\ell^{-au}\le\ell^{-a}$ on the full list. For $Z=Ak+\sigma$ the corresponding limsup is at most $(A+1)^2$ times that bound: the map is injective and $Z\le(A+1)k$ for $1<u\le2$. L is fixed before truncation. Exhausting the lists thus makes the total tail error arbitrarily small, contradicting any failure of simultaneous avoidance for all sufficiently large k. This proves the stronger shift lemma, and §§2–3 apply unchanged. The density assertion implies (1) by a union bound after raising W.
