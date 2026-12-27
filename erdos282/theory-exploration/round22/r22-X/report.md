SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R22-X | How much inert cancellation can be used more than once?

This addresses the overlap of the [R21-X](../../round21/r21-X/report.md) recovery constraints across successive states. The arithmetic in §§1–2 is unconditional on any finite strict trajectory. No subspace theorem, rank bound, or hypothesis about prime distribution is needed there.

## 1. A denominator with a local square test

Use $R_i=a_i/b_i>0$ reduced, $R_{i+1}=R_i-1/n_i^2>0$, and
$$
 d_i=(b_i,n_i^2),\quad k_i=\operatorname{lcm}(b_i,n_i^2)/b_{i+1},
 \quad h_i^2=n_i^2-1/R_i.
$$
Here $k_i\mid d_i$ and $d_i k_i=a_i h_i^2/a_{i+1}$. Indeed writing $b_i=dB,n_i^2=dN$ gives $H=a_iN-B$ coprime to $BN$, and $a_{i+1}=H/k_i$, $k_i=(H,n_i^2)$.

Fix **any subset** $I$ of primes $p\equiv3\bmod4$. Use $[u]_I$ for the part of a positive integer supported on $I$. At $p$ write $B=v_p(b_i)$, $r=2v_p(n_i)$ and $f=v_p(k_i)$. Call a state usable at $p$ when $B>0$ is even and $p^B R_i$ reduces to a nonzero square modulo $p$. Set
$$
 L_i=\prod_{p\in I:\ \text{usable}}p^B,\qquad
 C_i=\prod_{\substack{p\in I:\ B=r>0,\ f=0\\\text{not usable before, usable after}}}p^B .
$$

**Theorem.** For every strict block $u\le i<v$,
$$
 L_v\prod_{i=u}^{v-1}[k_i]_I
 \ \mid\ L_u\prod_{i=u}^{v-1} C_i,\qquad
 C_i\mid d_i/k_i .                                                   \tag{1}
$$
A prime in $C_i$ forces $[R_i]\ne[R_{i+1}]$ in the rational square-class group. At this prime the order does **not** decrease on the transition which creates usability.

Proof prime by prime. If $r<B$, the denominator order and its leading unit stay unchanged. If $r>B$, the new order is $r$ with leading unit minus a nonzero square, a nonsquare for this $p$. No usable order can be created by such a rise. If $B=r=0$ both weights vanish. At $B=r>0$ a drop $f>0$ requires the old leading unit to equal the unit square from the debit. Thus the old state is usable, and the new usable exponent is at most $B-f$. A tie without drop creates usable weight only in the case counted in $C_i$; there $p^B\parallel d_i$ and $f=0$. This proves the one-step divisibility, which telescopes. In that last case the two states have equal order but opposite square characters, so their quotient cannot be a rational square.

In particular many successive payments from the same prime cannot each claim the same earlier cancellation-free tie at full value. This is a **divisibility across times**, not a sum of separate existence statements for previous roots.

## 2. Archimedean budget and a local consequence

Multiply the first divisibility with the second:
$$
 L_v\prod_{i=u}^{v-1} k_i[k_i]_I\ \mid\ L_u\prod_{i=u}^{v-1} d_i .
$$
At strict greedy steps $n_i-1<R_i^{-1/2}<n_i$ this gives
$$
 L_v \prod_{i=u}^{v-1} k_i^2[k_i]_I
 \ \le\ L_u\frac{a_u}{a_v}\prod_{i=u}^{v-1}h_i^2
 \ <\ L_u\frac{a_u}{a_v}\prod_{i=u}^{v-1}2n_i .                    \tag{2}
$$
Thus the logarithm of an inert cancellation occurs with weight **three** instead of two. This is a bound on products over the block, not a single-state bound without the input term.

More locally, take $v=i+1$ in (1). At a prime dividing $k_i$ no $C_i$ is available **at that prime**. Hence
$$ [k_i]_I\mid L_{i-t}\prod_{j=i-t}^{i-1} C_j .                       \tag{3} $$
One can intersect every factor on the right with $[k_i]_I$ by gcd and retain divisibility. In particular, if $[k_i]_I\ge n_i^\delta$ and $b_{i-t}\le n_i^{\delta/2}$, some earlier $j$ in this window has
$$ (C_j,[k_i]_I)\ge n_i^{\delta/(2t)}.                               \tag{4} $$
Here $n_j$ and $n_i$ both contain the square root of that common divisor when it is square. For multiple payments use (1), not independent copies of (3): at a prime common to several of them their **sum of exponents** is charged. A nonpaying transition can cover several smaller payments.

## 3. What follows on the R20 branch

Assume a hypothetical infinite rational square trajectory with $a_i=n_i^{o(1)}$ and bounded total remainder class rank. Fix a finite prime set $S$ containing 2 and the supports of a finite basis of those classes. Put $\epsilon=10^{-20}$ and $I=\{p\equiv3\bmod4:p\notin S\}$. By [R20-X §§5–6](../../round20/r20-X/report.md), every sufficiently late eleven-state block contains an $i$ with $k_i^{(S)}>n_i^{\epsilon/2}$. Here all outside orders of $k_i$ are even. By [R19-X (2)](../../round19/r19-X/report.md), $b_{i-160}\le n_i^{\epsilon/8}$ eventually. At such a position one of the following holds:

* The part of $k_i$ outside $S$ at primes $1\bmod4$ exceeds $n_i^{\epsilon/4}$. R21-X §1 restricted to those primes then predicts a modulus $DK>n_i^{3\epsilon/16}$ from the previous 160 roots alone, with at most $2^{\omega(K)}$ classes for the particular divisor pair. This follows by keeping $K>n_i^{\epsilon/8}$ and $D^2$ a multiple of $K$; the finite reconstruction proof permits deleting any other primes.
* There is a genuine square-class change at $j\in[i-160,i-1]$ with $(C_j,[k_i]_I)>n_i^{\epsilon/2560}$. In particular $(n_i,n_j)$ has an inert part exceeding $n_i^{\epsilon/5120}$, and **at these same primes** the change at $j$ used no cancellation. This follows from (3)–(4) with strict input inequality.

Thus in any long region with no class changes, large split cancellations are forced at least once per eleven states beyond the 160-state buffer. There is no assertion that the two alternatives are mutually exclusive. In the absence of many split cancellations the required nonsquare-to-square switches are located at particular earlier indices and can be tested against a single shared supply via (1).

**Unresolved.** This does not rule out an infinite supply of fresh switches or of split primes. The factor $L_u$ cannot be thrown away for arbitrary blocks, and the bounded-rank input does not apply to all putative counterexamples.
