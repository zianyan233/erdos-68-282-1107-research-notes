<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# R5-O · What two overlapping carry measurements recover

[PROVED — PAPER] **Main result (§3).** Six future slots suffice to test a preceding row. Use two balanced integer combinations of those slots, with zero coefficient on the row under test. Compare their predicted carries from two consecutive cuts, to total precision six (three digits beyond the cube). Together with multiplicative transport, this forces the exact additive row at sufficiently large height relative to the local heads and fees. On a bounded alphabet one can instead use two actual pair collisions on the full history, at total precision five (§4). This is an inverse result: the hypotheses do not test any singleton or assume the additive row.

[PROVED — PAPER] **Two different limits.** On index 5 the gcd of adjacent normalized carries, away from four primes, is exactly the good part of a quadratic in the starting denominator. It persists in every subsequent such carry of the run and usually has nearly twice the bit length of the starting denominator (§5). But an infinite integer construction with a single initial pair, exact multiplicative transport and correct gcd fees passes the R4 balanced cubic tests, including inverse decoding in range, without being greedy (§6). It even matches balanced jets through degree four at the installation of each new prime power. Reanchoring at the next cut matters.

[OPEN] This does not settle HighExclusion or Erdős #282. Recovering a row which a genuine path already satisfies is not a contradiction. No infinite rational Odd Greedy witness is produced.

## 1. Objects and precision

[PROVED — PAPER] Work at a fresh cut with reduced remainder $a_i/b_i$, odd $b_i$, $x_i=b_i/a_i>3$. The least odd integer $n_i\ge x_i$ is unused. An infinite distinct-choice trajectory reaches this situation: a positive limiting remainder, or perpetual blocking once the threshold is large, would force a divergent tail of consecutive odd reciprocals. After a fresh $n_i\ge5$ the next positive threshold exceeds $n_i(n_i-2)/2>n_i$. Only positive-to-positive rows are included; head one terminates. Write
$$
 d_i=a_i n_i-b_i=g_i a_{i+1},\qquad
 g_i=\gcd(d_i,b_i n_i)=\gcd(d_i,b_i^2),\qquad
 b_{i+1}=b_i n_i/g_i,\quad 0<d_i<2a_i .
$$
For the second gcd multiply by the unit $a_i$ modulo $d_i$. Write $s_i=d_i/a_i$, $c_i=1/s_i$ and use **$w$** for relation weights, not $c$. Then
$$
 n_i=s_i+x_i,\qquad x_{i+1}=f_i(x_i),\qquad f_i(X)=X+c_i X^2.
$$
In a proposed transport system (§§3,6), $d_i=g_i a_{i+1}$ is a **label**, not assumed equal to $a_i n_i-b_i$.

[PROVED — PAPER] Use R4-O §1 for $I=[k,k+t)$ and $I^-$ omitting the last slot:
$$
 B=b_k,\quad M_h=\operatorname{lcm}_{h\le u\le k} b_u,\quad
 F=\operatorname{lcm}_{i\in I^-}g_i,\quad j=(B,F),\quad D=B/j,\quad J_h=M_h/D .
$$
For all $h\le k$, $(M_h/B)^2\mid\prod_{h\le i<k}g_i$ and $J_h\mid\operatorname{lcm}_{h\le i<k+t-1} g_i$. Indeed at unequal input orders subtraction retains the larger; a drop from $e$ to $e'$ requires a tie and costs $2e-e'$ in the fee. Start at each prime's own past maximum; a first drop from it already pays at least that maximum. Also $\prod_{u\le i<v}g_i\,a_v<2^{v-u}a_u$ for $u<v$. Spending is not necessarily erasure.

[PROVED — PAPER] **Theorem 1 (all digits of the quotient).** Put $P_k=X$, $P_{i+1}=P_i+c_iP_i^2$, $p_{i,m}=[X^m]P_i$. This is a finite polynomial of degree $2^{i-k}$, not a small-real-argument approximation. With sums over $k\le q<i$,
$$
 p_{i,1}=1,\quad p_{i,2}=\alpha_i=\sum c_q,\quad
 p_{i,3}=\beta_i=\alpha_i^2-\sum c_q^2,\quad
 p_{i,4}=\gamma_i=\sum c_q(\alpha_q^2+2\beta_q).
$$
Indeed the increment of coefficient $m$ is $c_i\sum_{u=1}^{m-1}p_{i,u}p_{i,m-u}$; at degree three this is $2c_i\alpha_i$. Thus the proposed cubic term is correct. Every coefficient of degree $m$ is homogeneous of degree $m-1$ in the $c_q$ with nonnegative integral coefficients.

Write $A_m(w)=\sum_i w_i p_{i,m}$, $S(w)=\sum_i w_i n_i$. Balance means $w\cdot 1=w\cdot s=w\cdot\alpha=0$, equivalently zero weight, $U$ and $V$ in R4 ($U_i=Hs_i,V_i=L\alpha_i$ for the common head and gap lcms). For balanced $w$,
$$
 Q_k(w)=S(w)/D^3\in\mathbb Z,\qquad
 \boxed{\displaystyle Q_k(w)\equiv
 \sum_{m=3}^{u+2}D^{m-3}(j/a_k)^m A_m(w)\pmod {D^u}}\quad(u\ge1). \tag{1}
$$
In particular the first digit is $(j/a_k)^3 A_3$; the next truncation adds $D(j/a_k)^4 A_4$, not a separately rounded quartic digit. For $p\mid D$, put $e=v_p(B)$, $f=v_p(F)<e$. At every increment $v_p(d_i)=v_p(g_i)\le f$ by the square gcd, so $v_p(n_i)=v_p(d_i)$ and $v_p(b_{i+1})=e$ by induction. Hence all heads in $I$ are units there. Each degree-$m$ term has order at least $me-(m-1)f=m v_p(D)+f$. This proves (1) in rationals after cancellation at the primes of $D$. It also proves $Q_k$ is divisible by the part of $j$ supported on $D$. No inverse of a paid prime is used.

[PROVED — PAPER] **Full history, including lost primes.** $D$ does not depend on $h$. A full simultaneous return modulo all $b_v^3$, $h\le v\le k$, is exactly $J_h^3\mid Q_k$. More generally $M_h^{3+u}\mid S$ iff $J_h^{3+u}D^u\mid Q_k$. For an exact residue algorithm even at lost primes, form $T_m=(j/a_k)^m A_m$ and let $E$ clear the denominators of all $T_m$ through the polynomial degree. For any common target modulus $N$ compute
$$
 Q_k\bmod N=\left(\sum_{m\ge3} D^{m-3} E T_m\bmod EN\right)/E
$$
using the nonnegative remainder. This is exact by the polynomial identity, not a short truncation claim off $D$. Use the lcm of the requested moduli or any common multiple, then reduce. The largest need not suffice: if $Q\equiv0\bmod7$ and $Q\equiv4\bmod5$, reducing modulo 7 then modulo 5 gives 0 instead of 4; do not multiply dependent tests. In particular (1) alone cannot be promoted to the full cubes. At $D=1$ it is empty.

## 2. The graded lattices and their images

[PROVED — PAPER] Set $\mathcal L_1=\ker_{\mathbb Z}(1,s)$, $\mathcal L_r=\mathcal L_1\cap\bigcap_{m=2}^r\ker A_m$. Thus $\mathcal L_2$ is balanced. Here $\ker_{\mathbb Z}(1,s)$ means the common kernel of the two rows. These are saturated kernels; a strict grade costs one rank, **not** finite index. For $w\in\mathcal L_{r-1}$, $r\ge3$, $S/D^r$ is integral with residue $T_r$ modulo $D$. In particular if $A_r\ne0$,
$$
 \gcd(S/D^r,D)=\gcd(\operatorname{num} T_r,D). \tag{2}
$$
Here $\operatorname{num} T_r$ denotes the numerator in lowest terms. For a whole grade take the gcd over an integral basis. If that gcd with $D$ is $d$, the kernel of the next modular test inside $\mathcal L_{r-1}$ has index $D/d$: its image is the subgroup generated by these residues. For $u$ digits use the same rule with (1) shifted to start at $r$, and $D^u$. This is a single cyclic image, not one independent index per prime or per history. A full cubic return costs at most $J_h^3$ in index inside $\mathcal L_2$.

[PROVED — PAPER] At fixed width and fixed degree the heights of all entries, of cleared minors and of basic integer null vectors are polynomial in the maximum head and fee (clear the finitely many denominators and use cofactors). Thus at sufficiently late cuts on one fixed path a small nonzero leading coefficient cannot disappear modulo $D$: $\log B\gg 2^k$ by $x_k\ge2(x_0/2)^{2^k}$, while $a_i\le 2^i a_0$ and $g_i<2a_i$. This holds also for weights of size $\exp(O(k))$. Iterating (2) on this range decodes successive exact zeros from successive extra powers. R4-O (3) decodes only phase and clock; higher-digit visibility uses (2) and these height bounds. In particular a fixed-width probe of exact order three with weight height $\exp(O(k))$ has $\gcd(Q_k,M_0)\le J_0|\operatorname{num} T_3|=\exp(O(k))$ (use the product budget also for the past). Its carry cannot absorb a substantial logarithmic fraction of the old denominator. For a fixed number of such probes the same holds for their product. There is no such bound independent of the number of probes by this argument.

[PROVED — PAPER] For two balanced probes $v,w$, $T_3(v)Q_k(w)-T_3(w)Q_k(v)$ vanishes modulo $D$; modulo $D^2$ it equals $D(T_3(v)T_4(w)-T_3(w)T_4(v))$. A difference of equal-leading probes can therefore move up exactly one grade. An integer dependency among weights is inherited by the carries. Conversely any nonzero combination of fixed width and weight height $\exp(O(k))$ has nonzero ordinary sum eventually: the largest differing slot dominates since $n_{i+1}/n_i>(n_i-2)/2$. For weights bounded by $C$, last nonzero slot $l$, the discrepancy from $w_l n_l/D^3$ in $Q_k$ is at most $Ct n_{l-1}/D^3$ when $l>k$. Positivity of $p_{i,m}$ does not prescribe the sign for arbitrary signed weights. There is no argument from these linear relations to a fee overrun.

### A rank lemma independent of greediness

[PROVED — PAPER] **Lemma.** For any positive real $c_i$, any $q$ increasing observation slots give strictly positive determinant on columns $p_1,\ldots,p_q$ (slots as rows). In particular $\mathcal L_r$ for rational data has rank $t-\min(t,r)$ or one less, according as $s$ belongs to the span of the first $r$ columns or not.

**Proof.** Write $H_i$ for the coefficient row of $P_i^2$, starting at degree 2. Substitution $X\mapsto X+cX^2$ on powers has matrix
$$
 T(c)_{m,j}={m\choose j-m}c^{j-m}\quad(m\ge2,\ m\le j\le2m),
$$
zero elsewhere. Its minors are nonnegative: row and column scaling reduces to counts of east and northeast paths from $(-m,m)$ to $(0,j)$. In the determinant expansion intersecting families cancel by swapping tails at the first intersection (fix an ordering and tie break); disjoint paths must preserve height order. The minor on rows $2,\ldots,q+1$ and columns $3,\ldots,q+2$ is positive by taking a single rise at the last step on each path.

Now $H_i=e_2 T(c_{i-1})\cdots T(c_k)$, in that order. All minors of the stacked $H_i$ are nonnegative by induction on the available length: omit the initial slot and factor the common rightmost matrix, using Cauchy–Binet; if the initial row is present expand along $e_2$ first (zero unless degree 2 is selected). Finite truncation at the largest column suffices. On the first $q$ columns $2,\ldots,q+1$ strict positivity propagates by the positive diagonal minor if the initial slot is omitted, and by the one-rise minor of size $q-1$ after expansion if it is present. The one-row base is immediate. Finally consecutive selected $P$ differences are positive sums of $H_i$ on ordered disjoint intervals, with weights $c_i$. Subtract preceding rows, expand along degree one and use multilinearity. This proves the lemma.

[PROVED — PAPER] On six slots at most one of grades $3,4,5$ can fail to increase rank after adjoining $1,s,\alpha$: without $s$ all increase, and one extra column can consume at most one increase. Thus there are two probes, each vanishing through the preceding grade but not its own, of orders $r<m$ in $\{3,4,5\}$. Choose them by rational elimination, clearing denominators. Their orders are coprime. No assumption of generic rank or ambient primitivity is needed.

## 3. Multiplicative transport tested by two overlapping windows

[PROVED — PAPER] **Theorem 2 (inverse test).** Take positive integer data $a,b,g,n$ with $d_i=g_i a_{i+1}$, $b_{i+1}=b_i n_i/g_i$. Do **not** assume $n_i=x_i+s_i$, the greedy rule, or even the gcd rule. Use a suffix starting at $k+1$ with two balanced probes of the orders just described, and pad each by zero at $k$ for the outer window. Their orders are unchanged: substituting $f_k(X)$ for $X$ preserves the leading term, and the phase sum is zero. Let $D,D'$ be the two R4 quotients with the same right endpoint and put
$$
 B=b_k,\quad a=a_k,\quad d=d_k,\quad \ell=B/\gcd(D,D'),\quad
 Z=a n_k,\quad W=B+d,\quad \delta=Z-W .
$$
Suppose for each probe the sum of the **same future integers** agrees with its polynomial prediction truncated below degree $N$ at both starts, modulo $D^N$ and $(D')^N$ respectively, as in (1) before division by the cube. Use $N=6$, or $N=5$ for orders $3,4$. The conclusion is
$$
 B^2\mid g_* K_2\delta . \tag{3}
$$
Here are computable constants. For each order $v=r,m$ write $A_{v,q}$ for its suffix coefficients. Choose an integer $E_v>0$ clearing $A_{v,q}/(ad)^q$ for $v\le q<N$, and $t_v=|E_v A_{v,v}/(ad)^v|$. Let $h=r$ for consecutive orders and $h=5$ for $(3,5)$. Then
$$
 K=\ell^N t_r t_m d^h,\qquad K_2=K\ell^N t_r r d^{r-1}.
$$
R5-RT identified the missing factor $g_*=\gcd(K,B)$ in (3); $K K_2$ also suffices as multiplier. Consequently $g_* K_2|\delta|<B^2$ forces the exact additive row. This is a coarse height condition, not a requirement that $n_k$ already be in its cell.

**Proof.** Multiplicative transport gives $x_{k+1}=BZ/(ad)$; the outer prediction substitutes $f_k(x_k)=BW/(ad)$. Write $u_{v,q}=E_v A_{v,q}/(ad)^q$. After clearing, substitution in the suffix truncation and truncation of the composition differ only by integer multiples of $B^N$ (expand $(B+d)^q$). Subtract the predictions, multiply by $\ell^N$ and divide by $B^v$:
$$
 B^{N-v}\mid \ell^N\sum_{q=v}^{N-1}u_{v,q} B^{q-v}(Z^q-W^q). \tag{4}
$$
This uses only the common modulus; neither quotient modulus is required to divide the other. Modulo $B$, both $Z^r-W^r$ and $Z^m-W^m$ are killed by $\ell^N t_r t_m$. The same holds for positive multiples of either exponent by factorization. In particular it holds at $h,h+1$ (use $5,6$ for $3,5$). Subtract $Z$ times the lower difference from the higher: $B\mid K\delta$ because $W\equiv d\bmod B$. Since $B/g_*$ and $K/g_*$ are coprime, $B\mid K\delta$ implies $B\mid g_*\delta$, hence $B^2\mid K g_*\delta^2$. Multiply (4) for $r$ by $K g_*$ and reduce modulo $B^2$. Each term with $q>r$ contains $B\delta$ before multiplication, and each nonlinear binomial term contains at least two factors of $\delta$, so all vanish. Only the linear term $r W^{r-1}\delta$ of $Z^r-W^r$ survives, with $W$ replaceable by $d$. This is (3). No cancellation of a nonunit has been made.

[PROVED — PAPER] **Fixed-seed consequence and scope.** If $j,j'$ are the respective fee losses then $\ell\mid jg_k j'$: the common divisor of $B$ with $D'$ loses at most $g_k j'$ by transport. For seven total slots $K K_2$ is bounded by a polynomial in local heads and fees when the probes and clearers are chosen by minors and products. Thus $g_* K_2\le K K_2=\exp(O(k))$ under the gap budget, preserving the qualitative late-tail conclusion. Hence if $\log B\gg 2^k$, $g_i a_{i+1}<2a_i$, and $a_k n_k\le B^{2-\epsilon}$ eventually for some fixed $\epsilon>0$, passing these tests at every late cut forces the exact row on the whole late tail. Conversely every genuine path passes. With reduced states, odd choices and the gap inequalities the recovered row gives the least odd choice and the reduced transition (the gcd is exactly $g_i$ since the next state is reduced). Growth then excludes repetitions on a fresh tail. The conclusion does not certify an arbitrary earlier prefix.

[PROVED — PAPER] This is also an elementary rigidity principle for positive rational quadratic increments: the rank lemma and (4) require no parity, prime-support classification, or periodicity. The informative hypothesis is agreement of **two scalar observations of future digits at two different anchors**. At one isolated anchor the congruences on the six future variables do not even mention $n_k$; their values can be left fixed when changing $n_k$ and transporting the denominators, if only that anchor's prediction is imposed. The full singleton formula at its own anchor would instead encode the desired row almost immediately. It is deliberately excluded.

[PROVED — PAPER] **Longer links.** If a probe of order $r$ begins at $l>k$, its polynomial at $k$ is its suffix polynomial composed with $P_l$. Its next coefficient is $A_{r+1}^{(l)}+r\alpha_l A_r^{(l)}$, a literal earlier-clock contribution. The same $S$ satisfies $D_k^3 Q_k=D_l^3 Q_l$ for the two windows. Also
$$
 x_l=x_k\,\frac{a_k}{a_l}\frac{\prod_{k\le i<l} n_i}{\prod_{k\le i<l}g_i}.
$$
One may compare this argument and $P_l(x_k)$ in both predictions on the common modulus, or iterate the adjacent test. On a genuine path $D_k\mid D_l$ for a common right endpoint by persistence at each $p\mid D_k$. In particular $Q_k=(D_l/D_k)^3Q_l$ for a probe supported in the suffix. This is an actual factorization by later denominator growth, not statistical independence of old observations. Reanchoring at every step already enforces the row in the stated height range; repeating it cannot there impose a further restriction inconsistent with a finite genuine block.

## 4. Two full-history pair returns suffice on bounded alphabets

[PROVED — PAPER] **Theorem 3.** Assume a cap $A$ throughout the cohort from $h$ through the observation window. On a sufficiently long suffix starting at $k+1$ there are two disjoint pair relations of order three, each a return modulo $M^3$ for $M=\operatorname{lcm}_{h\le u\le k+1}b_u$. Their difference is a four-against-four relation of exact order four. Their widths are bounded in terms of $A$ alone. Thus the two pair measurements at total precision five at $k,k+1$ suffice in Theorem 2, with exact recovery under $g_* K_2|\delta|<B^2$. The combinations themselves do not involve $n_k$. Existence uses only the cubic forward implication and the bounded losses.

**Proof.** Use disjoint adjacent edges in the suffix, with left indices $i$ every other slot. Color each by
$$
 (s_i,s_{i+1},\ (n_{i+1}-n_i)\bmod M^3).
$$
For fixed phases all such differences agree modulo $(D')^3$ by balance of any two edges ($\alpha_{i+1}-\alpha_i=c_i$). Thus there are at most $C=(2A^2)^2\operatorname{lcm}(1,\ldots,2A)^3$ colors by §1. In each group of $C+1$ consecutive edges pick two of the same color, $i<j$. The later edge minus the earlier is a full return with cubic coefficient $2c_i(\alpha_j-\alpha_i)>0$. The clock gap is a sum of at most $2C$ increments from a finite alphabet. Among sufficiently many disjoint groups two chosen relations therefore have the same $c_i$ and gap. All bounds are independent of the magnitude of $M$.

Their quartic coefficients are $c_i(H_j-H_i)$ with $H_i=\alpha_i^2+2\beta_i$. On the clock axis the successive slopes of $H$ are $6\alpha_i+c_i$, strictly increasing since the next slope exceeds it by $5c_i+c_{i+1}$. Equal clock lengths in disjoint ordered intervals thus give strictly increasing quartic coefficients. The difference has exact order four. Taking the difference of the two pair measurements supplies the second test without new observations. For a fixed cap and sufficiently late starts (2) ensures these orders are visible, not merely formal. This proves the assertion.

[PROVED — PAPER] **What it does not count.** Neither a pair nor the resulting subset is a singleton. The R4-RT §4 family of $m$ index-5 turns still has $(m^3+2m+3)/3$ middle-layer residues on $D^3$ in the decoding range: the first-slot count $a$ fixes phase and the two index sums independently fill lengths $a(m-a)$ each. This is cubic, not quadratic. For that word $w_i\cdot n=n_i-n_{i+1}-n_{i+2}+n_{i+3}$ already has order three, with coefficient $2c_i(c_i+c_{i+1})$. Shifting by a whole number of turns preserves this coefficient but changes the quartic. The full cube need not divide this short sum. Section 7 also tests more widely spaced edges that give full returns. R3-O (5), $B>2t(2^ta_k)^{t+3}$, excludes singleton returns on $B^3$, not these measurements. Its growing window $t=\lfloor c2^{k/2}\rfloor$, $0<c^2<\log_2(x_0/2)$, eventually contains every fixed-width test. No assumption of fixed width uniform in an unbounded $A$ is made.

## 5. A persistent common factor of the index-5 carries

[PROVED — PAPER] **Theorem 4.** Take a genuine run with alternating $(a,d,g)=(26,43,1),(43,78,3)$ starting at a 26-cut with $9\mid b$. Use
$$
 C_i=\frac{n_i-n_{i+1}-n_{i+2}+n_{i+3}}{(b_i/3)^3},\qquad
 R(b)=(b+43)^2+2028 .
$$
Here $C_i$ is integral by (1) since $D_i=b_i/3$ on four slots. Write $z^\circ$ for the positive part of $|z|$ prime to $2\cdot3\cdot13\cdot43$, removing all powers of these primes. At every 26-cut $i$ with two adjacent probes available,
$$
 \boxed{\gcd(C_i,C_{i+1})^\circ=R(b_i)^\circ,\qquad
 R(b_i)^\circ\mid C_j\quad(j\ge i)} \tag{5}
$$
as long as the indicated probes stay in the run. In particular the common good gcd of any initial segment of at least two of these carries is the same. Also
$$
 R(b_i)=26^2(n_i^2+3),\qquad (R(b_i)^\circ,b_i)=(3877,b_i).
$$
So this divisor is mostly **not** in the denominator. It is not a corresponding fee.

**Proof.** Put $X=x_i$, $Y=x_{i+2}$, $u=c_i$, $V=(Y-X)/X^2=u+c_{i+1}(1+uX)^2$. The phases cancel, giving
$$
 C_i=(3/a_i)^3 u V(2+XV),\qquad
 V_{\rm next}=V\frac{1+u(Y+X)}{(1+uX)^2}.
$$
The second identity follows by applying $f_i$ to both $Y$ and $X$. At a 26-cut $V=R(b_i)/(26\cdot129)$ by substitution. Work at a good prime. All $X,Y,V$ are integral there and $u$ is a unit. If $V$ vanishes modulo the prime, then $Y/X=1+XV=(1+uX)(1+c_{i+1}f_i(X))$ is a unit. Thus $V_{\rm next}$ retains at least its valuation, and $2+XV$ is a unit. Induct for persistence.

If $V$ is a unit but $2+XV$ vanishes, then $X$ is a unit and $Y=-X$ in the residue field. Again $1+uX$ is a unit, $V_{\rm next}$ is a unit, and $f_i(Y)+f_i(X)=2uX^2$ is nonzero there. Hence $C_{i+1}$ is a unit. This proves exactness prime by prime. The gcd with $b_i$ follows by reduction of $R$ modulo $b_i$ and $(3877,2\cdot3\cdot559)=1$.

[PROVED — PAPER] **Uniform size, not a heuristic on factorizations.** In any $t$ consecutive eligible turns, outside $O(\log(t+2))$ positions,
$$
 \log R(b)^\circ=(2+O(1/t))\log b . \tag{6}
$$
The constants are absolute, including for moving seeds. Indeed $v_2(R)=4$ since $n_i$ is odd, and $3\nmid R$. At turn starts the next denominator is $b'=b+b^2 R(b)/(26^2\cdot129)$, so
$$
 R(b')/R(b)=1+b^2(b'+b+86)/(26^2\cdot129).
$$
At 43 if $v_{43}(R)\ge2$ then $b'\equiv b$ and $2b$ is a unit there (a root of $R$ modulo 43 cannot be zero). Thus the order drops by exactly one. At 13 if $v_{13}(R)\ge4$ then $b'\equiv b\bmod169$ and $v_{13}(b+43)=1$ since $n_i$ is a unit at 13 (the next 26-cut is reduced and 13 cannot be erased). Hence the order also drops by one.

For each exceptional odd prime, up to the first order $>t+4$ all orders are at most $t+4$; after that first large order they decrease for the rest of the block. Its initial contribution to the log is $O(\log b)$ at that position. Across $l$ turns $\log b_{\rm later}\gg4^l\log b_{\rm earlier}$ by the threshold growth with $x>3$ and head 26. Discard $\lceil\log_4(t^2)\rceil+O(1)$ initial turns and the same number starting at each of the at most two first large orders. All discarded prime-power logs at the remaining positions sum to $O((\log b)/t)$. Since $R(b)=b^2+O(b)$, (6) follows. This proves a density-one assertion also on any hypothetical infinite such run.

[PROVED — PAPER] The fixed-point lifting family is a severe test: large powers of 13 and 43 can be deliberately inserted at the beginning, so (6) is not a pointwise lower bound at the first turn. Formula (5) explains why a demand for mutually small carry gcds would fail. Conversely the propagated factor is compatible with growth: the later $R$ grows on the fourth-power scale per turn, and a good prime dividing $V$ sees a unit multiplier $Y/X$, not a forced new denominator factor. The argument uses repeated phases and cannot be transferred wholesale through a change of word.

## 6. An infinite transport system passing the cubic tests

[PROVED — PAPER] **Theorem 5.** There is a single infinite sequence of ordinary odd positive integers $B_i,N_i$, with the index-5 labels above, such that
* $(a_i,B_i)=1$, $B_{i+1}=B_iN_i/g_i$, $\gcd(a_iN_i-B_i,B_iN_i)=g_i$, and $N_i/g_i$ is prime to $B_i$;
* $a_iN_i-B_i\asymp B_i^{15/16}$, so $N_i/(B_i/a_i)\to1$, the choices more than double, and the gap is **never** the prescribed greedy gap;
* every balanced relation passes the cubic quotient test at every start. R4-O Theorem 1's equal-size decoding in its size range, the joint fiber bounds, and both spacing tests (8) hold. At each newly installed prime power outside 3, every balanced relation from that installation cut passes (1) even through total precision five there. Yet the fourth-power test already fails on a reanchored pair.

This strengthens the **projected integer** test relative to R3-O Theorem 3, not its all-place local equations. It is not claimed to have locally greedy lifts at all places with those contents. Nor does it satisfy the anchored singleton expansion R4-O (4): applied at the first slot that would require $a_i N_i-B_i-d_i$ divisible by $D^3$, impossible at this scale.

### Construction and existence

[PROVED — PAPER] Start $B_0=9\cdot5^e$ with $e$ sufficiently large. Require $v_3(B_i)=2$, $(B_i,2\cdot559\cdot3877)=1$. In this section only, repurpose $U$ for installed factors rather than phase ranks. Put $U_0=B_0/9$ and $U_i=B_i/B_{i-1}$ for $i>0$, so the $U_i$ will be pairwise coprime. At step $i$ require odd $N_i$ and
$$
 N_i\equiv(B_i+d_i)/a_i\pmod{3^{10}},\qquad
 (N_i/g_i,B_i\cdot559\cdot3877)=1 .
$$
These fix exactly the desired 3-orders of $N_i$ (zero and one alternately). Impose $N_0\equiv1,N_1\equiv2\bmod5$. At age one impose $(N_{h+1}-N_h,U_h)=1$. At age two of a factor $U_h$ require
$$
 N_{h+2}\equiv N_h\bmod U_h^2,\qquad
 ((N_{h+2}-N_h)/U_h^2,U_h)=1.
$$
For age $l=i-h\ge3$, put $b=l\bmod2$, $v=\lfloor l/2\rfloor$. With $p^{(h)}_{j,m}$ the coefficients based at $h$ (absolute slot $j$), impose
$$
 N_i\equiv N_{h+b}+v(N_{h+2}-N_h)
 +\sum_{m=3}^4
 (p^{(h)}_{i,m}-p^{(h)}_{h+b,m}-v p^{(h)}_{h+2,m})(B_h/a_h)^m
 \pmod {U_h^5}. \tag{7}
$$
The subtracted terms interpolate the first three observations. This interpolation is exact on the span of weight, phase and clock: the phases are distinct, and the clock advances by $\lambda=3877/3354$ per turn. For each $h$ the identity also holds tautologically at ages zero, one and two. Indeed the two parity indicators span the constant and phase, and $\lfloor l/2\rfloor$ is a linear combination of these and the clock. Thus on balanced sums the interpolant disappears. No factorization is required to impose these simultaneous congruences.

[PROVED — PAPER] Choose the least eligible $N_i$ with $L_i\le a_iN_i-B_i<2L_i$, where $L_i=\lfloor B_i/\lfloor B_i^{1/16}\rfloor\rfloor$. Here is why an eligible value always exists for large enough $e$, uniformly in $i$.

The moduli for different installations are coprime by induction. The congruence modulus apart from bounded factors is $U_{i-2}^2\prod_{h\le i-3}U_h^5$ with absent terms omitted. Since $B_{i+1}\asymp B_i^2$ with absolute constants, this is $O(B_i^{7/8})$ by writing it as $(B_{i-2}/9)^2(B_{i-3}/9)^3$ when $i\ge3$ (the earlier bounds are smaller). Hence the interval has $\gg B_i^{1/16}$ progression positions. At a prime of age at least two the assigned residue is one of the two initial parity residues modulo the prime; both are units by the coprimality rule. At age two impose the exact-order condition by excluding one class of the progression index per prime of $U_{i-2}$. At younger primes exclude the zero class for $N_i$, and at age one also the residue of the previous digit. At 5 the two initial prescriptions already meet these conditions. Also exclude zero at primes of $559\cdot3877$. The 3-part is automatic. These are at most two forbidden classes per distinct prime (all sieved primes are at least 5), since the free progression factor after the prescribed power is a unit there. With $w=\omega(B_i\cdot559\cdot3877)$, inclusion-exclusion gives at least $H2^{-w}-3^w$ survivors among $H$ consecutive positions. This is positive eventually since $6^w=B_i^{o(1)}$ (the product of $w$ distinct primes is at least $w!$). Constants are uniform and $B_i$ increases. The updated $B_{i+1}$ now has all required properties. Any prime common to the computed gap and $B_iN_i$ must divide both $B_i,N_i$ by reducedness, and the 3-orders give precisely $g_i$. This proves existence with a single fixed start.

### What survives and where the first discrepancy occurs

[PROVED — PAPER] At 3 the imposed formula follows the true local trajectory to precision $3^{10}$ from any current cut: an error divisible by $3^{10}$ in the digit contributes order at least 11 in $B_i N_i/g_i$, and the map $b\mapsto b(b+d_i)/(a_i g_i)$ preserves congruence at that precision among multiples of 9 (the possible division by 3 is compensated by $3\mid d_i$ on that row). Thus the full 3-part of every cube is genuine. In particular for the first digit of each turn, in $y=x/3$ the turn map has 3-integral coefficients and quadratic coefficient $3\lambda$ a unit. At $v_3(y)=1$ the second difference has leading term $2(3\lambda)^2 y^3$ with higher terms of order at least four. For three iterates the quadratic coefficient is divisible by 3; displacement and its derivative have orders at least 3 and 2, giving second difference of order at least 5 by Taylor expansion. Multiply back by 3: orders exactly 4 and at least 6 respectively.

At $U_h$ the higher terms in (7) vanish modulo $U_h^3$, so the sequence from $h$ on is a parity-dependent constant plus an affine turn clock there. For every later start $k$, a balanced relation stays balanced when padded back to $h$. Since $B_k/9=\prod_{h\le k}U_h$, all balanced sums vanish modulo $(B_k/9)^3$ and also modulo the required 3-part of $D^3$. For $t\ge3$, $D=B_k/3$; for two slots balance is trivial. Old denominators divide the latest one. This also proves the spacing-three full return and all the forward counting bounds.

[PROVED — PAPER] For inverse decoding put $P=B_k/9$. At every prime power $p^e\parallel P$ the two parity values differ by a unit modulo $p$ by the age-one condition, and the common turn slope has order exactly $2e$ by the age-two condition and (7). Therefore coincidence modulo $P^3$ for two equal-size sums first forces their difference of parity counts to vanish modulo $P$ (in fact $P^2$). Under R4-O (3), $D^2>2rH,\ D>j^2 rW$ with $W=L\alpha_{k+t-1}$, we have $P>r$ for $t\ge2$: $D\le9P$ and $W\ge26$ here. The parity counts are equal, hence the phases agree. The difference of turn-index sums must then vanish modulo $P$; its absolute value is at most $r\lfloor(t-1)/2\rfloor<P$, since each integer clock increment is at least 26. This gives equal clocks. One slot is automatic. In particular the cubic middle-layer example is reproduced wherever decoded, without a greedy choice.

[PROVED — PAPER] **Failure at the next anchor.** For the order-three pair $w_1$ of §5 the leading coefficient $2c_1\lambda$ is a 5-unit. By (7) at cut zero its sum equals $2c_1\lambda x_0^3$ modulo $5^{4e}$, since padding does not change the leading coefficient. At cut one the required leading term is $2c_1\lambda x_1^3$. But $x_1/x_0=N_0/s_0\equiv 2\bmod5$ and $2^3\not\equiv1\bmod5$. Hence the fourth-power requirement fails already modulo $5^{3e+1}$. The freedom is the choice of parity offsets and a slope at each installation, not a failure of ordinary integrality. All the R4 balanced relations coexist with multiplicative growth and an affordable fee product $3$ per two rows. A sequence with these labels and integer transport is not the expansion of its putative initial rational merely because the leading scale agrees.

## 7. Adversarial checks and reproducibility

[PROVED — PAPER] **R3-O Theorem 3.** The true local coordinates obey the polynomial identities componentwise; the projected integers do not. For example the first switched content digit has $26N-X=12X+559$. Moreover the sum of the first two overlapping short pair forms is $N_0-2N_2+N_4$ in row indices. R4-O §3 gives 3-order exactly two at every post-switch turn start, whereas $9\mid X$ requires at least three even on $(X/3)^3$. Thus at least one of these pair forms fails before the higher tests. The integer carry gcd theorem cannot be applied to these nonintegral quotients. The rank lemma, which concerns labels alone, still holds. The inverse theorem independently forbids passing all its overlap tests late on these contents: the size is quadratic per step, the labels are bounded, and the projected gaps are wrong. Unlike that model, §6 passes the cubic pair tests indefinitely.

[EXACT COMPUTATION] From the lab root, with assertions enabled:

    python3 -B theory-exploration/round5/r5-O/verify_r5_o.py

R5-RT falsified the old cutoff at both $N=5,6$: with $a_i=d_i=g_i=1$, $B=98911$, $Z=99225$ and $\delta=313$, both predictions pass and $0<K_2\delta<B^2$, yet the row is wrong. The corrected $B^2\mid g_* K_2\delta$ holds in both cases.

The standalone verifier uses integer and rational arithmetic. It checks polynomial truncations through modulus power eight, history losses on every cohort with at least two slots, and six-slot probe elimination and both carry predictions on seven-slot blocks. For comparison it perturbs the tested digit by $\pm2$ and by a large cleared multiple, testing (3) when the two predictions agree. “Active” means that the explicit bound $2a g_* K_2<B^2$ would exclude both small perturbations. The activity counts are unchanged under this corrected bound. Historical losses count cohort windows with $M_h>B$, not distinct events.

| [EXACT COMPUTATION] Start | Cohorts | Losses | Overlaps | Active |
|---|---:|---:|---:|---:|
| $395/3719$ | 286 | 0 | 6 | 0 |
| $19636/373095$ | 120 | 0 | 3 | 0 |
| $157/1137$ | 84 | 0 | 2 | 0 |
| $3751/71289$ | 84 | 0 | 2 | 0 |
| $14/183$ | 4 | 1 | 0 | 0 |
| archived 190636 connector, first seven rows | 56 | 0 | 1 | 0 |
| lifted 13-turn seed, first eight rows | 84 | 0 | 2 | 2 |

[EXACT COMPUTATION] The first cascade reaches 5024, the second pays nine consecutive nonunit fees. The 190636 control from the archive's December 22 carried-fee note pays $1,3,1,503,1,27,3$. At $2/15$ only one positive row exists. No index-5 factor law was assumed on variable phases. The inactive bounds matter: the inverse implication at high relative height is not a small-input exclusion.

[EXACT COMPUTATION] The verifier lifts the R4-RT §4 returning square roots and replays 7, 13, 20 genuine turns, obtaining **120, 742, 2681** middle-layer residues. It tracks the initial $B^8$ times all remaining division factors and a reducedness/parity guard, losing $ag$ per row. Thus the large replays verify actual finite digits modulo the observation modulus: adding the current precision to the state changes the next state by a multiple of the next precision. The strict labeled gap, oddness and exact gcd give the genuine choice. These are different initial denominators, not one path. Short pair quotients pass (1) through $u=5$. The two pairs of edges at $(2,8)$ and $(4,10)$ give full starting-cube returns, with equal cubic coefficients and increasing quartics; their difference vanishes modulo $D^4$ but not $D^5$. Three literal controls (lifted 13-turn start, $1279823121495$, $798826915100096307$) give bit lengths $(305,151),(81,46),(119,57)$ for $R$ and the good gcd respectively; the gcd stays the same on adding the third probe.

[EXACT COMPUTATION] The three R3 switched controls ($K=1,2,3$) all give 3-order two. Eight rows of §6 starting with $9\cdot5^{100}$ pass the tested cubic and installation conditions, but fail the reanchored fourth-power short pair at starts $1,2,3,4$. The good gcd of the first two normalized carries is 1 versus a predicted 458-bit factor if genuine. This sample verifies only eight steps, not that this particular exponent exceeds the asymptotic existence threshold. Final line: `[EXACT COMPUTATION] PASS`, exit 0.

## 8. Scope and remaining question

[LEAN VERIFIED] Reference scope only: the read-only Odd Greedy archive's December 21 ceiling-42 classification and `atg-witt-jets-and-carries/proofs/Reduction.lean` separate the five low cycles from the arbitrarily-late-high branch. These polynomial coefficients at zero are not that archive's derivative tests at a moving integer or its real wave. No new Lean build or certification is claimed.

[PROVED — PAPER] **HighExclusion regimes.**

* If $a_i\to\infty$, the local fees and head heights are still at most exponential in the cut index. Thus (1)–(4), the six-slot rank argument and small-leading-gcd bound survive arbitrary erasure. The short probes may be large multiset relations. There is no uniform finite alphabet to pay for §4's binary probes.
* If $\liminf a_i<\infty$ but arbitrarily high heads recur, the same conclusions hold at every sufficiently late cut, not merely at returns. From a return $a_k\le A$ the next fixed number $l$ of rows have $a_{k+l}\le2^l A$, giving uniform probe heights there. This does not bound the whole past lcm loss by a constant or guarantee a long block capped by $A$. If the whole orbit is bounded but visits heads at least 43 arbitrarily late, §4 applies with the actual cap, without assuming a periodic tail. The common divisor (5) needs the specified run in all cases.

[PROVED — PAPER] **Inputs and limitations.** The chronology here uses R2-O §1, R3-O §§1–5, the revised R4-O and R4-redteam §4. The notes on factorial anchors require a family of mixed moduli not provided by a trajectory. The square-transfer counts and inverse lattices in notes 02–05 do not supply independent old moduli or a bound on realizable odd words. The archive's unrestricted prime inventory and its carried-fee distinctions supply no hypothesis that a large carry divisor must be spent. No conclusion depends on another Round 5 track.

[OPEN] The exact gap is a **same-seed obstruction**, not more balanced coincidences. On index 5 it would suffice to prove divergence of the least legal integer starts over *all* branch choices, not only the repeated local fixed-point marks. For general high words one still needs an incompatibility with indefinite legal continuation, for instance a reason that stored factors must incur more loss than the true product budget permits. The overlap theorem recovers the equation but gives no deadline for its failure; the pseudo-system does not satisfy it. Neither finite moving-seed lifts nor that system prove nontermination.

[OPEN] **xhigh recommendation: no.** There is no narrow missing estimate in (1)–(6) whose completion would force termination. More jet orders cannot improve the logical conclusion of the inverse test beyond the exact row. A new argument linking the persistent divisor to compulsory spending or to growth of the minimum legal seed would change that assessment; no such implication is presently justified.
