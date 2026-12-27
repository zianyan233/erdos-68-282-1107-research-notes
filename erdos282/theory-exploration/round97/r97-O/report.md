SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R97-O | Three local precisions at once, including all exceptional partners

For the **original odd greedy map**, let $X$ be an odd prime, and count the reduced odd inputs $b>3X$ in any interval $I$ of B consecutive integers for which the fresh trajectory starting at $X/b$ never reaches head one and at most two distinct odd primes divide any of its heads in total. The partner prime is not specified; fees and changes of height are unrestricted.

**Theorem.** Put $\sigma=49/8$. Uniformly for sufficiently large X:
* For **each** partner q the count is $O(B/X^\sigma+1)$ with an absolute constant.
* The total count satisfies
$$
 N_X(I)\ll\min\left\{(B/X^{\sigma-1}+X)/\log X,\
                B/X^\sigma+1+(X/\log X)B^{\log_X34}\right\}.                \tag{1}
$$
In particular the upper Banach density is $O(X^{-49/8})$ without exceptional X. The corresponding bound $O(B/X^{49/8})$ holds already for $B\ge X^{57/8}$. No fixed X is here proved to have zero upper density, let alone zero survivors.

The novelty is the first assertion. It can use just **17 rows** after the global height and recurrence consequences of infinite survival. In fact 13 rows already give exponent 6. The finite minimization is over $3^8=6561$ abstract color strings, including many impossible ones; two critical exclusions used in that calculation are proved algebraically for arbitrary labels. The method needs no root simplicity assumption on any pair of primes.

## 1. Only three large scales

Use [R96-O §§1–2,5](../../round96/r96-O/report.md). Recall the notation for one row:
$$
 x\xrightarrow{g}y,\qquad r=gy,\quad 0<r<2x,\quad
                    b(b+r)=gx b',\qquad g=\gcd(r,b^2).                      \tag{2}
$$
Here $x,y$ are successive reduced heads, $b,b'$ their reduced denominators, g odd. Every interior triple at an even head x has neighboring heads L,R and incident fees g,h satisfying
$$
                     ghLR\equiv-1\bmod\gcd(8,2x).                          \tag{3}
$$
Consecutive heads are coprime and of opposite parity. Across a pure power of two, two odd powers of the same prime must strictly decrease: see the one-prime test of R96-O §1.

Both odd primes must recur, and by [R83-O](../../round83/r83-O/report.md)
$$
                        X/576<x<576X,\qquad g<2\cdot576^2.                  \tag{4}
$$
Color each head by the following disjoint rule:
* P: a multiple $jX$, $1\le j<576$;
* D: a pure power of two;
* Q: $q^a$ or $2q^a$ with $a\ge1$.

Indeed any even head containing q but not X has both odd neighbors equal to X: they cannot contain q and $X^2$ is too large. Their two incident fees have product below four, necessarily three by (3), so (3) forces exact dyadic order one. No even head can contain both X and q because of its odd neighbors. Thus the only possible two-row color extensions from an odd head are
$$
               P\to QP,DQ,DP,\qquad Q\to PQ,DP,DQ.                       \tag{5}
$$
For instance a nonpure even P between odd heads has two Q neighbors. The P color includes odd mixed heads when q is small; we need not rule these out.

For fixed X,q the number of possible actual labels per color is absolutely bounded by (4) and the preceding classification. Ratios of any two D's are powers of two from a fixed finite list. Ratios of any two odd Q's are positive **odd** rationals from a fixed finite list as well: a power of q or its reciprocal of bounded size in both directions.

We use a slightly sharper fact for every D:
$$
                               X/8<D<8X.                                   \tag{6}
$$
Until the first pure head the odd heads must remain X, by the nonpure argument above. Thus the first D is below $2X$, and subsequent ones are at most four times the first by R83-O. If $D\le X/8$, the next odd head would be below $X/4$. It is a q-power and the following even and odd heads are both below X. The even head must then be pure, so this pair of odd q-powers strictly decreases. Induction prevents any future X factor.

As a first illustration, if $X\xrightarrow{g}D\xrightarrow{h}Z$ occurs initially, then $b\equiv-gD\bmod X$ and $b^2\equiv-ghXZ\bmod D$. The latter follows from (2) and the next required input $b'\equiv-hZ\bmod D$. It has at most four odd roots. Thus (6) already removes the square-root loss of R96-O for this case. The analogous nonpure beginning was dealt with by (5) of R96-O. We now combine several rows simultaneously.

## 2. Inverse covers by digit counts

Fix an actual label list of bounded length including the outgoing fee and head of its last row. Work separately at $p=X,q,2$. A target denominator ball modulo $p^n$ pulls back under a row to at most two balls of the depths below. We may always ignore solutions that do not obey the true local conditions of (2); if there is any remaining inverse choose one witness c. For every other b over the target,
$$
             v_p(b-c)+v_p(b+c+r)\ge n+v_p(gx).                             \tag{7}
$$
In particular at least one factor has order at least $\lceil n/2\rceil$. If $v_p(2c+r)\le e$, at least one has order at most e, so the other has order at least $n+v_p(gx)-e$. The resulting two centers are $c,-c-r$.

**P precision.** At a P head all inputs start at $b=-r\bmod X$ with r a unit. The second factor of (7) is a unit, so the inverse depth increases by one. Every row entering a P head has unit derivative $2b+r\bmod X$: all denominators are X-units by recurrence and (4), as fees are X-units and a factor of X in the denominator would persist. At all other non-P rows the depth is retained unless
$$
                             2b+r=0\bmod X,                                \tag{8}
$$
when we use the half-depth rule **rounded up**. We may fix any pattern of which rows are critical at X; the number of patterns is bounded and the following exclusions apply to every actual pattern.

**Q precision.** At a Q head the same unit-input argument gives a gain of $a=v_q(x)$; the fee is a q-unit by (2) and reducedness. When the next head has color Q, even if $q\mid g$, the exact gcd in (2) forces $2v_q(b)=v_q(g)$ since $v_q(r)>v_q(g)$. Thus $v_q(2b+r)=v_q(g)/2$, and (7) preserves the full n digits. At all other non-Q rows take half the depth. This does **not** treat q as a large prime, and applies unchanged at 3.

**D precision.** When x is even, $b+c+r$ is odd so the gain is $v_2(x)$. When x is odd and y pure, $2b+r$ has order one by (6), so the loss is at most one. The only remaining rows, odd to nonpure, may halve the depth.

Start with unrestricted output, depth zero, and apply these rules backwards. Let p be the resulting number of X-digits. For q and two use nonnegative scores u and d, both initially zero:
* add 1 to u at Q; otherwise halve u unless the next head is Q;
* add 1 to d at D; halve d on an odd-to-nonpure row; otherwise retain d.

Using (4), a Q addition is worth $a\log q\ge\log X-O(1)$, and a D addition is worth $\log X-O(1)$ as well. Thus the combined modulus in the three pairwise coprime places is at least
$$
                            \gg X^{p+u+d}                                  \tag{9}
$$
for a list of our bounded length. All $O(1)$ logarithmic losses, including the one-bit losses at two, are absorbed in the constant. The number of classes is bounded even after taking the product of the three covers and the union over labels and critical patterns. It remains to lower-bound the sum of scores, for which two local exclusions help.


## 3. Two failures of simultaneous criticality

In this section all congruences are modulo X. Call a P-gap the portion strictly between two consecutive P heads, with length the number of intervening non-P heads. The last row of a nonempty gap is always simple by §2. Whenever a congruence reduces, after division by unit labels, to the vanishing of a nonzero rational in an absolute finite list, it is impossible for sufficiently large X. This principle uses (4) and the finite ratio lists from §1, not a bound on the absolute size of an individual Q or D label.

**Lemma A.** In a P-gap of length three, at most one row is critical.

Write a,b,c for the intervening heads in order, with outgoing fees $g,h,t$, and let the fee at the next P head be v and its successor head w. If the first two intervening rows were both critical, then
$$
               g b^2=2h a c,\qquad h^2 c^3+16 t v b^2 w=0 .                \tag{10}
$$
Indeed the denominator at b would be both $-g b^2/(4a)$ and $-hc/2$. That at c would be $-h c^2/(4b)$, whose square divided by $tc$ must be $-vw$.

If the P endpoints are even, a,c,w are odd Q's and b is D. Eliminating $b^2$ in (10) gives $g h c^2+32 t v a w=0$, impossible after division by $c^2$ by positivity and the finite ratio lists. If the endpoints are odd then a,c are D and b an odd Q. The same elimination excludes a pure w. Otherwise $w=2s b$ with s an odd rational from the finite list. Squaring the second equation and substituting the first yields
$$
                          g^3 h c^3=2^{13}t^2v^2 s^2 a^3.                   \tag{11}
$$
After division by $a^3$ there are only finitely many possibilities, none a rational equality since the dyadic orders of the two sides differ modulo three. This proves the lemma.

**Lemma B.** In a pattern PDQPQDP at most one of the two consecutive length-two P-gaps contains a critical row.

Name the labels and the relevant fees as follows, with $Z'=sZ$ and E the next head:
$$
  P,\quad A\xrightarrow{h}Z\xrightarrow{t}P
            \xrightarrow{v}Z'\xrightarrow{k}B\xrightarrow{l}P
            \xrightarrow{m}E .
$$
Here A,B are D, and $Z,Z'$ are odd Q. A critical first row in each gap would imply
$$
                h^2 Z^2+16tv s A^2=0,\qquad
                k^2 B^3+16lm s^2 Z^2 E=0 .                               \tag{12}
$$
Indeed at the immediate predecessor of the next P head the first forced denominator is $-hZ^2/(4A)$, the second $-kB^2/(4Z')$; square and impose the required P input as above.

If E is nonpure it is $2s' Z$ for an odd rational $s'$ on the finite list. Then (12) requires the square and cube of $Z/A$ to equal specified **negative** rationals from finite lists. Squaring the latter and cubing the former leads to an impossible congruence of a fixed positive rational with a negative one.

If E is pure, elimination gives
$$
                       h^2 k^2 B^3=256 t v l m\,s^3 A^2 E .                 \tag{13}
$$
After normalizing by $A^3$ it would have to be a rational equality. Comparing dyadic orders gives $B^3=256A^2E$. By (6), $B/E<64$, so $B/A>2$ and hence $B/A\ge4$. But the raw inequalities $hZ<2A,\ kB<2Z'$ give $hk<4sA/B\le s$. Thus $s>1$ and $h^2 k^2<s^2<s^3$, contradicting the remaining equality $h^2k^2=tvlm s^3$. This completes the proof.

## 4. A short exact minimization

Enumerate all extensions (5) starting at P, with n two-row extensions and the last odd head included as a row, i.e. $2n+1$ rows. Its outgoing fee and head may be any true ones. The three scores start at zero after that row, so u and d there do not depend on the still unspecified successor. The critical exclusions hold for **every** possible successor.

Compute u and d as in §2. For the integral P score start at 1 at the last P head. Working backwards, a length-L gap with terminal score p propagates it to at least
$$
                  1+\left\lceil p/2^{e(L)}\right\rceil,\qquad
 e(L)=\begin{cases}1&L=3,\\\max(0,L-1)&L\ne3.\end{cases}              \tag{14}
$$
This uses Lemma A. For each PDQPQDP take its two gaps together and replace their propagation by
$$
                           1+\lceil(1+p)/2\rceil .                        \tag{15}
$$
By Lemma B the worst ordering is the earlier gap critical and the later one simple; the other order gives $2+\lceil p/2\rceil$. Distinct applications of (15) may share an endpoint but never a gap, since the middle P has even parity and PDQPQDP always starts at an odd head.

The following reproducible finite inequalities use (14)–(15) only, leaving all other potential critical rows free. Scores u,d are exact dyadic rationals.
$$
\begin{array}{c|r|c|c}
 n&\#\text{ strings}&\min (p+u+d)&\text{a minimizing string}\\\hline
 6&729&6&\mathrm{PDQPQDQDPQPQP}\\
 8&6561&49/8&\mathrm{PDQPQDQDPQPDPQPQP}
\end{array}
$$
For explicit pseudocode (each P index is zero-based), take each ternary string of length n, use its digits to choose the corresponding extension in (5), and run:

    u = d = 0
    for i = 2*n down to 0:
        if head[i] = Q: u += 1
        else if i < 2*n and head[i+1] != Q: u /= 2
        if head[i] = D: d += 1
        if i even and i < 2*n and head[i+1] != D: d /= 2
    j = last index having head P
    p = 1
    while j > 0:
        if j >= 6 and head[j-6..j] = PDQPQDP:
            p = 1 + ceil((1+p)/2)
            j -= 6
        else:
            i = last index before j having head P
            L = j-i-1
            p = 1 + ceil(p/2^e(L))
            j = i
    record p + u + d

By (9) the 17-row calculation gives a bounded number of initial classes of moduli $\gg X^{49/8}$ per pair. The per-partner assertion follows. R96-O §1 bounds the number of possible partners by $O(X/\log X)$. R96-O §§3–4 give the regular-partner bound $O(B^{\log_X 34})$ outside an absolutely bounded list for each X. Combining these facts proves (1), using the new estimate on the whole exceptional list. For $B\ge X^{57/8}$ one has $B^{\log_X34-1}\le 34^{57/8}X^{-57/8}$, which proves the stated range.


## 5. Reproduction, checks, boundary

* **python3 -B game.py** recovers the four ties for exponent 6 and one for $49/8$, with the respective displayed certificates $(p,u,d)=(2,2,2),(2,15/8,9/4)$.
* **python3 -B check.py** uses a separate construction of the color language and enumerates explicit critical subsets, imposing the two exclusions as pairwise conflicts rather than using (14) or (15). It counts the Q and D attenuation of each individual source separately. All 729 and 6,561 triples agree. Further, synthetic small-field examples of both simultaneous critical centers check the elimination congruences **including actual coincidences** (639, 569, 9,530 and 8,303 cases for the four odd-endpoint options tested). These are not actual heads and are not needed for the proof. The derivative tests also run on true integer greedy rows, including 67,032 transitions to heads divisible by four and 1,500 cases of a small odd prime shared between the fee and the next head.

This argument uses necessary conditions only. A minimizing abstract string is not necessarily arithmetically realizable. The constants in (1) are uniform but not intended as practical input thresholds. The small exponent in the regular term does not replace the exceptional term, and the union over a third odd prime remains outside this estimate.
