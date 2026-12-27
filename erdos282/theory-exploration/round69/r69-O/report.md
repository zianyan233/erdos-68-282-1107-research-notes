SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R69-O | A dominant prime in every choice, including the exceptional scales

Notation and fresh laws as in the [odd report §1](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT.md). On a hypothetical unbounded infinite suffix with rises at most three and $g_i^{3/2}\le D a_i$ for fixed $D\ge1$, write $B_i=\log d_i$. Then for every sufficiently large i there is a prime $P_i>3$ of exponent one in $d_i$ with
$$
 \boxed{0\le B_i-\log P_i=O(i+1).} \tag{1}
$$
In particular **there are no exceptional record heights in [R68 §3](../../round68/r68-O/report.md)**. The proof controls the 3-part via a moving quadratic equation, not by modeling its frequency. All estimates below are paper arguments, with constants allowed to depend on the starting data and D.

## 1. An effective outside-part bound without the cancellation cap

Let $F(x)=Ax^2-Bx+C$, positive integral coefficients A,B,C at most $T\ge2$, nonzero $\Delta=B^2-4AC$. If $x$ is a positive integer and $F(x)=3^e W$ with $e\ge0$, W a positive integer, then
$$
 \log x\ll T^{O(1)}(1+\log W). \tag{2}
$$
The dependence on the varying polynomial matters. Put $z=2Ax-B$, so $(z+\sqrt\Delta)(z-\sqrt\Delta)=4AW3^e$. For square discriminant one factor has 3-part at most $2|\sqrt\Delta|$ since their difference is $2\sqrt\Delta$. Its outside part divides $4AW$, proving (2).

Otherwise take $K=\mathbb Q(\sqrt\Delta)$, S all infinite places and all primes over 3. Its field discriminant has absolute value at most $4|\Delta|$. By [Bérczes–Evertse–Győry, Lemma 3.5 and (3.8)](https://arxiv.org/pdf/1301.7168#page=9), class number h, regulator R and S-regulator are each polynomially bounded in T (at most two finite places of norms at most 9).

Write $\alpha=z+\sqrt\Delta=\beta u$ with u an S-unit and $\beta$ integral of logarithmic height $\ll\log(4AW)+h+R+1$. Indeed, for each prime ideal over 3 divide out a generator of its h-th power as often as ideal divisibility allows. The remaining element is integral with absolute norm at most $4AW\cdot9^{2h}$. In the real quadratic case multiply by a power of a fundamental unit to bring the log absolute value at the first embedding within R of half the log absolute norm. This bounds both embeddings; in the imaginary case they already have equal moduli. All factors removed are S-units.

With prime denoting conjugation, use
$$
 \frac{\beta}{2\sqrt\Delta}u-\frac{\beta'}{2\sqrt\Delta}u'=1 .
$$
S is stable under conjugation. The two nonzero coefficients have logarithmic heights $\ll T^{O(1)}+\log W$. Apply [Győry–Yu, Acta Arith. 123 (2006), Theorem 1, (2)](https://www.impan.pl/shop/publication/transaction/download/product/83173#page=3): degree 2, $2\le |S|\le4$, largest finite norm at most 9, height parameter enlarged to at least 2. The upper bound on the unit heights is **linear** in that parameter, times a polynomial in T by the regulator bounds. Thus the height of $\alpha$ and then of $x=(\alpha-\sqrt\Delta+B)/(2A)$ obey (2). No irreducible cubic theorem or uniformity in an unspecified implicit constant is used.

For the actual choices, clearing the two consecutive step equations gives
$$
 a_{i-1}d_{i-1}^2-g_{i-1}a_i d_{i-1}+g_{i-1}g_i a_{i+1}=g_{i-1}a_i d_i .
$$
The discriminant is a unit modulo $a_{i-1}\ge2$ by coprimality with $g_{i-1}a_i$. With bounded rises the coefficients grow polynomially in i, and $B_i=\Theta(2^i)$, $B_{i+1}=2B_i+O(\log(i+2))$. Taking $W=g_{i-1}a_i d_i/3^{v_3(d_i)}$ in (2) gives, for some fixed positive c,
$$
 \log(d_i/3^{v_3(d_i)})\gg 2^i/(i+2)^c . \tag{3}
$$
This part works under any fixed upper bound on rises, even without unboundedness or the critical cap.

## 2. A two-source dichotomy

Now impose all the opening hypotheses. At the cut $b_{i+1}=b_i d_i/g_i$ put $A_*=a_0+3i+10$, $Y=4(D A_*)^{2/3}$. Keep exact powers $p^e>Y$ for $p>3$. For $l_p=\log p$, $L_p=(e+1)l_p/2$, in increasing order of L we have
$$ 3L_p\le l_p+l_r+K,\quad K=\log(6D),\quad L_p\le L_r,\quad p\ne r.$$
Indeed [R68 §1](../../round68/r68-O/report.md) needs only $\exp(3L_p)>2DA_*$ to absorb the initial height, true by this cutoff. Hence the number of entries is $O(i+1)$ by $L_r\ge 2L_p-K$ and $\log b_{i+1}=O(2^i)$. All but the last have total log mass at most $l_{\rm last}+O(i+1)$ by summing $e l_p\le l_r-l_p+K$.

The two sources $b_i,d_i$ have log sizes $B_i+O(\log(i+2)), B_i$. Their retained log masses separately equal their logs outside 3 up to $O(i+1)$: small powers cost at most $Y\log Y=O(i+1)$ per source, and the common part divides $g_i<Y$. For unequal orders only the larger order survives at its full value, while equal orders cannot be retained. Every power in $b_i$ has log at most $B_i/2+O(\log(i+2))$ since valuations do not exceed past maxima (including the fixed initial denominator).

If $3^{v_3(d_i)}>g_i$, then the 3-part of $b_i$ divides $g_i$, so $b_i$ contributes $B_i-O(i+1)$. If the last entry came from $b_i$, the entire retained mass would be at most twice $B_i/2+O(\log(i+2))$ plus $O(i+1)$. This leaves only $O(i+1)$ for the non-three log of $d_i$, contradicting (3). Thus the last entry comes from $d_i$ and its **base** log is at least $B_i-O(i+1)$. In particular the log of the 3-part of $d_i$ is $O(i+1)$; this also holds trivially when that part is at most $g_i$.

By the maximum law the same 3-part estimate now holds for $b_i$. So at every late cut both sources contribute $B_i-O(i+1)$; the same last-entry argument yields (1), and a second copy of that prime would exceed $d_i$.

## 3. Records

At the index selected in R68 §2 we have $i=\log_2\log H+O(1)$, so $v_3(b_{i+1})\log3=O(\log\log H)=o(\log H)$. This verifies R68 (2) for all sufficiently large H. Its §3 therefore gives a prime at **every** step from first reaching $4H/5$ to just before first reaching $19H/20$ in the final stretch above $3H/4$ through the first reach of H.

This is not a proof that all late choices are primes: the bound allows a cofactor of polylogarithmic size in $d_i$. Neither unrestricted rises nor general cancellation nor bounded survivor words have been eliminated.
