SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R53-X | A loss for square subsums, including arbitrary deletions

Use the ordinary part of the **original square greedy** expansion, with notation and [integer polynomial lemma from R52](../../round52/r52-X/report.md). Write $R_i$ for the remainder before root $n_i$ and $q$ for the reduced denominator of $R_0$. Start at any $n_0\ge5$. Assume $R_{k+1}>0$. For integers $w_i,b$ of absolute value at most $W\ge1$, $w_0\ne0$, consider
$$
 T=\sum_{i=0}^k w_i/n_i^2+b R_{k+1}.
$$
If $T/w_0$ is a rational square (zero allowed) then **either**
* $b=0$ and every $1\le i\le k$ with $w_i\ne0$ has a D edge immediately before it, **or**
* for $Z=n_t^{1/2^{t-1}}$ with any later root $t\ge k+1$, or $Z=(4q_{k+2})^{1/2^{k+2}}$ if $R_{k+2}>0$,
$$
 \boxed{ Z\le 8 W^{1/4} q^{1-1/(192\cdot 2^k)}. } \tag{1}
$$

**Terminal corollary.** For a terminating ordinary expansion take any set of at least two roots, not necessarily adjacent, of index diameter m. If the sum of their inverse squares is square, (1) holds with $W=1,k=m$ for the last root and the original denominator. Indeed shift to the first selected root. When the final root is selected, use $k=m-1,b=1$ since the final remainder equals that term. Otherwise use $k=m,b=0$. In the exceptional case there is a D edge; [R52 §4](../../round52/r52-X/report.md) already gives the stronger loss at termination via its eventual exit. Transfer back via $4q_j\le(4q_0)^{2^j}$ as there. The result applies also to signed or weighted selections satisfying the normalized square condition, with the factor $W^{1/4}$. In particular it handles an arbitrary deletion pattern in a short prefix **while keeping the whole tail**: take b=1 regardless of the number of terms remaining. A sum consisting solely of the final term is excluded.

## Proof

Use $P_i,B_i,C_i,Y_i,F_i$, $X_0=a n_0$, $L=4q/Z\ge1$ from R52. Define rational functions
$$
 r_i=C_iP_i/Y_i,\qquad d_i=C_iP_i/F_i .
$$
They evaluate to $R_i,1/n_i^2$ at $X_0$, and satisfy $r_i-d_i=r_{i+1}$ identically by $Y_{i+1}=Y_i F_i$ and $C_{i+1}=C_i^2P_i$. Denote the corresponding weighted sum by $T(X)$. Put $D=Y_{k+1}=Y_0\prod_{i=0}^k F_i$. Then
$$
 f=w_0 D^2 T(X)
$$
is an even integer polynomial of degree $2d=2\deg D-2$ with leading coefficient $c^2=(a w_0)^2$, since $F_0=X^2$ and all other terms decay at least as fourth powers at infinity. Here $d=2^{k+2}-1$. If $T/w_0$ is square, $f(X_0)$ is a rational square and an integer, hence an integer square. Put $c=a|w_0|$. The polynomial $g(X)=c^{2d-2} f(X/c)$ is monic integral: the next-to-leading coefficient vanishes. Its value at $c X_0$ is again square.

If $b\ne0$, $T(X)$ has a simple pole at each root of $Y_0$ by coprimality, so f cannot square. If $b=0$ and some selected $F_i$, $i>0$, is not a square polynomial, it has a root of odd multiplicity (monicity and characteristic zero); no other term has a pole there. Again f cannot square. By R52 §3 these cover precisely the cases outside the stated exception. That exception is not a converse: e.g. on a D edge with $A=aP_1$, $F_1=(X^2-A/2)^2$, and
$$
 (d_0+2d_1)/d_0=(X^2+A/2)^2/(X^2-A/2)^2 ,
$$
whereas weight 1 instead of 2 gives numerator $X^4+A^2/4$, not a polynomial square.

To bound the roots of f, for $|X|>4\sqrt W L^4$ we have $|Y_0|>15W L^8$. Inductively
$$ |Y_i|> 15 W L^{8\cdot2^i},\qquad |F_i|>14W L^{8\cdot2^i} $$
since $C_iP_{i+1}\le L^{7\cdot2^i}$. Hence $|r_{i+1}/r_i|=|C_iP_{i+1}/F_i|\le 1/(14W)$. In $T(X)/r_0$, the leading constant $w_0$ dominates: the other terms, with coefficients the consecutive weight differences (append b), have total modulus at most $2W/(14W-1)<1$. Thus every root of g has modulus at most $H=4 W^{3/2}L^6$, using $a\le L^2$. Outside the exception g is not square. By R52 §2,
$$
 q<X_0^2\le (cX_0)^2\le(16H)^{8d}\le (2 W^{1/4} L)^{192\cdot2^k}.
$$
This gives (1).

## Infinite paths

Under the **additional hypothesis** $\lim_i 2^{-i}\log n_i>0$, D edges eventually disappear by [R52](../../round52/r52-X/mass.md). For any fixed k, all sufficiently late windows then avoid *every* normalized square above with a nonzero later coefficient (including b), simultaneously even for $W\le q^{1/(96\cdot2^k)}$, where q is the local denominator. Indeed (1) would bound the ratio $\mu_{i+k+2}/\mu_i$ there by $1-1/(384\cdot 2^k)+o(1)$, whereas it tends to one. In particular for any fixed width no two distinct subsets of roots in such a window have equal sums (take the signed difference, shifting to its first nonzero term; a lone term cannot vanish), and no subset of at least two has square sum. The distinct-sums statement alone also follows from rapid growth. This does not give a forced square relation, an upper bound for all terminal words, or positivity of the limit.
