SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R98-X | A two-cut obstruction on the true reduced denominators

This time the data are the **actual reduced denominators** $B_i$ of the rational pre-root remainders $R_i=A_i/B_i$. They are neither raw lifted denominators nor LCMs. The setting is the original square-greedy trajectory. There is no lower growth hypothesis beyond the ordinary cells and no hypothesis on the numerator sequence.

**Theorem.** There are absolute $\epsilon>0,P,n_*$ as follows. On any late ordinary segment with $n_i\ge n_*$ and $B_i\le n_i^{41/10}$ label each cut by an arbitrary positive rational $\delta_i$ of absolute logarithmic height $\le\epsilon\log n_i$. Put
$$
 \chi_i=[B_i^2-4\delta_i]\quad\text{in }\mathbb Q_{>0}^\times/(\mathbb Q^\times)^2 .
$$
Then:

1. Adjacent symbols agree **if and only if** $B_i^2/\delta_i=B_{i+1}^2/\delta_{i+1}$. In particular at constant label 1 this means equality of the reduced denominators, not just a common squarefree part. Three consecutive symbols cannot all agree.
2. Every ordered pair of **distinct** symbols occurs at most P times. In testing one pair the labels may even be chosen separately at each occurrence.
3. In W consecutive such states the number of symbols is $\gg\sqrt W$ and their rank is at least
$$
 \boxed{\qquad \tfrac12\log_2 W-O(1).\qquad}
$$

On any infinite rational orbit the onset and height conditions hold eventually by the elementary growth and denominator bounds of [R7-X §1](../../round7/r7-X/report.md). This is a necessary condition on all such orbits. For example, even choosing any positive integer $h_i\le n_i^{\epsilon/2}$ separately at each cut, the classes of $(B_i-2h_i)(B_i+2h_i)$ satisfy the conclusions, by taking $\delta_i=h_i^2$.

Unlike [R97-X](../../round97/r97-X/report.md), only pairs are needed: the exact gcd of neighboring reduced denominators supplies a fixed positive fraction of their heights. For the distinct-field part we use its packet form of the quantitative Subspace Theorem, but none of the formal Lambert series machinery.

## 1. An unconditional neighboring gcd

Write the roots as $n,m$, the states as $A/B,A'/C$ in lowest terms and $G=\gcd(B,C)$. Let $D=AC-A' B$, so
$$
 n^2 D=BC,\quad (D,B)=(D,C)=G,\quad D\mid G^2 .
$$
The gcd identities follow from reduction; the last assertion follows prime by prime from $D\mid BC$ and the gcd identities, or by removing G from both denominators. Thus
$$
 \log G\ge\tfrac12\log D=\tfrac12\log(AC)+O(n^{-1})\ge\tfrac12\log C+O(n^{-1}).
                                                                         \tag{1}
$$
Indeed $B/A=(n-O(1))^2$, so $D=AC\,B/(A n^2)$. This uses positivity of the second state. We also have
$$
 (n-1)^2\le B,\quad C\mid Bn^2,\qquad C\ge(m-1)^2\gg n^3.
$$
For sufficiently large n these and the upper bound on B imply
$$
 .49\le \log B/\log C\le 1.38 .                                       \tag{2}
$$
In particular the scales $\log n,\log m,\log B,\log C$ are comparable within absolute factors.

## 2. Normalized units and their common zero

For a denominator B and label $\delta$ put
$$ Y=(B+\sqrt{B^2-4\delta})/2,\qquad u=Y^2/\delta>1,\qquad X=-u .$$
Use $Z,v,Y_*=-v$ for the analogous quantities at C (we use $Y_*$ to distinguish the signed variable from the trace factor Y). Then
$$
 Y+\delta/Y=B,\qquad u+2+1/u=B^2/\delta,\qquad X-1=-BY/\delta .
$$
The field of u is exactly the labelled quadratic field, and its nontrivial automorphism inverts u. In the sequel we prove absolute constants by contradiction on sequences with $n\to\infty$ and both label heights $o(\log n)$. For such data
$$
 \log u=2\log B+o(\log C),\qquad
 \sum_{w\ {\rm finite}}|\log |u|_w|=o(\log C),                         \tag{3}
$$
and likewise for v, using product-formula absolute values. This follows from the monic quadratic of Y and the product of its two roots as in [R96-X §1](../../round96/r96-X/report.md). No symbol can be trivial: rational u would have absolute logarithmic height $o(\log C)$ by the finite-place estimate and product formula, contrary to its real size.

For fixed nonnegative integers a,b, the finite-place values of $X^a Y_*^b-1$ have the bound
$$
 \sum_{w\ {\rm finite}}\log
   \max_{(a,b)\in\mathcal T}|X^a Y_*^b-1|_w\le -\log G+o(\log C)        \tag{4}
$$
for any fixed finite set $\mathcal T$ of pairs. Indeed factor powers by $X-1,Y_*-1$, and use the displayed identities whose factors B and C both contain G. The excess positive log cost per place is bounded by a constant times the sum of the absolute log values of $Y,Z,\delta,\delta',u,v$ there, globally $o(\log C)$. By subtraction the same bound applies to a single $X^a-Y_*^b$.

## 3. The same field

If the two labelled fields are equal, the common quadratic automorphism inverts X and $Y_*$. For $r=1,2$ whenever $X^r\ne Y_*$, the product formula and (4) therefore give
$$
 \log G\le\tfrac12 |r\log u-\log v|+o(\log C)
          = |r\log B-\log C|+o(\log C).                              \tag{5}
$$
Here the product of the ordinary magnitudes of the two conjugates of the difference is at most $4\exp(|r\log u-\log v|)$.

With $q=\log B/\log C$, on $[.49,1.38]$ one has $\min(|q-1|,|2q-1|)\le .38$. Choose the minimizing r. Equations (1) and (5) force $X^r=Y_*$. Both signed variables are negative, hence $r=1$ and $u=v$. This gives the equality of part 1, whose converse is immediate by clearing the ratio: $B^2-4\delta$ and $C^2-4\delta'$ then differ by the square of $B/C$.

Two successive equalities would force the third denominator to equal $B^{1+o(1)}\le n^{4.1+o(1)}$. But the third root is $\gg n^{9/4}$ and its denominator at least $(n_{i+2}-1)^2$, giving $\gg n^{9/2}$. This is impossible. The sequential contradictions give absolute positive label tolerances and absolute onsets: otherwise one can take tolerance $1/M$ and $n\ge M$ for increasing M.


## 4. Distinct fields

We show there is an absolute bound on the size of a log-scale-separated collection of edges with one prescribed ordered pair of distinct symbols, even across unrelated admissible words. If there were no uniform choices of tolerance, separation, onset and bound, take for every large M a packet of M such edges at $n\ge M$ with label tolerances $1/M$ and successive log scales $\log n$ separated by factors $\ge M$. Within each packet the two distinct symbols are fixed. Use the ordered fields $E,F,k$ of [R97-X §§2–3](../../round97/r97-X/report.md) with $N=n$ and degree at most four; in this use the common fields of a packet are given by the two denominator symbols. The degree is four generically by §2. All the arguments of its packet rule and almost-unit separation concern elements in the common number field of a packet, not the particular source of the symbols.

The monomials
$$ T_{ab}=X^aY_*^b,\qquad 0\le a,b\le10 $$
are in distinct almost-unit classes modulo $F^\times$. In fact each quadratic generator can independently be inverted, so among the four conjugates of a nontrivial ratio there is one of log magnitude $|a-a'|\log u+|b-b'|\log v$. Its Weil height is at least a quarter of this, a positive multiple of $\log n$ by (2)–(3).

Use as coordinates $T_{ab}-1$ for all terms except 1, giving dimension $s=120$. At each real place omit a smallest absolute monomial $T_*$, and take as forms $T-T_*$ for every other monomial T, including the monomial 1 if not omitted. These are unimodular changes of differences; there are only finitely many choices. If necessary pass to the generic cell with fixed choices as in R97-X. Each ordinary absolute value is at most twice that of its assigned T. Summing over places and terms, the full monomial log sum at infinity is zero by the independent flips, so omitting the minima costs at most
$$
 5(\log u+\log v)+O(1)=10(\log B+\log C)+o(\log C).
$$
The finite maximum cost before multiplication by s is at most $-\log G+o(\log C)$ by (4). Thus the left side of R97-X (3) is at most
$$ (10(1+1.38)-120/2+o(1))\log C < -30\log C . $$
The packet Subspace Theorem rule gives a k-linear dependence among the differences. This is a nontrivial monomial relation over F, contradicting the separation rule of R97-X §4. This proves the uniform packet bound. On a single ordinary trajectory $\log n_{i+1}\ge 1.49\log n_i$ at the stated onset; partition the starts modulo a fixed integer as in R97-X §1 to remove the separation restriction. This proves part 2.

At least $\lfloor(W-1)/2\rfloor$ edges in W consecutive states have distinct endpoints by part 1. With D distinct symbols, part 2 bounds these by $P D(D-1)$. Since $D\le 2^{\rm rank}$, the remaining assertions follow.

## 5. Checks and boundary

Run **python3 -B verify.py** here. The script checks the exact gcd and denominator identities at ordinary edges, the rational slope bounds, and the independent-flip grid calculation. It does not estimate P. The result constrains the genuine denominator sequence without establishing any conflicting upper bound for the rank. It is not a solution of Erdős #282.

