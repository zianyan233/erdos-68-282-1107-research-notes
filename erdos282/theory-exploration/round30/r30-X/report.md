SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R30-X | Exact and near-square two-root norms

On the strict square-greedy suffix let $R=a/b,\ S=R-1/n^2,\ W=S-1/m^2$ be consecutive positive reduced remainders, $a'$ the numerator of $S$. Use $h^2=n^2-1/R,\ H^2=m^2-1/S$ and $P=m^2+n^2$. This is the **unscaled** norm (it differs from [R29](../../round29/r29-X/report.md) by a square). A return means $W/R$ is a rational square, not that $S$ has the same class.

**Results.**

1. If $a=1$ and there is a return then $P$ cannot be a square. This is local, with no hypothesis on later numerators.
2. At these unit returns for large $n$, the next square exceeds $P$ by at least $(2^{-1/4}-o(1))n^{1/4}$. If the entire infinite suffix has subpower numerators, the gap down to the previous square at these returns is at least $n^{4/9-o(1)}$.
3. Without any class condition, for $X\le n<2X$ and $a,a'\le X^{o(1)}$, the number of different root pairs with $P$ exactly square and $h\ne 2(\sqrt P-m)$ is at most $X^{1/2+o(1)}$. For a band $|Y^2-P|\le X^\delta$ with $0\le\delta<3/4$, excluding the same equality $h=2(Y-m)$, the bound is
$$ X^{\min(1/2+\delta,\ 1/4+\max(1/2,\delta))+o(1)} . $$
For the exact square this exception cannot occur sufficiently late on a subpower-numerator suffix. For positive offsets it never occurs. The count is over possible root pairs, not the number of rational inputs or an assertion that the trajectory distributes uniformly over them.

## 1. Exact identities and a local exclusion

Write $Y=m+k$, $s=Y^2-P$ and $d=4k^2-h^2$. Then
$$
 n^2=k(2Y-k)-s,\qquad
 h^2 H^2=(4k^2-d)(Y^2-s)-n^4
 =4k(k^2+s)Y-dY^2-(k^2+s)^2-h^2s . \tag{1}
$$
In a return $D=hH=nm\sqrt{W/R}$ is rational. Thus $h^2=(D^2+n^4)/P$ is a ratio of sums of two rational squares. Every prime $3\bmod4$ has even valuation in such a ratio, by stripping common factors. Consequently $d=1$ is impossible since $4k^2-1$ is $3\bmod4$.

Take $a=1$ and $s=0$. Here $d$ is integral. The case $n=2$ has no positive integer $m$ with square norm since $(Y-m)(Y+m)=4$, so take $n\ge3$. If $k=1$, $Y=(n^2+1)/2\ge5$. By strictness $H^2<2m-1$,
$$
 4-4/Y+1/Y^2<h^2=\frac{(2Y-1)^2}{Y^2-H^2}
 <\frac{(2Y-1)^2}{Y^2-2Y+3}<5 .
$$
Thus $h^2=4$, but $D^2=4Y^2-n^4=2n^2+1$ is $3\bmod8$ since $n$ is odd.

For $k\ge2$, rearranging (1) gives
$$ d(Y^2-H^2)=4k^3Y-k^4-4k^2H^2>0 $$
since $H^2<2(Y-k)-1$, $Y>k$ and $(4k-8)Y+8k+4-k^2>0$. Also $d<4k^3/Y=8k^4/(n^2+k^2)$. We have $m>n(n-1)/\sqrt{2n-2}$ since $h^2\le2n-2$, so $k<n^2/(2m)$ implies $2k^2<n^2/(n-1)$ and $n\ge2k^2-1$. Thus $d<3$. If $d=2$ then $4k^2-2=h^2<2n-1$ gives $n\ge2k^2$, implying $d<2$ instead. The remaining $d=1$ was excluded. This proves 1.

## 2. Which side of a nearby square?

Fix $\epsilon>0$ and suppose $|s|\le n^{1-\epsilon}$. Since $1/a\le h^2<2n$, $m\sim Y\sim n^2/h$ and $k=(n^2+s)/(Y+m)\sim h/2$, uniformly. In particular $k\ge1$ for large $n$. From (1), using $H^2<2m$ and $k=O(\sqrt n)$,
$$
 d=\frac{4k^3}{Y}+O\left(\frac{|s|}n+\frac1{\sqrt n}\right)
 =\frac{8k^4}{n^2}+O\left(\frac{|s|}n+\frac1{\sqrt n}\right). \tag{2}
$$
Indeed $4k|s|/Y=O(|s|/n)$, $(k^2+s)^2/Y^2=O(1/n)$, and $h^2H^2/Y^2=O(1/\sqrt n)$. Thus $-o(1)\le d\le2+o(1)$. On unit returns only $d=0,2$ remain.

If $d=0$ then $h=2k$ and the rounding offset of [R28-X §1](../../round28/r28-X/report.md) is
$$ c=2m-2n^2/h+h=k+s/k<2. $$
The strict upper bound follows directly from the ceiling and needs no numerator hypothesis. Positive integral $s$ is impossible, since $k+s/k\ge2$. On a subpower-numerator suffix, R28 applies since $h$ is rational, giving $h\ge n^{2/9-o(1)}$ even on the halving branch. Then $s<2k-k^2$ gives the claimed negative-side bound. When $s=0$ the same argument excludes this exception eventually.

If $d=2$ then $k\sim\sqrt{n/2}$ and $j=n-2k^2\ge0$ by strictness. Equation (1) implies $Y<2k^3$ for $s\le0$ (use $4kY>h^2$). But then $Y=(n^2+k^2+s)/(2k)>2k^3$ because $|s|=o(k^2)$. Thus $s>0$ and $Y<2k(k^2+s)$, so $n^2<4k^2(k^2+s)$, and $0\le j<s$. Also $k\mid j^2+s$. This gives $k\le j^2+s\le s^2+s$ and proves the positive-side bound. To obtain 2 it suffices to take $\epsilon=1/4$; larger distances already satisfy both bounds.

## 3. Sparse root pairs

In the band under consideration $d=\ell/a$, integral $\ell$ of size $X^{o(1)}$. If nonzero, (2) makes it positive and forces $k=X^{1/2+o(1)}$. There are $O(\sqrt X)$ choices of $k$. At fixed $k,\ell,a$ the estimate (2) restricts $n$ to an interval of length $X^{\max(1/2,\delta)+o(1)}$ by the derivative of $8k^4/n^2$. Each $n$ determines at most one $m$ because $h^2$ is already fixed.

First fix $s$ and use $n^2\equiv-s\bmod k$; only $X^{o(1)}$ copies of a residue occur since now (2) gives length $X^{1/2+o(1)}$ **only for $|s|\le\sqrt X$**, which is the only range where we use this estimate. For $s\ne0$ there are $\ll X^{o(1)}\sqrt{(k,s)}$ roots by prime powers (strip the common even valuation, with at most four unit roots at 2). Summing over $k\le C\sqrt X$ costs $X^{1/2+o(1)}$ per $s$, by summing over divisors of $|s|$. For $s=0$ write $k=r u^2$ with $r$ squarefree; there are $u$ roots modulo $k$, whose sum is $O(\sqrt X\log X)$. This proves the first bound for $\delta\le1/2$, including the exact norm.

Independently put $B=a h^2=4ak^2-\ell=X^{1+o(1)}$ with $(B,a)=1$. Since $1/S=a n^4/B-n^2$, we have $B\mid a'n^4$. Thus $B/(B,a')\mid n^4$, forcing $n$ to be a multiple of a fixed integer at least $X^{1/4-o(1)}$ for given $k,\ell,a,a'$. Summing the interval count over these parameters gives the second bound, which is stronger for $\delta>1/2$. This proves 3.

[Original exact check](right.py) · [near-square sweep](band.py) · [independent subtraction and triangle enumeration](../r30-redteam/audit_x.py). Neither the gap nor the count rules out returns far from squares. A near-square return is possible, e.g. $(n,m,k,s)=(56,312,5,9)$ with $a=1,h^2=98$.
