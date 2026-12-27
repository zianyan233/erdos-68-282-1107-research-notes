SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R40-O | A finite payment bound with no global rise restriction

Use any finite segment of the fresh reduced suffix of a hypothetical **infinite** original odd greedy orbit. Let Y be the numerator at the beginning. There is no unboundedness assumption in the finite statement. Write L for the **number** of rises larger than three in the segment, irrespective of their size. Let X be sufficiently large, in particular $X\ge100$.

Select any prime powers $p^{h_p}$, one per base $p\ge X$, dividing the initial denominator. Join $p<s$ if $s\le2p^{h_p}$. Let $\tau$ be the minimum number of vertices whose deletion leaves no edges. During the segment erase a vertex at the first fall of its actual denominator exponent below $h_p$; it stays erased. If the initial graph is nonempty and all edges have been broken by the end, then
$$
 \boxed{\quad \tau\le 1+L-\mathbf1_{Y<X}+
 \frac{\log ((\max(X,Y)-50)/(X-50))+L\log 2}{\log (X^2/2)} .\quad} \tag{1}
$$
For k primes in $[X,2X]$, $\tau=k-1$ if $k\ge2$. Disjoint groups at different scales can be charged **together** by summing their sizes minus one. In particular, if $Y<X$ and the number of clustered primes is large, almost one exceptional rise per excess prime is required. The analogous [R39 estimate](../../round39/r39-O/report.md) required a permanent rise cap, and paid for powers rather than just vertices.

If an initial edge $p,s$ remains, every height in the segment is less than
$$ 2^L Y+3ps(2^{L+1}-1). \tag{2} $$
Thus a visit above (2) with ps replaced by the maximum edge product suffices for (1); on an unbounded trajectory either the edges are eventually broken or there are infinitely many exceptional rises. A bound on the *number* of such rises has not been proved.

## 1. Localize the two-prime obstruction

Use the [fresh step and valuation laws](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT.md) and [short obstruction (G8)](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/R2_GROWTH.md). While both primes persist, on a stretch with no exceptional rise the gain from its beginning is less than $3ps$ by the shifted CRT obstruction [recalled in R39](../../round39/r39-O/report.md). Each exceptional rise multiplies height by less than two. Summing the intervening geometric series gives (2).

We need a local reading of (G8), **not** an assumption that future rises after the segment are small. If a stretch starts with numerator $y<X$ and a surviving edge $p<s$, and lasts until the first fall below one of their selected exponents, it must contain an exceptional rise. Here are the details. Otherwise use the short CRT barrier $z\in[p,ps]$ of [R35 §2](../../round35/r35-O/report.md). All heights through the input of that fall are below z. The loss at s alone costs at least $s^2>ps$. With $H=p^{h_p+1}$, the cancellation g at the fall is therefore divisible by H and
$$ H\le g<a<z\le ps\le2H. $$
Thus $g=H$ and the output numerator is below four. On the last stretch above $H/2$ to this input, intervening cancellations are below eight by $g_i a_{i+1}<2a_i$, so no prime disappears. Choose a level $3H/4+O(p)$ divisible by p, 1 modulo 3 and 2 modulo 5. It is crossed inside that stretch for sufficiently large p. As in [R35 §4](../../round35/r35-O/report.md), if the level is T, the only crossing is $T-2\to T+1$; the preceding jump v is one of $-1,1,3$ (the level itself is forbidden, and the earlier height is below T). Cancellation on that preceding step is one because the two heights differ by at most three. The relation $v d_{\rm prev}^2\equiv 3\bmod(T-2)$ forces $v=3$ modulo the test prime 5 by quadratic residues. These two consecutive rises by three force the denominator to be divisible by 3, persisting through the payment since $3\nmid H$. Output 3 is then impossible, and output 2 on an infinite survivor must next go to 3 with cancellation one, again impossible. The latter step needs no cap beyond $g_i a_{i+1}<2a_i$. This contradiction proves the local assertion, including when actual exponents temporarily exceed the selected ones.

## 2. An event estimate that telescopes

Ignore isolated vertices. An event erases r incident vertices at once, $r\ge1$ (incident before erasure). Let y be the height just after the previous event, initially Y; let z be the output and l the number of exceptional rises from y through this event. Take one erased p and a neighbor s, now in either order. By (2) and the step laws, with $b=2^l$,
$$
 a<b y+3ps(2b-1),\quad g\ge p^{h_p+1}X^{2(r-1)},\quad s\le 2p^{h_p}.
$$
The order in g at p is at least $h_p+1$ even for partial loss. Thus
$$
 2\le z < \frac{2b y}{X^{2r}}+\frac{12(2b-1)}{X^{2(r-1)}}. \tag{3}
$$
Crucially, divide the additive $3ps$ by the paying prime's own power **before** replacing powers by X.

Put $V(y)=\max(X,y)-50$, $t=2/X^2$. Then
$$ V(z)\le b t^{r-\mathbf1_{z<X}-\mathbf1_{l\ge2}} V(y). \tag{4} $$
For $z\ge X$ and $b\le2$, subtract 50 from (3), using $12(2b-1)\le36$ and $50bt^r\le1$. For $z\ge X$ and $b\ge4$, (3) is bounded by $bt^{r-1}(ty+24)$ and $ty+24\le V(y)$ since $y\le2V(y)$ and $V(y)\ge50$. For $z<X,r=1$ the result is immediate. For $z<X,r\ge2$, if $bt^{r-1}\ge1/24$ then $b\ge4$ and $bt^{r-2}\ge1$. Otherwise the additive term in (3) is below one, forcing $bt^r y>1$ and hence $bt^{r-1}V(y)>1/(2t)>X$. This proves (4).

Let R be the sum of r up to the event destroying the last edges, so $R\ge\tau$. A low output except the last requires a distinct **following** event with $l\ge1$ by §1. If $Y<X$ the first event requires one too. Hence
$$
 \sum\mathbf1_{z<X}+\sum\mathbf1_{l\ge2}
 \le1-\mathbf1_{Y<X}+\sum(\mathbf1_{l\ge1}+\mathbf1_{l\ge2})
 \le1-\mathbf1_{Y<X}+L.
$$
Multiply (4), using $V(z_{\rm last})\ge X-50$ and $\prod b\le2^L$. This gives (1). Steps after the last event only increase the right side.

[Single payments](jumps.py) · [event test](charge.py) · [review](../r40-redteam/report.md)
