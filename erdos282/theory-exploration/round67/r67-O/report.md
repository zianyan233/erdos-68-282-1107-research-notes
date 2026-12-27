SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R67-O | Ordered payments or a price for merging them

In [R66 §3](../../round66/r66-O/report.md) one fresh step could simultaneously erase arbitrarily many primes. That example starts **above** their squared product. On a path arriving from below, large simultaneous erasures have an additive cost. This also gives a typical-start obstruction **without requiring a constant run**.

## 1. A deterministic inequality, including overlapping excursions

Take a finite segment of the original odd greedy fresh suffix, starting at numerator $a_0$. Track any finite set of distinct primes $\ge13$ dividing $b_0$ and exceeding $a_0$. Remove each permanently from the list at its first disappearance from the reduced denominator, even if it reenters later. All steps considered have output numerator at least two. Write
$$ E=\sum_j(a_{j+1}-a_j-3)_+. $$
At each removal step j with at least two tracked primes still present just before removal, write $p_j<q_j$ for the **two smallest still tracked**, $R_j$ for the product of those removed at j, and $x_j=a_j,\ y_j=a_{j+1}$. These are pre-removal data except for $R_j,y_j$. Then
$$
 \boxed{\sum_{j:\ x_j\ge p_jq_j} \frac{x_j}{p_jq_j}\ \le 24 E.} \tag{1}
$$
In particular
$$
 \sum_{\#\mathrm{removed}\ge2}R_j\le24E,\qquad
 \sum_{\mathrm{singleton}\ r_j>p_j}\frac{r_j^2}{p_jq_j}\le24E . \tag{2}
$$
In (2) the two costs may even be added. A singleton which removes the smallest need not cost anything. When rises are at most three, all removals are singletons in increasing order, with input strictly below the product of the next two primes in the list (when two remain). The conclusion is not that primes outside this fixed list disappear in that order.

**Proof.** By the [valuation and choice laws](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT.md), $R_j^2\mid g_j<x_j$ and $g_j y_j<2x_j$. Suppress j. For $p,q$ take the [short obstruction of R41](../../round41/r41-O/report.md), $p\le h\le pq$. Either $h,h+1$ are the two forbidden multiples and $h\equiv1\bmod3$, or $h,h+2$ are forbidden and $h\equiv2\bmod3$. Both cases persist at $h+3pqt,\ t\ge0$. A crossing of any such level from strictly below to it or above must have rise greater than 3 while the primes are present: among three landing places the only free one is a multiple of 3, accessible from below only by a rise of three from another multiple of 3. Adjacent numerators are coprime and rises odd.

For $x\ge pq$ count the levels in $(y,x]$. Crucially $h\ge q-2$, since one of the two forbidden multiples is a positive multiple of the **larger** prime. For $x<5pq$ we have
$$ y<10q/p<q-2\le h $$
since $p\ge13,q\ge17$ and $g_j\ge p^2$; the one level h suffices. For $x\ge5pq$ we have $y<2x/169$ and the count is at least $(x-y)/(3pq)-1\ge x/(8pq)$.

Charge each counted level to its **last** upcrossing through the input of this removal, starting at time zero. These crossings exist since the initial height is below p. Even if two removal intervals overlap in height, the same level cannot charge the same rise twice: after the first removal its output is strictly below that level, so the later removal requires a fresh crossing. A rise of size v greater than three covers at most $v\le3(v-3)$ levels. This gives (1). For a multiple removal, $R_j\ge p_j q_j$ and $x_j>R_j^2$; for an out-of-order singleton $r_j\ge q_j$, $x_j>r_j^2$. This proves (2). In the capped case even a single crossing of h is impossible before either prime disappears, giving the sharper input bound stated above.

## 2. A typical-start theorem at arbitrary first passages

Fix fresh numerator a, $0<\alpha<1$, and constants $A,M>0$. Let $T=\min(B,H)\to\infty$, $Y=\exp((\log T)^\alpha)$ and $Z=T^{1/(\log\log T)^2}$. Apart from $O_{a,\alpha,A,M}(B(\log T)^{-A})$ reduced denominators $b\le B$, any first reach of numerator at least H with
$$ E\le Y^2/24 $$
requires at least $M\log\log T-1$ **distinct** steps each with $g_j>Y^2$ and $a_{j+1}/a_j<2/Y^2$. No cap on individual drops, no limit on delay and no eventual unboundedness are needed. For $E=0$ their tracked primes disappear in increasing order. For general E the missed order is constrained by (2).

Indeed choose K in the [R66 lower-tail sieve](../../round66/r66-O/report.md). At K there are at least $M\log\log T$ primes in $(Y,Z]$ dividing the actual denominator. The first K heights are bounded by $2^K a<Y$ for large T. Apply (2) from K. Any multiple removal costs more than $Y^2/24$ in E. If two primes survive to the first reach of H, at least $H/(3Z^2)-1$ levels from their single obstruction progression have been crossed, costing at least one third as much in E. This exceeds $Y^2/24$ for large T since $Y,Z=T^{o(1)}$. Thus at most one remains. The price per removal follows from $g_j\ge p^2$ for its erased prime p. In particular the [R66 simultaneous example](../../round66/r66-O/pay.py) does not eliminate the step-count conclusion in this regime.

## 3. What did not enter

The [restart experiment](restart.py) for a payment to 2 outside the small primes finds no excluded normalized input class from the first hit of each individual odd prime through 71. That weak test ignores higher powers and later hits; it does not prove a restart can continue. The argument above instead uses the path **before** the removal. Neither (1) nor (2) forces a general survivor to have small E, nor do many required drops contradict arbitrary subsequent recovery.
