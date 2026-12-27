SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R45-O | A multiscale packing alternative before the first erasure

Use the original odd problem and [R44's oriented intervals](../../round44/r44-O/report.md). The new estimate uses only **two-prime** periods. It does not assume that a third prime is random on an interval shorter than the three-prime period. It improves the square-root crowding threshold in R44 by a fixed power, and permits a growing factor in the total excess. We do **not** unconditionally exclude the crowding alternative.

Let $D=\lfloor(\log X)^{1/100}\rfloor$, $\eta=1/100000$, $k\ge X/(\log X)^{11/10}$, and let $\mathcal P$ be k primes of $[X,11X/10]$. Let F consist of the positive integers up to $2X^2$ divisible by at least one of these primes. As in R44 use the smaller reflected solution y for each unordered prime pair with gap $8\le d\le D$, $d\equiv2\bmod3$, so $y\equiv2\bmod3$, $y,y+d\in F$. The demand interval is the closed integer interval $[y,y+d+4]$. Count labels, including their prime pairs, when counting demands.

**Packing alternative.** For all sufficiently large X consider the 3000 scales
$$
 b_j=\lfloor D^{0.64+8\eta j}\rfloor,\qquad 1\le j\le3000,
$$
and at each scale b take gaps $b/2<d\le b$. Allow arbitrary deletion of at most $k^2 b/100$ demands at each scale. Then either

1. the retained intervals have more than $3k^2D^\eta$ pairwise disjoint members, or
2. at **at least 1000 different scales** there are at least $k^2 b/50$ retained demands with
$$
 \#(F\cap[y-4b,y+4b])>\sqrt b\,D^\eta . \tag{1}
$$

This is a statement about many crowded pairs, not just the maximum over all intervals. The small exponents are chosen to leave explicit room in the proof; these parameter choices give no practical threshold in X.

## 1. If packing fails, the low-occupancy endpoints have small quadratic mass

If the first alternative fails there is a set H of at most $3k^2 D^\eta$ integer sites meeting every retained interval. Choose the smallest right endpoint, discard all intervals containing it and repeat: the chosen intervals are disjoint, and their right endpoints cover the whole collection.

Call a label low if it fails (1). Write S for the union of the **two endpoints** y and $y+d$ of all retained low labels at all scales (not the end of the four-level guard). At one scale all endpoints assigned to a given site z in H lie in $[z-b-4,z+b]$. If it serves any low label, this entire range lies within $4b$ of that label's y. Thus
$$
 |S|\le 3000 |H|D^{0.44+\eta}\ll k^2 D^{0.44+2\eta}.
$$
Cut the line into half-open integer bins of length $h=\lfloor D^{0.55}\rfloor$, aligned at 0. For a finite set V define
$$
 \mathcal E(V)=h^{-1}\sum_I |V\cap I|^2 .
$$
Then
$$
 \mathcal E(S)\le |S|/h+6k^2\le7k^2 . \tag{2}
$$
Indeed for a fixed positive gap less than h, two distinct sites of F at that gap cannot use the same prime. For each ordered prime assignment their first site follows one class modulo a product at least $X^2$ and hence has at most three choices up to $2X^2$. Count both orders of the sites in a bin. The diagonal in (2) is small **only after restricting to S**. Using all of F at this point need not give this bound.

## 2. Paying every scale near the same sites is impossible at low occupancy

Put $\tau=D^{-4\eta}$. At scale b call endpoints near if their distance to H is at most $\tau b$. The union of bins containing near sites has total length $\le 4 |H|\tau b$ for large X, since $h=o(\tau b)$ uniformly. By Cauchy and (2), it contains at most
$$
 \sqrt{4 |H|\tau b\,\mathcal E(S)}
 \ll k^2\sqrt b\,D^{-3\eta/2}
$$
members of S. Each such member occurs as endpoint in at most $4\sqrt b D^\eta$ low labels at that scale. Indeed if there is one, all its possible partners lie within b of the given member, hence in the $4b$-neighborhood of that first low label's y. Each site has at most two prime divisors in the band, and the orientation and gap are determined by its ordered position. Thus retained low demands with **either** endpoint near number $o(k^2 b)$.

For the remaining low demands both endpoints lie in
$$
 S_j=\{x\in S:\tau b_j<\operatorname{dist}(x,H)\le2 b_j\}.
$$
The sets $S_j$ are disjoint since $\tau b_{j+1}/b_j\to\infty$. Thus $\sum_j\mathcal E(S_j)\le\mathcal E(S)$. The number of these demands at scale b is at most
$$
 4(2\lceil b/h\rceil+1)\,h\,\mathcal E(S_j)\le12 b\,\mathcal E(S_j).
$$
For each of the indicated bin shifts sum the product of bin counts, using Cauchy, and allow at most four labels per endpoint pair. There is no multiplicity assumption on how many intervals can share a site of H.

Initially each scale has $(1/12+o(1)) k^2 b$ demands by counting the allowed gaps. At a scale failing alternative 2's required count, even after deletion and removal of high labels and near endpoints, at least $k^2 b/20$ remain for large X. Therefore each such scale costs at least $k^2/240$ in (2). There are at most 1680 such scales, proving the stated alternative.

## 3. Back to the original greedy trajectory

On a segment going from below X to at least $2X^2$ with all these primes persistent, take the demands not crossed in the sense of R44 as the deletions. By [R44 §3](../../round44/r44-O/report.md) there are at most
$$
 k D X(\log X)^{-5/4+9/100+o(1)}
 \le k^2 D(\log X)^{-0.06+o(1)}
$$
in total, which is $o(k^2 b)$ even at the smallest scale. Every remaining interval contains an integer level crossed by a rise larger than three. Disjointness charges different levels; the union of such levels has size at most $3E$, $E=\sum(\Delta a-3)_+$. Thus either $E>k^2D^\eta$ or the high-occupancy conclusion holds.

For $k\ge3X/(\log X)^{11/10}$ tracked primes at the start, apply this until at least $k-1$ of them have been erased once, assuming this happens. If $E\le k^3D^\eta/100$ on that segment, then for $\gg k$ different stages the crowding alternative is necessary on the remaining band. Indeed, as in [R41 §§1–2](../../round41/r41-O/report.md), a tall stage among the first $\lfloor k/2\rfloor$ costs $\gg X k^2$ and a low stage costs $\gg k X$ there. Since $kD^\eta=o(X)$ by the elementary prime count upper bound, there is no tall stage and only $o(k)$ low ones. Otherwise restart below X with exactly one fewer tracked prime. Among the intermediate stages at most $k/25$ can cost more than $(k/2)^2D^\eta$. The argument counts stages separately; it does not assume the crowded sets at different stages are disjoint.

**Remaining gap.** We have not shown that large prime factors fail to crowd as in (1). The estimate for every fixed gap is compatible with high occupancy on a small exceptional set. The third-hit counts in [the initial experiment](packing.py) concern only strictly internal hits and do not check (1) asymptotically.

[Finite geometric checks](../r45-redteam/pack.py) · [audit](../r45-redteam/report.md)
