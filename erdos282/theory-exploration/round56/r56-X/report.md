SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R56-X | Pulling the triple back to the original input

Work in the two windows and with the non-repeating square greedy process of [R38 §1](../../round38/r38-X/report.md). For a rational t write b(t) for the largest d with $d^2\mid\operatorname{den}(t)$, in particular $b(0)=1$. "Squarefree" refers to the reduced denominator. We prove the following at paper level.

* Among squarefree **initial** inputs terminating in an ordinary triple $5\le n<m<N$ whose own reduced denominator q divides nm, the entire list is
$$
 \boxed{3/65,\quad 17/65,\quad 3/442,\quad\text{and their translates by 1}.}
$$
No cutoff on prefix length, root or initial denominator is assumed.
* Let V be the lcm (empty value 1) of **all** roots strictly before any ordinary block of three, and $L=\operatorname{lcm}(V,b(t_0))$ at initial input $t_0$. Across both windows the number of terminating starts whose last three roots are such a block with $L\le H$ is $O_\eta(H^{5+\eta})$ for every $\eta>0$.
* Even without termination, for remainders $t_i,t_{i+3}$ just before and just after such a block, $n\ll\operatorname{lcm}(b(t_i),b(t_{i+3}))^{68}$. If both are squarefree then $n=5$ or 13. Thus the three-step separation is impossible from any ordinary root greater than 13. This does not exclude squarefree cuts farther apart.

## 1. Exact backwards search

Use [the four complete R55 triples](../../round55/r55-X/terminal.md). A single predecessor of a reduced $a/q$, $q=b^2c$, gives a squarefree sum with $1/h^2$ iff
$$ h=b,\quad (b,c)=1,\qquad b^2/\operatorname{rad}(b)\mid a+c.$$
Indeed at each prime of h the two denominator orders must coincide, since otherwise the larger one survives and is at least two. Outside h the order must already be at most one. In the resulting sum $(a+c)/(b^2 c)$ these conditions are sufficient. A greedy check is still needed, and at **multiple** predecessor depth the intermediate denominator need not be squarefree.

For each triple start at its reduced value and process $j=n-1,\ldots,2$ in that order. If the current suffix sum is R one can always prepend j, replacing R by $R+j^{-2}$; skipping j instead is permitted exactly when $R<j^{-2}$. This is the entire inverse of the forward decision at j, including the equality boundary. No extra window filter is needed: any finite subset of roots at least two sums to less than the infinite total. Including root 1 translates the list by one. [The exact tree](tree.py) gives the following lower-window counts, independently checked by [integer replay](../r56-redteam/square.py).

|triple|valid starts|squarefree starts|prefix of winner|
|---|---:|---|---|
|5,13,65|8|3/65|empty|
|10,26,130|26|17/65|2|
|13,34,442|42|3/442|empty|
|58,338,4901|615|none|—|

## 2. A smaller divisor search and a bound on separated cuts

Any three consecutive ordinary choices are a terminal triple for their own sum: subtract the same nonnegative future tail from each of the three inputs; the upper ceiling inequality persists, and each truncated input still contains its chosen term. Write $a/q=t_i-t_{i+3}$ for this sum, $w=q/(q,nm)$ and $z=nm/N=s/r$ in lowest terms. Retain the letters $J,h,\ell,g,l,g_0$ from R55. Put
$$ X=w^2 J,\quad Z=w^2z,\quad E=X^2+Z^2,\quad Y=l g_0.$$
Then $0<X<7w^2$, $r\mid w$, $Y\mid E$ and
$$ X n=(E/Y)^2+(wz)^2,\qquad m E=wY(n^2+z^2). \tag{1} $$
Indeed $E=h l^2 g_0$ and $h B\ell^2=n^2+z^2$ with $m=B\ell$. This eliminates the need to enumerate separate factors of Y.

We improve the R55 divisor bound to **$s\mid w X^3$**. At a prime of s let $d,u,x,y$ be the orders of $s,w,X,Y$. Suppose $d>3x+u$. Then r is a unit, E has order $2x$, and (1) gives $A=v_p(n)=3x-2y$ because $v_p(wz)=u+d>2x-y$. Since $A<d$, the second equation gives $B=v_p(m)=4x-3y+u$. If $y\ge x$, $A+B\le2x+u<d$, contradicting $s\mid nm$. Otherwise $B-A=x-y+u>u$, and $v_p(N)=A+B-d<B$. Thus m is the unique root of maximal order, and q has order $2B$, forcing $u=B-A$, again impossible.

In particular $E\ll w^6 X^6$, $n\le 2E^2/X\ll w^{34}$. To enumerate it suffices to take X, $r\mid w$, $s\mid wX^3$, $Y\mid E$ and test (1), $N=nm/z$, all greedy gaps and w directly. By R55, $w\mid b(a/q)^2$. Since denominators of differences divide the lcm, $b(a/q)\mid\operatorname{lcm}(b(t_i),b(t_{i+3}))$. This proves the stated separated-cut estimates. For distances one and two squarefree cuts already fail: the largest root has some prime to a strictly higher power than the other root (if any), hence a square survives.

## 3. Counting at bounded lcm, without bounding length

For a fixed L, there are $O_\eta(L^\eta)$ possible prefixes whose roots divide L. Indeed the opening consists of choices among 1 through 4 and a possibly empty consecutive string starting at 5, with at most $1+\tau(L)$ choices for its end. After the first skip at or above 5 all further choices are ordinary by R38. For fixed k there are at most $(k+1)\tau(L)^k$ choices for the last at most k ordinary roots. By $x_{j+1}/4>(x_j/4)^{3/2}$ the earlier ordinary roots have product at most
$$ 4^{O(\log\log(3L))} L^{3(2/3)^k}, $$
using $x_1\ge5$ and the geometric series backwards from the last root. The number of all ordered words of factors at least two with product at most U is $O(U^2)$, by summing inverse squares over words since $\sum_{j\ge2}j^{-2}<1$. Take k large in terms of $\eta$, then use the divisor bound.

For a terminal triple $b(a/q)\mid L$ by subtraction of the prefix, so $w\mid L^2$. R55 or (1) gives $O_\eta(w^{2+\eta})$ triples per w. Summing over divisors, prefixes and L proves the second assertion (rescale $\eta$). For fixed w and $V\le H$ the same argument gives $O_\eta(w^{2+\eta}H^{1+\eta})$ even without controlling the initial square part. These bounds do not control the lcm of a general prefix by the original denominator.
