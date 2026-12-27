SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R89-O | Many multiplicative directions on every high excursion

**Setting.** Consider a finite segment of the original fresh reduced odd greedy trajectory, with reduced numerators (heads) above one. Let A be the first head and H the maximum. The intervening **even heads and cancellation factors are unrestricted** unless explicitly stated. For an odd integer $x>1$ write $x=r^a$ with a maximal exponent a; the resulting odd r is called its base. Bases may be composite. The claim concerns powers of individual bases, **not** all products drawn from their prime support.

**Theorem (paper).**

* With at most n different bases among the odd heads, $H/A$ is bounded by a constant depending only on n, not on the bases, A, fees or length. In particular, a trajectory with unbounded heads cannot have all odd heads drawn from the positive powers of any finite set of integers.
* There is a quantitative bound growing with A in §4. For fixed A and $H\to\infty$ the number of different bases of odd heads is at least
$$
 \left(\frac1{\log(2\log 7/\log(\sqrt7/2))}-o(1)\right)\log\log H .
$$
* If all fees are squares, even just the bases of the odd heads congruent to **three modulo four** must satisfy the uniform bounded-gain assertion. The number of these bases is then at least
$$
                       (1-o(1))\log_2\log H
$$
for fixed A. With arbitrary fees there is an explicit alternative in terms of their nonsquare count. Both estimates come from a positive proportion of forced departures from every fixed list, not from a heuristic on the probability of a base.

All unspecified logarithms are natural. The result does not cover arbitrary multiplicative combinations of finitely many primes. Indeed [R88-O](../../round88/r88-O/report.md) constructs arbitrarily large finite gains with just three odd primes. This report does not settle termination.

## 1. A forbidden four-row turn

Consider odd and even heads
$$
         X\longrightarrow Y\longrightarrow Z\longrightarrow W
           \longrightarrow X',\qquad X,Z,X'\ \text{odd}.
$$
The fee on a row is its actual cancellation factor. Recall from [R82-O §1](../../round82/r82-O/report.md) that for consecutive heads $x,y,z$ with fees g,h the following hold:
$$
 gy<2x,\qquad ghxz\equiv-1\bmod\gcd(2y,8)\quad(y\text{ even}).
$$
With square fees $-xz$ is a unit square at every odd prime of y. Consecutive heads are coprime.

**Lemma.** If all four fees are squares prime to three, X and $X'$ cannot both be three times squares.

First the square tests imply
$$
                         (-Y/2\,/\, X)=-(W/2\,/\, X')                 \tag{1}
$$
in Jacobi symbols, where the left numerator is the integer $-Y/2$. For completeness, put $m=Y/2$. One has $(m/(XZ))=1$: for the odd part of m reciprocity cancels the sign from $-XZ$ being square there, since $XZ=-1\bmod4$; if m is even then $XZ=-1\bmod8$ handles the factor two. Thus $(-m/X)=(-1/X)(m/Z)$. At Z, $(m/Z)=(-W/2\,/\, Z)$ by the local square test. The same calculation through W and $(-1/(XZ))=-1$ gives (1).

For $X,X'$ three times squares, (1) says $Y=W\bmod3$ (both are units), since $-2=1\bmod3$. If Z is divisible by three this contradicts $-YW$ square there. Otherwise work modulo three. A denominator multiple of three cannot be removed on these rows as the fees are units, and the denominator at $X'$ is a unit. The two intermediate rows $Y,Z,W$ send a denominator b first to $t=b(b+Z)/Y$ and then to $t(t+W)/Z$ modulo three, since the square fees are 1 there. Nonzero t requires $b=Z$, hence $t=-1/Y=-Y=-W$ and the second output is zero, a contradiction.

In particular a four-row move $3^{2a+1}\to3^{2a+3}$ is impossible **with any fees**: the product of its fees is below $16/9$, thus one.

## 2. Two holes at a power of nine

Write consecutive odd heads of the segment in chronological order. If x is followed by z in this list and P is the product of the two intervening fees, then
$$
                     Pz<4x,\qquad P xz=-1\bmod4 .                   \tag{2}
$$
Fix $T=9^j$ with $j\ge1$. We say the list crosses its broad window if it has an odd head at most $T/24$ and later one at least $24T$. For the proofs below take the first such high crossing and the last such low cut before it.

### A. A test with arbitrary fees

Put $L=\sqrt7/2$, $C=4L$. In the narrow window $(T/C,CT)$ suppose every odd head encountered is of one of these forms:

1. $T/3$ or $3T$;
2. a square in $(T/L,LT)$;
3. $s/5$ or $5s$, where s is an even power of five in $(T/L,LT)$.

Then the broad crossing is impossible. Indeed take the first odd head above $LT$ after the low cut and the last below $T/L$ before it. These two boundary heads themselves must be in $(T/C,CT)$ by (2): the next head after the lower one is above $T/L$ and the previous one before the upper is below $LT$. They are therefore at most $T/3$ and at least $3T$ respectively, since $L/5<1/3$. They cannot be consecutive by (2). Each intervening odd head is a square in the central window.

Both outer links to the central squares have fee product one by (2), since the gain on each is greater than $3/L>4/3$. Thus neither boundary head can be of type 3: it would be 1 modulo four like the adjacent square. The boundary heads are exactly $T/3,3T$. Each link between two central squares has $P<4L^2=7$ and $P=3\bmod4$, hence $P=3$.

But a fee three requires that the incoming denominator already be a multiple of three, and it leaves a multiple of three: with raw gap $g y$ and denominator b, $g=\gcd(gy,b^2)$ and $b'=b n/g$ with $x n=b+g y$. If $3\mid g$, $3\mid b$, then $3\nmid x$ and $3\mid n$. Thus a fee of exactly three cannot clear this debt, and neither can a fee one. The final head $3T$ forbids that debt. There is therefore just one central square, giving the forbidden four-row move of §1.

### B. A narrower specification with a fee alternative

Set $R=16/3$. Suppose all fees between the two broad cuts are squares. Then the odd heads alternate between classes 1 and 3 modulo four by (2). The subsequence of class 3 starts below $T/6$ and ends above $6T$ on that interval (including a neighboring odd head if a cut itself is class 1). Consecutive terms of this subsequence are four rows apart and the later one is less than sixteen times the earlier.

It is impossible for every class-3 head in $(T/R,RT)$ to be $T/3$ or $3T$. Otherwise the first class-3 head at least $3T$ has a class-3 predecessor at most $T/3$. The strict factor sixteen forces the predecessor to exceed $T/R$ and its successor to be below $RT$. This is the forbidden four-row move. This test leaves all odd heads in class 1 entirely unrestricted.

## 3. A simultaneous difference packing

For a finite list of odd bases $r\ge5$ use circles of circumference $2\log r$, one per base, and normalized product length. The base 3 is free in both constructions. We choose a set $U_r$ in each circle. A number T is synchronized if $\log T\bmod 2\log r$ belongs to $U_r-U_r$ at every listed coordinate. Write $\mu$ for the product of the relative lengths of the sets, with empty product one.

**Packing A.** For $r\ge7$ let $m_r$ be the largest odd integer at most $\log r/\log7$, and let $m_5=1$. Take $m_r$ equally spaced open intervals of length $\log L$. Thus
$$
              \mu_A=\prod_r \frac{m_r\log L}{2\log r}.              \tag{3}
$$
For a difference within the same interval, T is within a factor L of an even power of r. For $r\ge7$ all other powers are outside $(T/C,CT)$ since $7/L=C$. For $r=5$ only the two adjacent powers besides the central one could occur, precisely the extra type in §2A. For a difference between distinct intervals, the centers' separation modulo $2\log r$ has distance at least $\log r/m_r$ from **every** multiple of $\log r$, since $m_r$ is odd. After allowing the interval lengths the distance is at least $\log 7-\log L=\log C$. No power of that r is in the narrow window. The only powers of three in it are $T/3,T,3T$. Thus at a synchronized broad crossing there must be an odd head in $(T/C,CT)$ outside the positive powers of 3 and of all the listed bases.

**Packing B.** For a list of bases $r\equiv3\bmod4$, $r\ge7$, take one open interval of length $\log r-\log R>0$ on each circle:
$$
             \mu_B=\prod_r\frac12\left(1-\frac{\log R}{\log r}\right).  \tag{4}
$$
A synchronized difference stays at distance at least $\log R$ from every odd multiple of $\log r$. Therefore no odd power of a listed base is in $(T/R,RT)$. At a broad crossing either an odd head in that narrow window is 3 modulo four and not a power of 3 or any listed base, or a nonsquare fee occurs within the crossing, by §2B.

**Counting the synchronized locations.** Let K be any power of nine. For $1\le k\le N$ test $T=K^k$ and let M count the synchronized k. Then
$$
                             M\ge\mu(N+1)-1 .                         \tag{5}
$$
Indeed consider the $N+1$ translates of $\prod U_r$ by $j\log K$ in all coordinates, $0\le j\le N$. Each translate intersects at most M earlier ones since each such positive difference is synchronized. Color in this order with $M+1$ colors, avoiding all colors of earlier intersections. A largest color class has at least $(N+1)/(M+1)$ pairwise disjoint translates, which proves (5) by measure. This needs no independence or nonresonance of the logarithms.

## 4. Explicit finite and asymptotic consequences

Take K to be the least power of nine at least $\max(6561,48A)$ and set
$$
              N=\max(0,\lfloor\log_K(H/48)\rfloor).
$$
Truncate upon first attaining H. For $1\le k\le N$ the broad crossing exists: the first odd head is $<2A$ and the last $>H/2$. The chosen crossing segments are disjoint in rows. Indeed the first high odd head for T is $<96T$ by (2), which is less than the next low threshold $KT/24$. The narrow windows are also disjoint in value.

For **any** prescribed lists, it follows that at least $\mu_A(N+1)-1$ distinct odd head values occur outside the first power list; for the second test at least $\mu_B(N+1)-1-F$ distinct class-3 head values occur outside its list, where F is the number of nonsquare fees. A negative bound is vacuous. In particular using the actual different bases other than three gives
$$
          \mu_A(N+1)\le1,\qquad \mu_B(N+1)\le1+F,                     \tag{6}
$$
where the B list is only the bases of class-3 odd heads other than powers of three. Their exponents are odd and their bases 3 modulo four.

As the number n of different listed bases grows,
$$
 \log(1/\mu_A)=n\log(2\log 7/\log L)+O(n/\log(n+2)),\qquad
 \log(1/\mu_B)=n\log2+O(n/\log(n+2)).
$$
In each estimate n refers to the respective list. This follows directly from (3),(4): each large r contributes the indicated constant plus $O(1/\log r)$, and distinct integer r's have total error of the stated size by splitting at $\sqrt n$. With A fixed, $\log(N+1)=\log\log H+O_A(1)$, proving the two asymptotic bounds. In the second estimate, $F\le(\log H)^\gamma$ with fixed $0\le\gamma<1$ still forces $(1-\gamma-o(1))\log_2\log H$ different class-3 bases.

## 5. Uniform gain independent of the initial scale

First fix the list of bases. Synchronized locations $T=9^j$ have bounded gaps in j. To see this, let v be the vector with all coordinates $\log 9$ in the product of circles. The closure of $\{jv:j\in\mathbb Z\}$ is compact, and $\prod(U_r-U_r)$ contains an open neighborhood of zero. Its translates by integer multiples of v cover the closure, so finitely many suffice. Hence each integer j is within a bounded distance of a synchronized index. This proof is independent of the starting scale. Choose one T with $T\ge48A$ and $T/A$ bounded solely in terms of the list. If $H\ge48T$, §2 and §3 give a contradiction for a segment using only this list, in either regime (in B requiring square fees). So every fixed finite list gives a finite gain bound.

Uniformity over all lists of a given cardinality follows separately. In A take the selected subsequence to consist of all odd heads; in B take just class-3 odd heads under square fees. The later of successive selected heads is less than $J=4$ or $J=16$ times the earlier, respectively. Before the first and after the last such head the endpoint factors are at most 8 each, since there are at most three intervening rows at either end. A segment without a selected head has at most three rows.

Induct on the allowed number n of bases, **including** 3. Let $B_{n-1}\ge1$ bound the gain over every subsegment with at most $n-1$ selected bases. If a permitted base $r>J^2B_{n-1}$ occurs, consecutive selected occurrences of its powers have later-to-earlier ratio at most $J^2 B_{n-1}$ by deleting the two exterior links and applying the induction hypothesis in between (if no other selected head intervenes, use J). Thus powers of r cannot increase from one occurrence to the next. Before the first and after the last occurrence the intervening selected heads have at most $n-1$ bases, costing at most another $B_{n-1}$ on each side and a factor J for each connecting link. Including the endpoints gives a uniform bound, for example $64J^2 B_{n-1}^2$. If no such large base occurs, only finitely many lists remain, already covered by the compactness argument. The empty-list case is the segment without selected heads. This proves existence of a uniform constant; (6), not this compactness proof, gives an explicit scale-dependent estimate.

**Checks.** [audit.py](audit.py) exercises the four-row residue obstruction, the fee-three debt, the circle packings with exact power inequalities and the counting bound on sample lists. The proof itself does not use a computer search.

