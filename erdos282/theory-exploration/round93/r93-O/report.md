SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R93-O | Price of a nonsquare cancellation; sharp growth and word counts

Only finite fresh segments of the **original reduced odd greedy iteration** are counted. A word records the $n+1$ heads (reduced numerators) $x_0=A,\ldots,x_n>1$ and n cancellation factors $g_0,\ldots,g_{n-1}$. Fix $A>1$ and a set S of K odd primes, bounding the prime support of all heads by $S\cup\{2\}$. The odd starting denominator may vary. All logs in this note are natural.

## Results

1. Under a budget of at most F nonsquare cancellations, the number of words is at most the exponential of
$$
        \boxed{\left(\tfrac{K-2}{2}n+\min(F,n/2)\right)\log n+O(n)} .       \tag{1}
$$
For every $K\ge3$ one fixed pair $(S,A)$ attains this logarithmic count up to $O(n)$, **uniformly in the budget**, by words with fees only 1 and 3. All have exponential endpoint growth. For $K=2$ only the upper bound is asserted.

2. Instead impose $x_n\ge A\rho^n$ for fixed $1<\rho<2$, with no fee restriction. For $K\ge4$ the sharp logarithmic count, in the same upper-for-all, attained-for-some sense, is
$$
 \boxed{\begin{cases}
       \frac{K-1}{2} n\log n+O(n),&\rho<2/\sqrt3,\\[2pt]
       \left(\frac{K-2}{2}+\dfrac{\log(2/\rho)}{\log3}\right)n\log n
             -n\log\log n+O(n),&2/\sqrt3\le\rho<2.
       \end{cases}}                                                        \tag{2}
$$
Here A for the lower bound may also depend on $\rho$. In particular the second-order change already occurs **at** $2/\sqrt3$. The upper bounds hold for $K\ge3$. Constants may depend on $A,S,\rho$ but not on $F,n$.

The proof combines a support obstruction for two possibly distant centers, a quantitative cost for revisiting isolated prime powers, and one switch of inverse residue chains. These are counts of genuine finite words, not a construction of one infinite ordinary seed or a termination proof.

## 1. Two distant centers and a charge of at most two

Write $b$ for the reduced denominator at a row $x\to y$ of fee g, and N for its digit. Then
$$
 xN=b+gy,\qquad b'=bN/g,\qquad b(b+gy)=g x b',\qquad 0<gy<2x .
$$
The heads in adjacent positions are coprime and opposite in parity. The local turn test at an interior center with both incident fees squares says that the negative product of its two neighbors is a unit square at every odd prime dividing the center, and is $1\bmod8$ if the center is divisible by four. See [R82-O §1](../../round82/r82-O/report.md).

**Separated-center lemma.** Suppose some interior odd center X has support P and some interior even center Y divisible by four has support Q, with $P,Q$ partitioning $S\cup\{2\}$. Then these centers cannot both have only square incident fees. They need not be adjacent.

Indeed each neighbor of X has support contained in Q, and each neighbor of Y has support contained in P. Let U be the squarefree part of the product of Y's neighbors, and T that of X's neighbors. At Y we obtain $U\equiv7\bmod8$ and $(-U/t)=1$ for each odd prime t dividing T. Hence $(t/U)=1$ by quadratic reciprocity since $U\equiv3\bmod4$. Also $(2/U)=1$, so $(T/U)=1$. At X the test gives $(-T/U)=1$, impossible.

Use the bin and cost from [R92-O §1](../../round92/r92-O/report.md):
$$
 h_j=\lfloor\log_2 x_j\rfloor,\quad
 d_j=\max\{0,\#\operatorname{supp}(x_j)-1-\mathbf1_{\{v_2(x_j)=1\}}\}.
$$
Set $e_j=d_j$, subtracting one only when $j<n$, $d_j>0$ and $x_{j+1}=2$. A pair always has $e_j+e_{j+1}\le K-1$. Call an **interior** edge (both vertices interior) saturated if equality holds. Its supports then partition the full prime set, and its even member is divisible by four. Indeed a higher-than-two even member of order one loses a free coordinate; entering 2 loses one by the adjustment if necessary; leaving 2 leads to 3.

In a connected component of saturated edges the partition is constant by complementarity. By the separated-center lemma either **all** odd or **all** even vertices of that component are incident to a nonsquare fee. Choose that side and charge each edge to one such fee at its endpoint on this side. A fee on a saturated edge is so charged only at one endpoint, at most twice. A fee outside the saturated edges can be charged at both endpoints, but each has saturated degree at most one. Thus f actual nonsquare fees cover at most $2f$ saturated edges. Summing over pairs gives
$$
               \sum_{j=0}^n e_j\le \tfrac{K-2}{2}n+\min(f,n/2)+O(K).        \tag{3}
$$

With supports, dyadic types (odd, order one, higher), bins and fees fixed, a head has at most $(h_j+2)^{d_j}$ possibilities: fix all but one free exponent; in a half-open bin of ratio two the last is unique if it exists. The special head 2 is fixed. The omitted factors $h_j+2$ at entrances to 2 cost at most $\exp(O(n))$ in total since $h_j+1-h_{j+1}=h_j$ there and these nonnegative drops sum to at most $h_0+n$. The same sum bounds the number of bin sequences exponentially by stars and bars. The support and type choices cost only exponentially many, and the fee words likewise since
$$
     \prod_j g_j<2^n A,\qquad
     \#\{\text{fee words}\}\le (2^n A)^2\big(\textstyle\sum_{r\ge1}r^{-2}\big)^n .
$$
Together with (3) this proves (1) from above.

## 2. Two moving exponents in a short logarithmic interval

We record the elementary quantitative version of the rotation count. For fixed distinct primes p,q and fixed positive step sizes a,b in the exponents, put $\theta=a\log p/(b\log q)$. Among any N consecutive multiples of $\theta$ modulo one, the count in an arc of length $1/\log N$ is $O(N/\log N)$. In any arc of length $C/\log N$ for a sufficiently large fixed C it is $\gg N/\log N$.

In fact by pigeonholing and reducing fractions there is $u/r$ in lowest terms with $1\le r\le N$ and $|r\theta-u|\le1/N$. The distinct integers $p^{ar}$ and $q^{bu}$ differ by at least one, giving $|r\theta-u|\gg e^{-C_0r}$ (for large N, $u>0$ and $u=O(r)$). Hence $r\gg\log N$. Any block of r consecutive multiples lies within $1/N$ of a translated complete grid of spacing $1/r$, point by point. Bound a last partial block by a full block for the upper estimate, or discard it for the lower; the complete blocks cover at least half of N. This proves both estimates, also for any fixed multiple of $1/\log N$ on the upper side.

Two consequences:

* Given a bin with $h=O(n)$, a fixed support and type with cost $d\ge1$, the number of heads in a further interval of log length $1/\log n$ is $O(n^d/\log n)$. Choose all but two free exponents arbitrarily; vary one of the final two across an enlarged range of length comparable to n and apply the arc upper bound for the other. The order-one factor two, if present, is fixed.
* For $s\ge2$ independent prime exponents in fixed positive arithmetic progressions, products in $(T e^{-C/\log\log T},T)$ number at least $c(\log T)^{s-1}/\log\log T$ for large T and sufficiently large C. Give the first $s-1$ factors individual log ranges $[(\log T)/(4s),(\log T)/(2s)]$. Apply the arc lower estimate to the last of these ranges with the remaining exponent positive and free. For a fixed log width the lower estimate is instead $c(\log T)^{s-1}$ by packing disjoint short intervals. All estimates are uniform for finitely many choices of progressions and primes.

## 3. Why the log-log penalty cannot be avoided

Let $\alpha=\log(2/\rho)/\log3\le1/2$, $D=\alpha n-f$. For an actual qualifying word its total loss is
$$
 \Delta=\sum_{i<n}\delta_i,\qquad
 \delta_i=\log\frac{2x_i}{g_i x_{i+1}}>0,\qquad
 \Delta\le D\log3.                                                        \tag{4}
$$
Let M count the $d_j=0$ positions. These heads are exactly powers of two, odd prime powers, or twice odd prime powers. Group them by base prime, and pair consecutive visits disjointly in each list. There are $m\ge(M-K-1)/2$ pairs. For a pair $i<j$ put $\ell=j-i$ and $G=\prod_{i\le t<j}g_t$. Writing $x_i=c_i p^a,x_j=c_j p^b$ with $c_i,c_j\in\{1,2\}$ gives
$$
                 \sum_{i\le t<j}\delta_t
                 =\log \frac{2^\ell c_i p^{a-b}}{G c_j}
                 \ \ge\ e^{-C(1+\ell+\log G)} .                            \tag{5}
$$
Indeed if the loss is below one then the equality bounds $|a-b|$ by $O(1+\ell+\log G)$. Clearing powers leaves a ratio of two distinct positive integers of size at most $\exp(C'(1+\ell+\log G))$. Otherwise (5) is automatic. These intervals have overlap at most $K+1$, so summing and using convexity, for $m>0$,
$$
       (K+1)\Delta\ge m\exp(-C_1 n/m).
$$
Consequently if $D\le 3n\log\log n/\log n$ then $M=O(n/\log\log n)$. Indeed $m\ge Bn/\log\log n$ with $B>2C_1$ would force $\Delta\gg n/(\sqrt{\log n}\log\log n)$, contradicting (4) for large n.

For fixed combinatorial data from §1, including the locations of 2, weight a word by $\exp(-t\Delta)$ with $t=(\log n)/(2\log3)$. For fixed $x_i$ and fee, split the next-head choices by $\delta_i$ in intervals of length $1/\log n$ starting at zero. If $d_{i+1}\ge1$ and $e_{i+1}=d_{i+1}$, §2 and a geometric series bound their summed weight by
$$
                         C n^{e_{i+1}}/\log n.
$$
Use the unweighted §1 bound at remaining positions. At most $2M$ positions lose this gain: those with $d=0$ and those just before a 2. Multiply successively, using uniform upper bounds irrespective of previous choices. Undoing the weight costs at most $\exp((D/2)\log n)$ by (4). Hence for small D as above the logarithmic upper bound is
$$
      \left(\tfrac{K-2}{2}+\alpha\right)n\log n
          -\tfrac{D}{2}\log n -(n-2M)\log\log n+O(n),
$$
as needed. For larger D the unweighted (3) alone suffices. Summing over possible f and all combinatorial data still costs $\exp(O(n))$. This proves the second upper bound in (2); the first follows from (1).

## 4. A switch from unit fees to a saturated partition

For $K=3$ use the three primes $11,13,17$. For $K\ge4$ also include $R=157$ and a set E of $K-4$ further primes with $-1,2,3,11,R$ all squares there. At R the numbers $-1,3,11,13,17$ are squares by direct reduction. One choice for the first extra prime is 313. There are arbitrarily many available: primes $p\equiv1\bmod 264R$ work by reciprocity. For completeness, to find a fresh prime of residue 1 modulo $h=264R$, choose t a sufficiently large multiple of h and the forbidden primes. A prime p dividing $\Phi_h(t)$ divides neither t nor h by its constant term one. Since $X^h-1$ has no repeated roots modulo p, the cyclotomic factorization forces t to have exact order h modulo p: smaller order d would put it also in $X^d-1$. This gives the required prime.

Multiply **every odd head** by a product of the E primes with independently chosen positive exponents divisible by 60. For $K\ge4$ multiply **every even head** by $R^{60v}$, $v\ge1$ chosen independently. If $K=3$ omit these multipliers. They do not affect the old congruences modulo $8$ (for odd heads), 11 or 13.

Fix a large integer $u_0$. Begin with L unit-fee blocks
$$
       D_l,\ P_l,\ H_l,\ Q_l,\ D_{l+1} \qquad (0\le l<L).
$$
Then take the three unit-fee rows
$$
                         D_L,\ P_L,\ H_L,\ X_0,
$$
and as many two-row pairs as desired
$$
                        X_i\xrightarrow{1}Y_i\xrightarrow{3}X_{i+1}.
$$
Impose the following exponent rules before the extra multipliers. All exponents are positive. With $u=u_0+l$:

* $D_l,H_l$ are respectively $2^u,2^{u+1}$ for $K=3$. For $K\ge4$ replace the two exponents by any integers at least three congruent to $u,u+1$ respectively modulo 60.
* $P_l=17^a11^b$, with $a=1\bmod12$, and b congruent modulo 12 to the entry indexed by $u\bmod12$ (zero-based) of
$$
                      (1,3,3,5,5,1,1,3,3,5,5,1).
$$
Thus $P_l/D_l\bmod13\in\{3,5,8,10\}$.
* $Q_l=17^a13^b$, with $a=1\bmod10$, and b congruent modulo 10 to the entry indexed by $u\bmod10$ of
$$
                      (3,1,5,1,7,3,1,5,1,7).
$$
Thus $Q_l/H_l\bmod11\in\{2,3,8,9\}$.

At the switch use $u=u_0+L$ from now on:

* $X_i=17^a13^b$ with $a=-u\bmod10$ and $b=1-i\bmod2$. At $i=0,1$ impose also $b=1,0\bmod10$ respectively. Consequently $X_0/H_L=1$, $3X_1/H_L=7$ modulo 11, since $17=2^{-1}$ and $13=2$ there.
* $Y_i=2^c11^d$ with $c\ge3$, $c=u+1+i\bmod2$, $d=i\bmod2$. At $i=0$ impose also $c=u+1\bmod12$, $d=0\bmod12$. Thus $Y_0/H_L=1\bmod13$.

We now prove **every finite word of this form obeying $0<g_i x_{i+1}<2x_i$ is realized by an ordinary denominator**. This needs actual inverse chains at gaps, not only a check of Jacobi symbols. We may extend a last partial gap by arbitrary further template heads for the following local congruences; no size condition is needed beyond the requested word.

### Odd local primes

For any prime in S invert $b(b+g y)=g x b'$ on units. At a zero head ($p\mid x$), $b=-gy\bmod p$ is a simple root for every unit output. Between successive zero heads use chains of unit residues with nonzero derivatives: each lifts backwards to every desired output of the indicated residue, since adding a digit to the input varies the next output digit bijectively. A single intervening unit head x with next zero head y and following head z needs $b^2=-ghxz\bmod p$, with g,h the fees at x,y: each root is simple. In all cases a finite chain can start partway through a gap.

* At 17 and all extra primes in E every odd head is zero. For the unit stage the needed square classes at 17 are $-1,-2$, including the gap at $H_L$ since $Y_0$ has even 11-exponent. For successive $Y_i,Y_{i+1}$ the class is $-3\cdot2\cdot11=-66=2\bmod17$. The extra primes work by construction.
* At R every even head is zero. The required negative product including the two fees is square since $-1,3,11,13,17$ are squares and E exponents are even.
* At 13 the gaps before $Q_l$ or $X_0$ are, dividing the heads and denominators by $D_l$, of the form $1,t,2,0,2$. The final 2 follows also at the switch by $Y_0/H_L=1\bmod13$. At 11 the gaps before $P_{l+1}$ are, after division by $H_l$, of the form $1,t,1,0,2$. These are exactly the unit chains of [R88-O §5](../../round88/r88-O/report.md). Explicitly for normalized $1,t,k,0,2$ take $w=s(s+t), z=w(w+k)/t$ modulo p with $z^2=-2k$, $(2s+t)(2w+k)\ne0$. In increasing order of the four t's above use $s=7,11,3,10$ at 13 and $s=7,10,10,9$ at 11. At 11 the initial shorter segment $D_0,P_0,H_0$ uses the square $-2$.
* **At the switch at 11** the heads $H_L,X_0,Y_0,X_1$ and fees $1,1,3$ normalize to $1,1,0,7/3$. The input 1 goes to 2 and then 4, the required $-7$ modulo 11. The two derivatives are 3 and 4. Subsequently only single intervening heads occur at 11 and 13. At 11 use $-3X_i X_{i+1}$ of class $-39=5\bmod11$; at 13 use $-3Y_iY_{i+1}$ of class $-66=-1\bmod13$. All are squares.

### Two, the fee prime three, and ordinary realization

At two every even head y is divisible by eight and all fees are odd. For consecutive odd, even, odd heads $x,y,z$ of first fees g,h, the middle input $b'$ is $-hz\bmod8$ and is a simple odd inverse for the middle row. On the preceding row solve
$$
                   (b+gy/2)^2=g x b'+(gy/2)^2 .
$$
The right side is 1 modulo eight: $ghxz=7\bmod8$ both across the unit stage (odd residues 3 and 5) and across each $Y_i$ ($3\cdot13=7\bmod8$ up to squares). Thus an odd root exists, by the usual successive toggling of the next bit of an odd square.

Require $9\mid b$ initially, since three is **outside** the support. On unit-fee rows the digit is a unit at three; on fee-three rows it has exact order one there, since $xN=b+3y$. Hence division by the fee always restores the same order $\ge2$. For a finite word choose the initial b by CRT, agreeing with these local solutions above $3A$ modulo
$$
                         9\cdot8\left(\prod_{p\in S}p\right)\prod_{j<n}x_j .
$$
Along the rows the known precision at each support prime and two loses at most the order of the input head; all fees are units there. Thus $(b+gy)/x$ is integral, odd, and by the raw bound the first permissible digit. The next denominator $bN/g$ is integral and coprime to y by the local unit conditions. This proves exact cancellation g and the claimed ordinary realization. Freshness persists by the row inequality.

## 5. Achieving both asymptotics

For (1) use a small fixed $\eta>0$ with $2\eta<\log(4/3)$. At each free next position require
$$
                    2x e^{-\eta}/g <y< 2x/g .                           \tag{6}
$$
For $K\ge4$ all positions after the initial head are free. For $K=3$ use instead $D_l<P_l<2D_l$ and $D_l<Q_l<4D_l$ (also $D_L<X_0<4D_L$) at the unit blocks and switch, and (6) thereafter. The special unit intervals give the required inequalities to and from the fixed powers of two. With A sufficiently large and fixed all necessary lower thresholds of §2 hold. The log height is bounded below by a positive constant times the row index once large, uniformly over switch locations: the $K=3$ unit blocks double every four rows and the paired stage grows by at least $(4/3)e^{-2\eta}$ every two. For $K\ge4$ the unit rows each grow by at least $2e^{-\eta}$.

For the given n and F (nonnegative integer) first take
$$
 J=\min(F,\lfloor(n-3)/2\rfloor),\qquad
 L=\lceil(n-3-2J)/4\rceil
$$
for $n\ge3$, and keep only the first n rows of L blocks, the switch and J pairs. This truncates at most three rows. We can fix one continuation on any truncated positions; count only variations up to the retained endpoint. Free odd heads have dimension $K-2$ (number of variable primes minus one), the unit-stage even heads have dimension zero, and each $Y_i$ has dimension one. Thus the dimension sum over retained new heads is $(K-2)n/2+J+O(K)$. Each positive dimension d contributes at least $c j^d$ choices at position j for large j by §2. Summing $\log j$ instead of $\log n$ with bounded coefficients loses only $O(n)$ since $\sum_{j\le n}\log(n/j)=O(n)$. This attains (1).

For (2), if $\rho<2/\sqrt3$, fix $\eta<\log(2/(\sqrt3\rho))$ also satisfying the earlier restriction and use $J=\lfloor(n-3)/2\rfloor$. This suffices even after truncation for large n. Otherwise use the narrow windows of §2 in place of (6), with $T=2x/g$ and C large enough for all phases. Increase the fixed A so the log widths are always at most $\eta$; then uniform growth as before makes the total loss at most $C' n/\log n$, uniformly in L,J. Indeed at position j the width is $O(1/\log(j+2))$. Set
$$
              J=\left\lfloor\alpha n-Bn/\log n\right\rfloor,\qquad
              L=\lceil(n-3-2J)/4\rceil,\qquad B>C'/\log3.
$$
For large n these are nonnegative. At most J fees of three and the stated loss ensure $x_n\ge A\rho^n$. Now each new position has positive dimension d and at least $c j^d/\log(j+2)$ choices. The $O(n/\log n)$ difference between J and $\alpha n$ costs $O(n)$ in the log count, while the narrow windows cost at most $n\log\log n+O(n)$. This gives the matching lower bound and completes (2).

## 6. Separate checks and boundaries

Run `python3 -B audit.py` and `python3 -B witness.py` in this directory.

* [audit.py](audit.py) allows arbitrary signs for every cross-prime pair subject only to quadratic reciprocity. For $K=2,3,4,5$ the respective 48, 576, 8448, 164864 symbolic partition profiles admit zero simultaneous all-square centers. It also exhausts n=10 component masks against fee masks, retaining 169035 consistent pairs; none exceeds two saturated edges per nonsquare fee. These finite checks are not needed in the proof for general K.
* [witness.py](witness.py) tests the residue rules at all 60 phases, then searches for inverse branches independently by finite-field dynamic programming and lifts them by increasing precision. It replays the original greedy choice and full gcd reduction for 11 rows (one unit block, switch and two pairs), with $K=3,4,5$ giving initial seed bit lengths 5159, 8191, 10312 and final denominator bit lengths 9610585, 15254818, 19206395. It separately verifies 39-row examples via forward congruences including the fee test; these longer examples are **not** full-product replays.

Even the paired stage by itself can be continued profinitely at the support primes. The proof picks fresh CRT representatives as the length increases and offers no argument that a common positive integer survives. The sharp logarithmic counts are for **words**, not for an initial interval of ordinary denominators; the latter also depends on inverse multiplicities and on the positions of congruence classes.
