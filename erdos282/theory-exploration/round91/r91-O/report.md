SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R91-O | Four is the exact odd-prime threshold for arbitrarily long near doubling

A head is a reduced numerator on a fresh odd greedy segment; all heads under consideration exceed one. Count **distinct odd primes in the union of the heads**, not in the denominators.

**Theorem (paper).**

1. On any 19-row segment with at most three such primes, the gain in the head is at most
$$
                           2^{19}(1-2^{-20}).
$$
Cancellation factors, exponents and switching are unrestricted. In particular on n rows whose every 19-row window uses at most three odd primes the gain is at most $2^n(1-2^{-20})^{\lfloor n/19\rfloor}$.
2. For the four smallest odd primes $3,5,7,11$ there is a **fixed first head and one infinite word** of heads $x_j$ using only these odd primes, with $x_{j+1}/x_j\to2$, such that every finite prefix is realized without cancellation by an ordinary positive odd denominator. Moreover every odd head and every even head has exactly two distinct prime factors, counting two.
3. There is a profinite denominator realizing this entire word. This **does not** supply any one ordinary integer denominator realizing it. As a statement about actual finite segments, one may start sufficiently far along a long prefix to obtain any prescribed finite number of rows with all ratios above $2-\epsilon$.

This sharp threshold concerns the number of odd primes required for near doubling, not the best constant in part 1 or an infinite ordinary escape. The construction and the obstruction are both local to the original greedy equations. No density or genericity assumption is made.

## 1. One-dimensional heads

Call a head marked if it is a power of two, a power of an odd prime, or **twice** a power of an odd prime. Give it color 2 or the corresponding odd prime.

Any four consecutive heads under the three-prime hypothesis contain a mark if their three fees are squares. Otherwise, in the orientation even, odd, even, odd, write them as $A,B,C,D$. The two odd heads must each use at least two odd primes; C must use an odd prime and be divisible by four. Thus B and D use exactly the same pair, while A and C have just the same single odd prime by adjacent coprimality. This contradicts [R88-O §1](../../round88/r88-O/report.md). Explicitly, put $U=\mathrm{sf}(BD)$, squarefree part modulo squares. The turn test at B gives $(-AC/U)=1$. At C it gives $U=7\bmod8$ and $(-U/t)=1$ at the shared odd prime t of A,C. Consequently $(2/U)=(t/U)=1$ by reciprocity, impossible since $(-1/U)=-1$. These tests are symmetric in the temporal orientation.

Take twenty successive heads. If any fee exceeds one, the gain is below $2^{19}/3$ by the row inequality in [R82-O §1](../../round82/r82-O/report.md). Otherwise split into five groups of four heads. Five marks force two of the same color, at distance $d\le19$. If the second is no larger than the first the saving relative to $2^d$ is at least one half. If larger, the ratio is an integer or a half-integer: for an odd color the powers cannot decrease since even a factor two does not compensate a prime at least three. The ratio is strictly less than $2^d$, hence at most $2^d-1/2$. Combining with all other rows proves part 1. The same argument applies separately to successive disjoint 19-row blocks even if the three primes change.

## 2. The four-prime word

Alternate $X_i$ odd with $Y_i$ even, starting at $X_0$. Require the following:

* For i even, $X_i=3^a5^b$ with a positive even, b positive odd, and $X_i=9\bmod11$.
* For i odd, $X_i=3^a11^b$ with a positive even and b positive odd. Then $X_i=\pm1\bmod5$.
* $Y_i=2^c7^d$ with $c\ge3,\ d\ge1,\ c=i\bmod2,\ d=\lfloor i/2\rfloor\bmod2$. Use these residues in the eight phases, beginning with i zero:
$$
\begin{array}{c|rrrrrrrr}
 i\bmod8&0&1&2&3&4&5&6&7\\\hline
 Y_i\bmod5&1&2&3&4&4&3&2&1\\
 Y_i\bmod11&1&-1&-1&1&1&-1&-1&1\\
 (c_0,d_0)&(4,8)&(3,6)&(4,3)&(3,11)&(4,18)&(3,16)&(4,13)&(3,1)
\end{array}
$$
The last line is a witness for the two congruences and parities. Independent multiples of 20 can be added to either exponent. For even i, $(a,b)=(2,5)$ works and independent multiples of ten can be added. For odd i take $(a,b)=(2,1)$ and add independent multiples of two. The support and parities already give adjacent coprimality and $X_i X_{i+1}=7\bmod8$.

**Choosing sizes.** In each prescribed phase the permitted logarithms contain $\alpha+m\beta+n\gamma$ for $m,n\ge0$, with $\beta,\gamma>0$ in irrational ratio by unique factorization. For any fixed width $\delta>0$, every sufficiently high interval of that length contains a permitted logarithm. Indeed a finite initial set of multiples of $\beta$ modulo $\gamma$ has successive circular gaps strictly below $\delta$, by irrational rotation. This last elementary fact follows by obtaining a nonzero step within $\delta$ of zero in either direction by pigeonholing, then using enough multiples of that step. Add n to reach the interval.

One may even require both prime factors to contribute at least one quarter of the logarithm: translate that fixed initial set of m's by an integer near one half the lower endpoint divided by $\beta$. Its gap property is unchanged and the resulting n's also give half the logarithm up to a bounded error. Take the maximum threshold over the finite set of phases for each fixed width.

Thus for each integer $k\ge1$, above a threshold $M_k$ every current x allows a next head in the proper phase with
$$
              (2-1/(k+1))x < x_{\rm next}<2x .
$$
Use increasing thresholds tending to infinity, and start at one fixed $X_0\ge M_1$ in the required phase. Always use the largest available k and fix one choice. The heads grow at least geometrically, so k tends to infinity. This constructs the single word. Only the strict size bounds, not a periodic choice of exponents, will be used in the lifts.

## 3. Unit inverse chains at all five primes

On each row $x\to y$ the desired equations are $xn=b+y,\ b'=bn$, equivalently
$$
                             b(b+y)=x b'.                             \tag{1}
$$
At an odd prime p dividing x, a prescribed unit output gives the simple unit root $b=-y\bmod p$. Between such heads, it suffices to specify a chain of unit residues from the first nonzero head through the next zero head, with $2b+y\ne0\bmod p$ at every row whose x is nonzero. Then (1) lifts uniquely backwards at the prescribed simple residues, one digit at a time. A finite prefix can be extended up to and through the next zero head before restricting back, independently at each p. For partial gaps at the start use the suffix of a chain in the specified phases. The patterns extend periodically in residues on both sides for this purpose.

* At 3 the X heads vanish. At the intervening Y one needs $b^2=-Y_iY_{i+1}\bmod3$. The Y residues alternate by the parity of c, so this is 1.
* At 7 the Y heads vanish. At X one needs $b^2=-X_iX_{i+1}\bmod7$. This is a unit square since the product of the two X's is $5\cdot11$ times a square and $-55=1\bmod7$.
* At 5 and 11 take i even and odd respectively so that $X_i$ vanishes. Divide all residues in the gap by the unit $Y_i$. The next five heads become
$$
            1,\ t=X_{i+1}/Y_i,\ k=Y_{i+1}/Y_i,\ 0,\ l=Y_{i+2}/Y_i .
$$
Starting from the denominator s at the first of these heads, put $w=s(s+t),\ z=w(w+k)/t$. The target is $z^2=-kl$, so the denominator at the zero head is $-l$. Require $s,w,z$ nonzero and $(2s+t)(2w+k)\ne0$. Here is the full table needed:
$$
\begin{array}{c|rrr|rrr}
 p&t&k&l&s&w&z\\\hline
 5&1&2&3&1&2&3\\
 5&4&2&3&2&2&2\\
 5&2&3&3&1&3&4\\
 5&3&3&3&3&3&1\\
 11&2&1&-1&3&4&10\\
 11&9&1&-1&5&4&1
\end{array}
$$
The residue requirements of §2 give exactly these possibilities (allowing both signs modulo five). The third derivative is $2z$ and nonzero. These checks include all intermediate rows, not just the necessary squares at the vanishing heads.

* At two a row with even x and odd y has a simple odd root of (1). For a preceding $X\to Y$ followed by $Y\to X'$, the denominator $b'$ at Y is $-X'\bmod8$, since $8\mid Y$. The equation for the odd input becomes
$$
                (b+Y/2)^2=X b'+Y^2/4=1\bmod8 .
$$
An odd square root exists by successive lifting: adding $2^{h-1}$ to an odd root modulo $2^h$, $h\ge3$, toggles the next bit of its square. This provides a compatible root by convergence, or by compactness. Include the following row to handle a final even head.

## 4. Finite starts and the profinite distinction

For any prescribed prefix $x_0,\ldots,x_n$ of the word, choose an ordinary positive integer b matching the five initial local unit solutions modulo the prime parts of
$$
                 M=8\cdot3\cdot5\cdot7\cdot11\prod_{j<n}x_j ,
                 \qquad 3x_0<b\le3x_0+M .
$$
Inductively at row j the matches hold modulo the prime parts of $M/\prod_{i<j}x_i$, as division in (1) loses at most the current head order. Thus $(b_j+x_{j+1})/x_j$ is an odd integer, and the output remains a unit at all five primes. No reduction is necessary. The strict upper gap bound $0<x_{j+1}<2x_j$ selects precisely the least permissible odd digit. The initial size ensures freshness, which persists. The seed bit length is at most $n^2/2+O_{x_0}(n)$ since $x_j<2^j x_0$ for positive j.

The nonempty closed sets of local initial coordinates admitting the successive finite prefixes are nested in a compact product, hence have nonempty intersection. Primes outside these five never occur in a head and need no restrictions. This proves the profinite claim, not the existence of a single positive integer in that intersection.

[Three-prime mixed-head construction](../../round88/r88-O/report.md) achieved repeated gain two in four rows; the present four-prime construction instead approaches the full gain two per row. It never needs a pure head or an odd prime power.

## 5. Independent checks

[audit.py](audit.py) tests the phase classes and simple roots directly, then verifies the CRT starts by forward division at finite precision. [lift.py](lift.py) supplies two finite examples using the residue template, without claiming that these examples are prefixes of the particular asymptotic construction of §2. An eight-row example with every ratio above 1.90 uses a 9428-bit starting denominator and is replayed by ordinary integer digits through a 2113903-bit denominator. A sixteen-row example above 1.88 uses a 17624-bit start and is checked by finite forward precision. [find.py](find.py) was used only to find candidate exponents; no logarithmic rounding is used for acceptance or in the upper-bound proof.

