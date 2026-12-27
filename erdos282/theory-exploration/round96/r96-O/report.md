SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R96-O | Uniform escape to a third odd prime from a prime head

Let X be a sufficiently large odd prime. From the fixed fresh head X and an odd reduced denominator $b>3X$ consider the **original odd greedy iteration**, imposing no fee or growth condition. Count those ordinary starts which survive forever above head one and in which at most two distinct odd primes occur in the union of the heads. The second prime is **not specified** and may be 3. Write $N_X(I)$ for the count in any interval I of B consecutive integers.

**Theorem.** With absolute implied constants, uniformly over the location of I,
$$
 \boxed{\displaystyle
 N_X(I)\ll
   \min\left\{
      \frac{B/X+X}{\log X},\
      \frac{B}{X^{3/2}}+\sqrt X+
              \frac{X}{\log X}\, B^{\log_X34}
        \right\}.}                                                         \tag{1}
$$
In particular the upper Banach density is $O(X^{-3/2})$. For any fixed $\epsilon>0$ the second estimate is $O_\epsilon(B/X^{3/2})$ already for $B\ge X^{5/2+\epsilon}$.

More precisely, for each X **all but $O(1)$ possible partner primes q** admit only $O(B^{\log_X34})$ such starts each. The exceptions besides $q\le13$ form a computably bounded-degree graph against the possible prime powers $Z=q^a$: fixing Z likewise leaves only $O(1)$ exceptional X, by positive integers of degree at most six. The theorem is not a claim that any exceptional pair supports a survivor. In particular it does not rule out isolated ordinary starts.

## 1. The first three rows with an unspecified partner

Use
$$
 x\longrightarrow y,\qquad x n=b+g y,\qquad b(b+g y)=gx b',
 \qquad 0<g y<2x                                                        \tag{2}
$$
with reduced denominator b, odd fee g, and odd digit n. Consecutive heads are coprime of opposite parity. At an even head between L and R with incident fees g,h,
$$
                           gh L R=-1\bmod\gcd(8,2x).                        \tag{3}
$$
This is [R82-O §1](../../round82/r82-O/report.md).

**One odd prime alone cannot last forever.** Every odd head on such a suffix would be a power of this prime, all intervening even heads pure powers of two. The next odd head is below four times the previous. Equality of two odd heads across a pure power forces fee product three by (3) and the size bound (a product one would fail modulo four). Then (3) forces the pure power to be 2, so the equal odd head would have to be 3. A fee of three on either adjacent row is impossible: it cannot leave a 3-head by coprimality, or enter one since a prime dividing the new head has even order in the fee by $g=\gcd(gy,b^2)$. The only possible increase would be by a factor three with unit fees. Again (3) forces the pure power to be 2, impossible for an outgoing head at least nine. Thus the odd heads would strictly decrease. This also covers the case where only one odd prime recurs.

Consequently X and a second odd prime q both occur infinitely often. By the height bound of [R83-O](../../round83/r83-O/report.md), every head x satisfies
$$
                           X/576<x<576X.                                  \tag{4}
$$
The upper bound uses the initial X; the lower uses the next head divisible by X. Every fee is therefore bounded by an absolute constant.

Write $X\to A\to C\to L$ for the first three rows, with fees $g,h,t$. There are two cases.

**Nonpure A.** Since $A$ has q and is prime to X, the odd C is a power of X below $4X$, hence X. As above (3) forces $A=2Z$ with $Z=q^a$ and $gh=3$. Then $X/4<Z<X$, and (2) implies
$$
                 b=-2g Z\bmod X,\qquad b^2=-3X^2\bmod Z .                   \tag{5}
$$
Indeed the next denominator $b_1$ satisfies $b_1=-hX\bmod Z$ and $gX b_1=b(b+2gZ)$. The second congruence has at most two solutions, also if $q=3$.

**Pure A.** The odd C is below $4X$. It cannot be X by the one-prime equality test, or $3X$ by the increase test. Hence $C=Z=q^a$, with $X/576<Z<4X$. The next even head L is pure or a power of two times X: precisely $L=2^v$ or $2^v X$, since $L<8X$. There are only $O(1)$ possible choices of A and L by (4). Put $W=b(b+gA)$. Then
$$
           b=-gA\bmod X,\qquad W^2=-h t g^2 A L X^2\bmod Z .                \tag{6}
$$
In fact $gX b_1=W$, $h A b_2=b_1(b_1+hZ)$ and $b_2=-tL\bmod Z$. There is no division by a possibly nonunit fee.

The right side in (6) has q-part bounded by an absolute constant since q divides none of $ALX$ and the fees are bounded. Thus there are $O(1)$ choices of W modulo Z. Each gives $O(q^{\lfloor a/2\rfloor})$ choices of b by completing a square. We use here the elementary count: modulo an odd prime power $q^a$ the square-root count of zero is $q^{\lfloor a/2\rfloor}$; for a residue of order $2j<a$ there are at most $2q^j$ by simple unit lifting, and odd order yields none.

For each Z, (5)–(6) therefore give $O(q^{\lfloor a/2\rfloor})$ classes modulo $XZ\asymp X^2$, including all possible row labels. Over $Z\le4X$ the sum of these bounds is $O(X/\log X)$: count primes by the elementary Chebyshev bound, and the $O(\sqrt X/\log X)$ powers of exponent at least two each cost $O(\sqrt X)$. Indeed cubes and higher contribute at most $O(X^{1/3}\log X)$ bases with multiplicities. This proves the first estimate of (1). For **any bounded number** of exceptional q it also gives $O(B/X^{3/2}+\sqrt X)$, since (4) leaves only boundedly many relevant powers for each. We next prove the stronger large-B estimate for every other partner.

## 2. An exact collapse of the alphabet when $q>16$

Assume $X,q>16$. No odd head is a proper multiple of X. Until a first such occurrence all odd heads are X or powers of q. In any consecutive run of the latter among the odd heads, the powers cannot increase (two rows give a ratio below four), so they are all below $4X$. A first proper multiple would therefore be below $16X$, whereas it has to be at least $\min(X,q)X$.

Every odd q-power is also **above $X/4$**: otherwise the subsequent odd heads could never return to X, and the subsequent even heads would be below $X/2$, contrary to the recurrence of X as a prime factor. Thus there is at most one such value Z because $q>16$.

Between different odd contacts X and Z the even head is pure. Between two equal odd contacts U the fee product is three and the even head has dyadic order one by (3). It has to be twice a power V of the other prime, with
$$
                              U/4<V<U .
$$
If $U=X$, this determines the **same** unique $Z=q^a$ in $(X/4,4X)$, even when q occurs only in the even heads. If $U=Z$, then $V=X$ since $Z<4X$. Thus:
* the only possible odd heads are X and Z, the latter not required to occur as an odd head;
* a repetition can be only of the larger, with middle head twice the smaller;
* the placement of the three on a repetition is unique: with fees $1,3$ it requires $3U/4<V<U$; with $3,1$ it requires $U/4<V<U/3$.

Every fee is now an odd integer below 16, using the two-row inequalities. Call any head divisible by X an X-hit. Such heads are X and possibly $2X$, each of order one at X. Hits are at most four rows apart. All denominators are X-units: a factor X once acquired cannot disappear under these fees and would preclude a later hit.

## 3. A bounded-degree exceptional graph, in both directions

At the X-adic place invert (2) on units. A hit with given output has a unique unit inverse starting at $b=-gy\bmod X$ by the simple derivative; it gains one digit of precision. Between hits the only issue is a critical residue
$$
                                2b+g y=0\bmod X .
$$
The last row entering a hit is never critical. Write all variables below in the residue field of X, using lowercase letters for intermediate heads, and w for the next head **after** the next hit. All intervening heads and w are units.

For two intervening heads a,b, with respective outgoing fees g,h and fee t at the next hit, a critical input at a forces
$$
                             g^2 b^3+16 h t a^2 w=0.                          \tag{7}
$$
Indeed its output at b is $-g b^2/(4a)$, whose square must be $-h t b w$. For three intervening heads a,b,c, with outgoing fees $g,h,t$ and then v at the hit, criticality at b or at a, respectively, forces
$$
 \begin{split}
                     h^2 c^3 +16 t v b^2 w&=0,\\
           g^2 b^2(g b^2-4h a c)^2+256 h^2 t v a^4 c w&=0.                 \tag{8}
 \end{split}
$$
For the latter, the denominator at c would equal $g b(g b^2-4h a c)/(16h a^2)$. With a single intervening head there is no possible critical input.

The possible patterns in (7) are
$$
                     (a,b,w)=(A,Z,Z)\quad\text{or}\quad (Z,B,E),
$$
where $A,B,E$ are pure. Indeed two intervening heads require $X<Z$ and one of the bounding X-hits to be $2X$. In (8) the pattern is
$$
                  (a,b,c,w)=(A,Z,B,E),\qquad E\text{ pure or }E=2Z .
$$
All pure powers here are between $X/8$ and $8X$, and also between $Z/8$ and $8Z$, by the raw bounds and the classification in §2. Therefore:
1. For fixed Z take all powers of two in its indicated interval and all fee values $1,3,\ldots,15$. The left sides are **positive integers** of size $O(Z^6)$. A possible exception X divides one of them and is larger than $Z/4$. Each integer has only boundedly many such prime divisors.
2. For fixed X take the corresponding powers of two in its interval. Each left side is a nonzero polynomial in Z modulo X of degree at most six, even on substituting $E=2Z$. In (7) with $(A,Z,Z)$ the leading coefficient is $g^2$, and with $(Z,B,E)$ the constant is $g^2 B^3$. In (8) use the constant in the first polynomial and the leading coefficient $g^4$ in the second. Each root modulo X has at most four representatives in $(X/4,4X)$.

Define the exception graph with both interval restrictions. This proves both degree bounds and covers all possible critical residues, with no primality heuristic. Outside it every gap has only simple inverse chains, each lifting uniquely given the output class at the next hit.

## 4. Counting all active choices with 34 per hit

Let A denote the number of possible two-row labels $X\to U\to Z$ through a pure U (including both fees), and B the count in the opposite direction; here B temporarily denotes a transition count, not interval length. Use just the size bounds and (3). We claim
$$
                                    A B\le 4 .                               \tag{9}
$$
For either orientation $L\to U\to R$ with fees g,h and $m=gh$ we need
$$
                      hR/2<U<2L/g,\qquad m\equiv7 X Z\bmod8 .
$$
Indeed U is above eight by $X,q>16$. Both orientations must use the same product class, and in the smaller-to-larger direction $m<4$. If either count is zero we are done.

With product class three the larger-to-smaller ratio must be less than $4/3$ by the reverse inequality, and each direction has only $m=3$. For each of the two fee placements the interval ratio is below $16/9<2$, so each count is at most two. With product class one, first count unit fees. If $d=\lfloor\log_2 X\rfloor-\lfloor\log_2 Z\rfloor$, these counts are $2+d$ and $2-d$: the endpoints in the strict intervals are not powers of two. Their product is at most four.

The only additional product is nine, possible only for a ratio exceeding $9/4$. If both directions exist the bin indices then differ by one. With T the left endpoint of the higher bin, the larger contact is in $(T,2T)$ and the smaller in $(T/2,T)$. For $g=1,h=9$ the interval for U lies in $(9T/4,4T)$, and for $g=9,h=1$ it lies in $(T/4,4T/9)$, both empty of powers of two. For $g=h=3$ only T can occur. Thus the counts at worst change from three and one to four and one. This proves (9).

For a fixed allowed gap with l non-hit rows, there are at most $2^l$ simple inverse chains modulo X by solving successive quadratics. At any input depth the same bound applies for each prescribed output because the roots are simple. If $X>Z$, all hits are X, and gaps are either a repetition (two inverse choices at most) or two opposite pure passages (at most $8 A B$ choices). If $X<Z$, use the two hit types $X,2X$. The matrix bounding inverse multiplicities, with earlier hits indexing rows and later hits columns, is
$$
                   M=\begin{pmatrix}8AB&4A\\4B&2\end{pmatrix}.              \tag{10}
$$
Indeed the off-diagonal gaps are $X,U,Z,2X$ and $2X,Z,U,X$, with U pure and the nonpure passage fees determined by §2. The final diagonal gap is $2X,Z,2X$. The identity $M^2=(8AB+2)M$ and (9) imply $M^j=O(34^j)$ entrywise; each of A and B separately is absolutely bounded, even if the other vanishes.

At the j-th hit, starting with the initial X as the first, allow every possible outgoing row, an absolutely bounded menu, and prescribe the corresponding unit input residue modulo X. Pull back to the first hit, gaining one digit at each earlier hit. In (10) the row choices up to but excluding the later hit are counted once per gap; its known input residue is the target. This gives $O(34^j)$ initial classes modulo $X^j$, with constants independent of X and Z. In an interval of length B as originally defined, take $j=\lceil\log_X B\rceil$ (or handle $B=1$ directly). The regular pair contributes at most $O(B^{\log_X34})$ starts.

There are $O(X/\log X)$ possible partners by §1. The bounded exception list and the small primes have already been handled by (5)–(6). This proves the second estimate of (1), and the stated density assertion follows since $X>34$. For the final range assertion note that $B^{\log_X34-1}$ decreases in B and at $B=X^{5/2+\epsilon}$ equals $34^{5/2+\epsilon} X^{-5/2-\epsilon}$.


## 5. A stronger estimate off a thin prime list

There is another absolute constant $C_0$ such that in every sufficiently large dyadic interval $[U,2U)$, all but $O(\sqrt U/\log U)$ prime values of X satisfy
$$
          N_X(I)\ll B/X^2+1+(X/\log X) B^{\log_X C_0} .                      \tag{11}
$$
In particular their upper Banach densities are $O(X^{-2})$. The constant in the regular exponent here is not optimized.

For $q>16$ remove prime X adjacent in §3 to exceptions $Z=q^a$ with $a\ge2$. There are $O(\sqrt U/\log U)$ such Z in $(U/4,8U)$; each removes only boundedly many X. All remaining exceptional partners of this size have $a=1$, for which §1 costs $O(B/X^2+1)$ per partner. The large regular pairs have already been treated. It remains to handle the five primes $q=3,5,7,11,13$.

For each such q work throughout the bin $[U,2U)$ and use (4). Any head **not** divisible by X has one of the forms
$$
                             2^v,\quad q^a,\quad 2q^a.
$$
Indeed if an even head has q as a factor its odd neighbors are both X, since $X^2>576X$. The equal-odd-head test forces dyadic order one. Such an even head cannot be at the initial cut, which is odd. The heads divisible by X have form $jX$ for $1\le j<576$, and have order one at X. In this bin the number of possible labels, including fees, is absolutely bounded, since in the non-hit list only the powers between $U/576$ and $1152U$ are needed. All fees are X-units for large U.

In a string of non-hits the odd heads are q-powers separated by pure powers of two; hence consecutive ones strictly decrease by the one-prime test of §1, where only the three heads and incident fees are needed. Consequently the gaps between hits have absolutely bounded length. Consider any possible critical non-hit row i before a next hit k. Write $x_j$ for its head, $r_j=g_j x_{j+1}$ for the raw gap. The immediately preceding row $k-1$ cannot be critical at X since $r_{k-1}=0\bmod X$ and its input is a unit. If $i\le k-2$, follow the critical center $-r_i/2$ forward modulo X as far as the input at $k-1$. To keep denominators uncancelled, start
$$
          U_1=-r_i^2,\quad V_1=4g_i x_i,\qquad
          U_{j+1}=U_j(U_j+r_{i+j}V_j),\quad
          V_{j+1}=g_{i+j}x_{i+j}V_j^2 .
$$
Stop at $d=k-1-i$. The forced input $-r_k$ at the hit requires
$$
                      X\mid U_d^2+r_k g_{k-1}x_{k-1}V_d^2 .                   \tag{12}
$$
The integer on the right is **positive**. It uses only non-hit heads and fees: the possibly X-dependent $r_{k-1}$ has disappeared, and $x_{k+1}$ in $r_k$ is a non-hit by coprimality. Every $V_j$ is a unit modulo X. This is the critical displacement mechanism of [R90-O](../../round90/r90-O/report.md) in a finite bin, without its external Subspace Theorem input.

Across the bin the right side of (12) therefore assumes only boundedly many positive values of size $U^{O(1)}$. Each has only $O(1)$ prime divisors in $[U,2U)$. Remove these exceptions for every small q. Everywhere else all gap inverses at X are simple and the absolutely bounded alphabet and gap length give $O(C_0^j)$ classes modulo $X^j$, as in §4, for an absolute $C_0\ge34$. This proves (11).

## 6. Independent finite checks and limits

Run **python3 -B check.py** in this directory. This uses the actual gcd of the unreduced numerator and denominator on every one of the first three rows for prime X between 17 and 200 and odd inputs up to 20,000; no fee word is supplied. It checked (5) on 387 nonpure cases and (6) on 24,122 pure cases. The latter include 1,504 proper partner powers, with 1,075 first-row critical inputs modulo the partner. Only the local shapes are imposed, not future survival.

A separate loop enumerated all 138,594 pairs formed by primes $17\le X\le2000$ and powers Z of primes above 16 in the strict ratio window, excluding equality. It generated all pure passages by strict size and the actual modulus in (3), trying every size-allowed odd fee without the case analysis in §4. The maximum product in (9) was four, including 2,105 occurrences of $(4,1)$ and 618 of $(1,4)$. For $X\le313$ it also compared direct forward critical-center tests against the polynomials, including both successful and failed tests: 12 of 1,398 for (7), 73 of 6,636 for the first line of (8), and 53 of 6,636 for the second. These are combinatorial multiplicities, not claims of actual admissibility of any given gap.

The finite checks are for falsification, not the proof. In particular the first estimate is not a zero-density theorem for **fixed** X. Nor do the bounds for regular partners imply finiteness or cover a third odd prime; the original termination question remains open here.
