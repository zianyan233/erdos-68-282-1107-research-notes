SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R79-O | One parity obstruction for every even denominator

Use a late prime-to-composite transition on the unbounded odd branch, rise cap three and eventual $g_i^{3/2}\le9a_i/2$ as in [R72](../../round72/r72-O/report.md). Write
$$ A=B+d,\quad U=gC,\quad 3BQ=bP+U,\quad b=AP-B . $$
Here $0<d\le A/10$ and A is large. The choices are $P,3Q$ since $vB\le3A$. Allow **all** $g=1,3,9$: these are the only possibilities since $g\mid(3Q)^2$ and $g<Q$. Let D be the next reduced height from C and G its cancellation. Assume $U>3$. In this notation $(B,U)=1,\ 0<U<2B$.

**Theorem.** For *every* odd m and positive even n put $j=mU-nB$, $w=(n,U)$. If
$$
 9|j|^3(5nd+3|j|)^2\le Uw^4/2,\qquad Cw^4>96 n^5 d^4,
$$
then
$$ \boxed{D\le C-Cw^4/(32 n^5 d^4).} \tag{1} $$
In particular when $2B-U$ and d are both at most $C^{1/5}/100$ and C is sufficiently large, the next step costs at least $C/(1024d^4)$, even when the previous cancellation was 3 or 9. This includes part of the near-maximal raw-output regime involved in [R71](../../round71/r71-O/report.md). The latter does not give those rates or guarantee d small.

## 1. Use the original modulus before clearing the centre

Take the [R72 §2](../../round72/r72-O/report.md) signed orientation e, $eQ=-1\bmod P$, and put $f=(e U+3B)/P$. It is integral, and $U>3$ excludes zero since $(B,U)=1$. The reflected floor gives $|e|/P\le d/A+O(\log P/P^3)$ using $Q/P^2<A/(3B)$; hence $|f|\le2d$ by $U<2B$ and the dominance of P over A. If g exceeds one, $3\mid f$.

The third choice L satisfies $gGD=U L-bP\cdot 3Q$. Thus $g B G D=-(bP)^2\bmod U$. Using $P f=3B\bmod U$ and cancelling only B gives, for $r=GD-C$,
$$ g r f^4+9B^3(3A-f)^2=0\bmod U .\tag{2} $$
Here r is odd: $GD=C L-b_C$ with $L,b_C$ odd. Substituting $nB=mU-j$ after multiplying by $n^5$ yields
$$ U\mid E:=n^5 g r f^4-9j^3(3(nd-j)-nf)^2 .\tag{3} $$

## 2. The multiple cannot vanish

The argument extends the 2-adic comparison in [R36 §1](../../round36/r36-O/report.md), now shifting both A and B by the **same** rational multiple of U. Put $k=v_2(n)>0$, $t=v_2(U)$. Since m is odd, if $t<k$ then j and $3(nd-j)-nf$ both have order t. The right term in (3) has order $5t$ against at least $5k$ in the first. For $t\ge k$, B is odd by coprimality, P and f are odd by $P f=3B\bmod U$, and A is even by parity. When $t=k$, j has order at least $k+1$ (allow infinity), so the second term has order above $5k$, the exact order of the first.

When $t>k$ put $s=mU/n$ of order $t-k\ge1$. If E vanishes then
$$ g r f^4+9(B-s)^3(3A-f-3s)^2=0 . $$
The two odd squares $(3A-f)^2$ and $(3A-f-3s)^2$ differ by a multiple of $2^{t-k+1}$ in rationals of odd denominator. The two cubes $B^3,(B-s)^3$ differ to **exactly** order $t-k$. Thus the left side of (2) has order $t-k<t$, impossible. This last comparison would be lost if one only kept the multiplied congruence.

## 3. Price and the alternative centre

In fact $Uw^4\mid E$. Subtract $n^5$ times the left side of (2): every remaining term contains at least one U and four more factors each equal to U or n, by homogeneous expansion in U and n. Together with nonvanishing this gives $|E|\ge Uw^4$. The first hypothesis makes the second term at most $Uw^4/2$ in magnitude. Hence $|r|\ge Cw^4/(32 n^5 d^4)$. For $G=1$ this exceeds three so is a fall. For $G>1$ we already have $D<2C/3$, proving (1). For the stated special case take $m=1,n=2$.

In particular take **any** divisor V of U with even quotient $n=U/V$. If $H=mV-B$ with m odd, then the sufficient conditions and fall size become
$$
 9 |H|^3(5d+3|H|)^2\le V/2,\qquad V>96g d^4,
 \qquad C-D\ge V/(32g d^4).
$$
Thus the same test works around odd multiples of every such divisor without a penalty in the size of its complementary quotient.

The odd-denominator centre $U=B+j$ behaves differently. With $m=n=1$, if $9|j|^3(5d+3|j|)^2\le U/2$ and $C>96 d^4$, the same fall of at least $C/(32d^4)$ holds **unless** $G=1$ and
$$ g r f^4=9j^3(3(d-j)-f)^2 . $$
In particular if additionally $|r|\le3$ and $g>1$, then $|j|$ is a square prime to 3, with the sign of r equal to that of j, and $|r|=3$ for $g=3$, $|r|=1$ for $g=9$. Indeed $3\nmid j$ since $3\mid U$ and $(B,U)=1$, and the square classes of $g r$ and j must agree. No claim that these exceptions occur is necessary.

**Boundary.** The even-centre inequality is simultaneous and local. It does not force a path to visit one of these small intervals; the size restriction on n is material. In particular the third step can be a large negative jump.
