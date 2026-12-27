SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R77-O | Signed exits and a sparse exceptional set beyond the fourth-root cutoff

Keep the [R73-O §2](../../round73/r73-O/report.md) late prime-to-composite transition on a hypothetical unbounded fresh odd survivor (rises at most three and eventually $g_i^{3/2}\le9a_i/2$). Write
$$ B=A-d,\quad C=B+j,\quad D=C+r. $$
Here d is a positive drop. We allow both signs for j and r. These are nonzero odd integers. Heights, not visits, are counted.

**Local statement.** If $0<d\le A^{1/4}/3$ and $|j|,|r|\le3$, for sufficiently large A only the following remain:
$$
\begin{array}{c|c|c}
(j,r)&d&\text{necessary restrictions}\\ \hline
(3,3)&3(1+h+h^2)& |h|\ge5\\
(-3,-3)&3(-1+h+h^2)&3|h|<h^2+h-1\\
(-1,-1)&-1+h+h^2&3|h|<h^2+h-1,\ h=1\bmod3
\end{array}
$$
In particular **a reversal in the next two jumps forces a fall of at least five in one of them**. If neither fall is that large, then $d\ge19$ (and the first row requires $d\ge63$). These are necessary conditions, not claims of realizability.

**Moving ranges.** For $X\le A\le 2X$, $1\le d\le T$, $|j|,|r|\le J$, $1\le T,J\le X/10$, the number of allowed $(A,d)$ is at most
$$
 O_\epsilon\left(X J\log(2J)\sqrt{T+J}+X^\epsilon J^2 T^2\right). \tag{1}
$$
Outside a set of at most $O_\epsilon(X^\epsilon J^2 T^2)$ pairs, j and r must have the same sign and the same absolute square class. In particular for fixed J, $T\le X^{2/3-\delta}$ and fixed $\delta>0$, the count is $O_{J,\delta}(X\sqrt T)$, including ranges where the old pointwise equality need not hold. These bounds on possible levels do not give time-density bounds on trajectories.

## 1. A signed divisibility law

The last two steps have cancellation one since their output is more than two thirds of the input and any nontrivial cancellation is at least three with raw output below twice the input. The choices at A and B are $P,3Q$ by $vB\le3A$ from [R72](../../round72/r72-O/report.md), since $B\ge.9A$. As there, the CRT integer e satisfies $eQ=-1\bmod P$ and $|e|/P\le d/A+O(\log P/P^3)$. Then
$$ f=(e C+3B)/P\in\mathbb Z,\qquad 0<|f|\le 2d . $$
Indeed $3BQ=bP+C$, $b=AP-B$; $(B,C)=1$ prevents $f=0$ for large C. The error in $|f|\le d C/A+O(A/P)$ is $o(1/A)$ by the growth of the dominant primes. With $P f=3B\bmod C$ and $BD=-(bP)^2\bmod C$ one obtains
$$ C\mid E:=r f^4-9j^3(3(d-j)-f)^2 . \tag{2} $$
No choice of a sign for the jumps or division by f was used here.

## 2. Local classification

For $|j|,|r|\le3$ and the stated pointwise cutoff, $|f|\le d$ by the sharpened bound, strictly if $d>j$. Then $|E|\le3d^4+243(4d+9)^2<C$ for large A. Hence E vanishes. This requires the same sign and $|r|=|j|$ by square classes. Thus $f^2=3|j|\cdot |3(d-j)-f|$. For $|j|=1$, $3\mid f$, and for $|j|=3$, first $3\mid f$ then $27\mid f^2$, hence $9\mid f$. Writing $f=3|j|h$ gives
$$ d=j+|j|(h\pm h^2). $$
Only the plus sign can reach $d\ge3|j|\,|h|$ with $h\ne0$. In particular $d>j$ and the inequality is strict. Positive j is settled in R73 §2. For $j=r=-1$, the denominators at C and D have a factor 3 because $3Q$ was used and both steps are lossless. Thus $3\mid B$ since $C=B-1,D=B-2$ are units. Reducing $3BQ=AP^2-BP+C$ modulo 3 gives $d=1\bmod3$, hence $h=1\bmod3$. The smallest negative-row drops allowed by these arithmetic conditions are 33 and 19.

## 3. Counting beyond equality

For $E\ne0$, any fixed $(d,j,r,f)$ fixes E independently of A, of size $O(X^5)$ since $T,J\le X/10$. Thus there are $O_\epsilon(X^\epsilon)$ choices for C by the elementary divisor bound, and A follows. This gives the second term of (1).

When $E=0$ write $|j|=a u^2, |r|=a v^2$ with a squarefree and $u,v>0$. There are $O(J\log(2J))$ signed pairs with this property. We have
$$ v f^2=3a u^3 |3(d-j)-f| . $$
Put $L=3a u^3/(3a u^3,v)$. Then $L\mid f^2$, so f is a multiple of $\prod_{p\mid L}p^{\lceil v_p(L)/2\rceil}\ge\sqrt L$. Moreover $f^2\ll L(T+J)$ since $|f|\le2T$. Thus only $O(\sqrt{T+J})$ nonzero f occur per pair, and each fixes at most two d. Counting all X-scale levels proves the first term. For fixed J choose $\epsilon<3\delta/2$ to absorb the second term.

**Limit.** Rare levels can recur. Large drops, other cancellation regimes and bounded trajectories are not covered.
