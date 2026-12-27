SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R73-O | A forced large fall after a unit drop, and two-rise restrictions

Keep the conditional odd branch of [R72](../../round72/r72-O/report.md): unbounded infinite fresh survival, rises at most three, and eventually $g_i^{3/2}\le 9a_i/2$. Write $A,B,C,D$ for consecutive numerators and b for the first denominator. Suppose late choices are $P,vQ,uR$ with P prime, $v>1$, using the dominant primes of R69. Cancellations are $1,g,G$. The following are necessary conditions, not constructions.

## 1. A unit drop cannot stay high

If $B=A-1$, then for all sufficiently large A,
$$
 \boxed{D\le \max\{1323,(A+11909)/7\}.} \tag{1}
$$
Unless the output is one of $27,675,1323$, some prime in $\{7,11,13,17,19,23\}$ must already divide b. Also if $C=A+2$ the **preceding** step into A cannot be a rise.

Indeed R72 gives $v=3,g=1$. In the $C=A$ branch that report gives $GD=A+9$ and the listed prime condition. In the other branch $C=A+2$, $3\mid A$, $A\equiv3\bmod4$, $3\nmid b$, $C\equiv2\bmod3$. Write $K=243(6f+1)^2$, $f=\pm1$, so $K=6075$ or 11907. The denominator $b_C=3bPQ$ has 3-order exactly one. By R72 (1) applied to the next pair, $u\le27B/C<27$ since $R/Q^2<9B/(Cu)$. As $0<GD<2C$ and $GD\equiv K\bmod C$, for $C>K$ only the following remain.

* $GD=C+K$. Here $G>1$ since $K>3$, and $3\nmid G$. Hence $3\nmid u$ because $3\mid b_C$. Every prime p of G divides both b and u. If $p=5$, either $5\mid K$ forcing $5\mid C$, or $5\mid K+3$ forcing $5\mid B$; both are impossible. Thus $u$ is a single prime p in the stated list, $G=p$ or $p^2$ by $G\mid u^2$. For $f=1$ also $p\ne7$ since $7\mid K$.
* $GD=K$. Here $v_3(G)=2$ by $G=(K,b_C^2)$, so $v_3(u)=1$ by the valuation rule for a loss. Since $u<27$, only $3,15,21$ occur. The coarse [screen](hits.py) using only $G\mid u^2$ and $G\mid K$ is insufficient. Put $p=|6f+1|$. Since $v_p(K)=2$, the exact $v_p(G)=\min(2v_p(b_C),2)$ is either zero or two, **never one**. Also $p\nmid C$ and $C uR=b_C+K$, so $p\mid u$ exactly when $p\mid b_C$. This removes the apparent outputs 135 and 189. We obtain
$$
\begin{array}{c|c|c|c}
 f&G& D&\text{necessary menu for }u\\ \hline
 -1&9&675&3,21\\
 -1&225&27&15\\
 1&9&1323&3,15\\
 1&441&27&21
\end{array}
$$
At D the new denominator is $-1/(G/9)$ modulo 3: divide $C uR=b_C+K$ by 3, obtaining $uR/3\equiv -(b_C/3)\bmod3$, and use the denominator update. In every row this is $-1$ since $G/9$ is a square prime to 3. Only a rise of one is possible at D since $3\mid D$. Here we assert neither that a rise can occur at the other resets nor that an infinite recovery follows.

For the preceding numerator X in the second branch, if its choice is L then its cancellation is one on a rise. We would have $b=(XL-A)L\equiv X L^2\bmod3$. But $b=AP-B\equiv1\bmod3$ and $3\mid A$, while neither $A-1$ nor $A-3$ is 1 modulo 3.

## 2. A general sparse menu for the drop preceding two rises

Suppose $d=A-B>0$ and the next two steps are rises $C=B+j,\ D=C+r$, $j,r\in\{1,3\}$. Assume $A$ large and $d\le A^{1/4}/3$. Then
$$
 \boxed{j=r=3,\qquad d=3(1+h+h^2)\quad\text{for an integer }|h|\ge5.} \tag{2}
$$
Thus the menu of drops through a cutoff T in this range has size $O(\sqrt T)$ instead of order T. In particular $d\ge63$. The statement is about consecutive rises, not net gain on arbitrary intervals.

By $vB\le3A$ we have $v=3$ at this scale; $g=G=1$ by the rises. With the same orientation as R72 §2 choose e with $eQ\equiv-1\bmod P$ and $|e|Q\le PQ-h(P,Q)+1$. Since $Q/P^2<A/(3B)$, the sharpened floor of R72 gives $|e|/P\le d/A+O(\log P/P^3)$. Consequently
$$
 f=(e C+3B)/P\in\mathbb Z,\quad 0<|f|\le d .
$$
Here $C\le A+2$, $d\le A^{1/4}$, and $A=O(i+1)$ versus $\log P=\Theta(2^i)$, so the bound follows by integrality. Nonvanishing follows since $(C,B)=1$ and $C>3$.

Use $b_C=3bPQ$, $3B Q=bP+C$, hence $B D\equiv-(bP)^2\bmod C$. Since $P f\equiv3B\bmod C$, multiplication by $f^4$ gives
$$
 r f^4\equiv9j^3(3(d-j)-f)^2\pmod C .
$$
There is no division by f. Both sides are nonnegative and less than C for all sufficiently large A: the left side is at most $3d^4\le A/27$, and the right at most $243(4d+9)^2=O(\sqrt A)$. Hence equality holds. Comparing 3-adic parity forces $r=j$. Then $f^2=3j|3(d-j)-f|$. For $j=1$ this forces $3\mid f$; for $j=3$ it first gives $3\mid f$, hence $27\mid f^2$ so $9\mid f$. Substituting $f=3j h$ gives $d=j(1+h\pm h^2)$. The negative sign is impossible since $d\ge3j|h|$ and $h\ne0$. Moreover $d\ge3j$ implies $C=A-d+j<A$, so $|f|<d$ strictly from the earlier bound on e, with error $o(1/A)$.

If $j=1$, the denominator at C and at D contains 3. Thus $C,C+1$ are units modulo 3 and $B=C-1\equiv0$. From $AP^2-BP+C=3BQ$ it follows that $d\equiv-1\bmod3$, impossible for $1+h+h^2$. Therefore $j=3$. Put $s=1+h+h^2$. Now $3\nmid B$, and reduction of
$$ B(P^2-P+1)+3sP^2+3=3BQ $$
modulo 3 and then 9 gives $P\equiv-1\bmod3$, $Q\equiv1+(s+1)/B\bmod3$. Since $s+1$ is a unit and $Q\ne3$, $Q\equiv-1\bmod3$. The CRT orientation in R72 is $Y=Q(\delta P+e)\equiv1\bmod3$ with $\delta=1$ or 2; $3\mid e$ by $3\mid f$. Thus $\delta=1$. For $h>0$, e is positive, so $PQ-h(P,Q)\ge2eQ$ by the reflected formula. (Here $h(P,Q)$ denotes the barrier, not the integer h.) This gives $2f\le d$, or $6h\le1+h+h^2$, forcing $h\ge5$.

For negative h, $3|h|<1+h+h^2$ requires $h\le-4$. At $h=-4$ the even f forces C odd since $P f\equiv3B\bmod C$ with $(B,C)=1$. Thus B is even. The last display rearranges to $3(sP^2+1)=B(3Q-P^2+P-1)$, divisible by $2B$ since the parenthesis is even. But $s=13$ gives $sP^2+1\equiv2\bmod4$, impossible. This proves (2).

Finally $9hP\equiv3B\equiv-9\bmod C$ and $3\nmid C$ give $hP\equiv-1\bmod C$. Therefore $b=AP-B\equiv-3h\bmod C$ since $A=C+3h(1+h)$. Substitution into $3BQ=bP+C$ yields $3Q\equiv-1\bmod C$. These are additional congruences on the actual choices, not just constraints on the jumps.

**Limit.** Neither the remaining quadratic menu nor the bounded resets have been shown to occur on a survivor. The restriction is not a proof of termination.
