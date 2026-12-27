SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R58-X | Transfer to two squarefree cuts four steps apart

Use the ordinary three-choice block $5\le n<m<N$ of [R57](../../round57/r57-X/report.md), with sum $a/q$ reduced. Write $b$ for the largest integer whose square divides q, and keep $w=q/\gcd(q,nm)$, $z=nm/N=s/r$ reduced. We show:
* $n\ll b^{32}$, with the same bound in terms of the lcm of the two endpoint square parts' square roots by [R56](../../round56/r56-X/report.md).
* If a root h immediately precedes these three, and the **four-term sum has squarefree reduced denominator**, then $h=b$ and
$$ \boxed{\qquad n\ll h^{127/4}.\qquad} $$
In particular this applies when the rational remainders before and after four consecutive choices both have squarefree denominator, including a zero final remainder. There is no assumption of termination beyond the block. It gives a restriction on a four-step return, not the impossibility of such returns.

## 1. Stronger cancellation parameter

Use X,Y,F of R57. We recall
$$
 X<7w^2,\quad FY=X^2+w^4z^2,\quad Xn=F^2+(wz)^2,\quad mF=w(n^2+z^2),
 \qquad w^2 F+Y=XLa,\quad L=wnm/q\in\mathbb N.
$$
Indeed $L=kl$ in the notation there. At a prime of r, the last root N has strictly largest order, so $v(w)=2v(r)+v(nm)$, $v(b)=v(r)+v(nm)$. By [R55](../../round55/r55-X/terminal.md) put
$$ u=w/r^2,\quad B=ru=w/r,\quad t=b/B,\quad G=\gcd(X,Y),\quad x=X/G,\ y=Y/G .$$
These are positive integers, and $(t,r)=1$. We strengthen R57 to
$$ s\mid uG^2,\qquad C=uG^2/s.                                           \tag{1} $$
At a prime of s, r is a unit. If $v(Y)\ge v(X)$ this follows from R57. Otherwise $w^2F+Y$ is divisible by X so $v(w^2 F)=v(Y)$. Then $v(FY)=2v(Y)-2v(w)<2v(X)$ and $4v(w)+2v(s)=2v(Y)-2v(w)$, proving (1).

We have
$$ F=\frac{G}{y}\left(x^2+B^6G^2/C^2\right),\qquad
 n\le 2Xx^2/y^2 + 2B^{12} X^5/(x^6y^2 C^4)+B^2u^2 X^3/(x^4 C^2).          \tag{2} $$
Here $wz=BuG^2/C$. With $W=7w^2/X\ge1$ and $w=b^2/(ut^2)$ this gives
$$ n\ll b^{16}+b^{32}/D,\qquad D=t^{32} u^{10} W^5 x^6 y^2 C^4.            \tag{3} $$
Indeed $x\le X$ and $B,u\le b$. This proves the first claim.

## 2. A second integer, without the large unknown roots

Write $q=b^2 c$ with c squarefree. Because $s\mid nm$ we have
$$ G^2\mid C t^2 c L,\qquad G\mid C t^2 L .$$
The first follows by $ws\mid wnm=qL$ and $wu=B^2$; the second holds prime by prime since c is squarefree. Multiplying $w^2 F+Y=XLa$ by $C^2 y/G$ gives
$$ C^2 x y L a=C^2(w^2 x^2+y^2)+w^2 B^6 G^2 .$$
Multiply by $C t^2$ and reduce modulo G. Hence
$$ j=C^3t^2(w^2 x^2+y^2)/G\in\mathbb N .                                 \tag{4} $$
This identity also restricts any triple near the upper boundary without a predecessor.

## 3. The predecessor forces a small positive multiple of r

Now $1/h^2+a/q$ has squarefree denominator. R56 gives $h=b$. At each prime p of r only h and N have top order $e=v_p(N)=v_p(h)$. The next order is at most $e-v_p(r)$, so after scaling the sum by $N^2$,
$$ (N/h)^2+1\equiv0\bmod p^{2v_p(r)-1}. $$
In particular every odd prime dividing r is 1 modulo 4 and $4\nmid r$. We only need the congruence modulo r.

For clarity, fractions in the next congruences are taken after cancelling p-powers. At a prime p of r put $f=v_p(n)$, $g=v_p(m)$, $i=v_p(r)>0$, so $v_p(u)=f+g$. Then
$$ F=u(r^2 n^2+s^2)/m,\quad v_p(F)=f,\quad v_p(wz)=i+f+g .$$
By $Xn=F^2+(wz)^2$, $v_p(X)=f$; also $v_p(Y)=f$ by $FY=X^2+w^4z^2$. The discarded terms below are smaller p-adically by at least $2i$:
$$
 \frac{N}{h}=\frac{n(r^2 n^2+s^2)}{Fts}
 \equiv \frac{ns}{Ft}\equiv\frac{Fs}{Xt}\equiv\frac{Xs}{Yt}
 =\frac{uG^2 x}{C y t}\pmod {p^{2i}} .
$$
Consequently $r\mid u^2G^4 x^2+(Cyt)^2$. Multiply by $j^4$ and substitute (4), using $r\mid w$. This yields the essential inequality
$$ r\ \le\ u^2 x^2 C^{12}t^8 y^8+(Cyt)^2 j^4 .                           \tag{5} $$
The right side is positive, so this is more than a congruence on free residues.

If $y>w$ then $D\ge t^{32}y^2>t w\ge b$. Otherwise $j\le 2C^3 t^2 w^2 x^2/G\ll C^3t^2 W x^3$. Multiplying (5) by ut gives
$$ b\ll u^3 t^9 x^2 C^{12}y^8+u t^{11} C^{14}y^2 W^4 x^{12}\ll D^4.$$
Inserting this into (3) proves the second assertion.

## 4. Boundary check

The [initial family test](edge.py) includes $w=r^2$, $X=r^4+1$, $G=X$, $C=x=y=1$. At $t=1$ the predecessor congruence requires $r\mid X^4+1$, hence $r\mid2$. If t grows instead, $r\mid1+t^2$. This explains why a large three-root example need not transfer to squarefree four-step words. The numerical test does not assert squarefreeness of a polynomial family.

There really are examples with $r>1$ and a squarefree predecessor. For instance
$$ \frac{62788}{1524385}=\frac1{5^2}+\frac1{29^2}+\frac1{10513^2}+\frac1{1524385^2} .$$
The input denominator is $5\cdot29\cdot10513$ and the three-term block has $r=5$. All decisions and squarefreeness are checked by [direct replay](../r58-redteam/square.py). This example rules out simply imposing $r=1$ on the four-step problem.
