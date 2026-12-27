SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R57-X | Exact extremal law for the first root of three choices

Let three consecutive ordinary square greedy choices be $5\le n<m<N$, not necessarily at termination. Set $q=\operatorname{den}(n^{-2}+m^{-2}+N^{-2})$ in lowest terms and $w=q/\gcd(q,nm)$. The first root has the following **attained sharp maximum at every positive integer w**:
$$
 \boxed{\quad n\le M(w)=2w^2\big[(1+4w^{10})^2+4w^8\big].\quad}             \tag{1}
$$
Equality determines the whole block uniquely. These statements concern actual greedy inequalities and the original rational windows. They do not require that an arbitrary such block be attainable from a prescribed earlier state. By [R56](../../round56/r56-X/report.md) the block sum is itself a legitimate terminating input.

## 1. An extra divisibility retained by the numerator

Keep the [R55](../../round55/r55-X/terminal.md) and R56 parameters: $a/q$ the reduced block sum, $z=nm/N=s/r$ reduced, $J=n(a(n^2+z^2)/q-1)$, $X=w^2J$, $E=X^2+w^4z^2$, $Y=l g_0$, $F=E/Y=h l$. They are positive; X,Y,E,F and $wz$ are integers, and
$$ Xn=F^2+(wz)^2,\qquad mF=w(n^2+z^2). $$
The overlooked condition is
$$ w^2 F+Y=l(w^2 h+g_0)=l k a X,\qquad k=n/\gcd(q,n), $$
by the definition of g in R55. Thus if $G=\gcd(X,Y)$ then
$$ \boxed{\quad s\mid w X G.\quad}                                         \tag{2} $$
Indeed at a prime of s write $d,u,x,y$ for the orders of $s,w,X,Y$. If $d\le x$ there is nothing to check. Otherwise $v(E)=2x$. If $y<x$, then $v(w^2 F)=2u+2x-y>x$ so the displayed sum has order $y<x$, impossible. Hence $y\ge x$ and $v(F)\le x$. Therefore $v(n)=2v(F)-x\le x<d$, and
$$ v(m)=u+2v(n)-v(F)=u+3v(F)-2x\le u+x.$$
Now $s\mid nm$ yields $d\le u+2x$ as required.

## 2. Optimizing the two positive terms

Since $1\le G\le X$,
$$ F\le X^2/G+w^6 X^2 G\le X+w^6 X^3,\qquad wz\le w^2X^2. $$
The second inequality for F uses monotonicity of $1/t+w^6 t$ on $t\ge1$. Thus
$$ n\le X(1+w^6X^2)^2+w^4 X^3. $$
At $X\le2w^2$ this gives (1), with equality only at $X=2w^2$, $s=wX^2$, $r=1$ and $Y=X$ by equality in both bounds.

For $X>2w^2$, the upper greedy gaps from R55 give
$$
 2+w^{-2}\le J<
 \frac{n(2n-1)}{(n-1)^2}+\frac{3n^3}{m(n-1)^2}
 <2+12/\sqrt n .
$$
Indeed the first term exceeds 2 by $(3n-2)/(n-1)^2\le5/n$, and the second is at most $3\sqrt2(5/4)^3/\sqrt n$ since $m>n(n-1)/\sqrt{2n-1}$. Thus $n<144w^4<M(w)$ for $w\ge2$. At $w=1$ the four complete R55 cases have $X\le2$.

## 3. The extremizer exists in the original problem

Put $X=2w^2$, $H=1+4w^{10}$, $A=H^2+4w^8$, $B=H^3+8w^8 H+4w^6$. Take
$$ n=XA,\qquad m=wXB,\qquad N=AB . $$
These are forced at equality by the two equations in §1, since $z=wX^2$, $F=XH$ and $A^2+4w^6=HB$. They are strictly increasing ($B>A,\ A>wX$). The sum of the three terms is
$$ \frac{a_*}{q_*}=\frac{1+w^2 H}{w^2X^2 AB} $$
by $H+w^2B=(1+w^2H)A$. Modulo $a_*$, $w^2 A\equiv-1$ and $w^4 B\equiv1$; also $\gcd(a_*,w)=1$. Thus the only possible cancellation is at 2. For even w none occurs; for odd w, $H\equiv1\bmod4$, $a_*\equiv2\bmod4$, and exactly a factor 2 cancels. In both cases $q_*=w n m$ and the cancelled factor divides nm and is coprime to w, so $q/\gcd(q,nm)=w$.

The value of J is exactly 2 since $(1+w^2H)H-w^2A=1$. Consequently the sum is $(1+2/n)/(n^2+z^2)<1/(n-1)^2$. Also
$$ z^2m/n^2=\frac{8w^9}{H}\left(1+\frac{4w^6}{A^2}\right)<2 $$
because $H-4w^9\ge1$ and $A^2>16w^{15}$. Thus $z^2/n^2<2/m<(2m-1)/(m-1)^2$, exactly sufficient at m. The last remainder is $N^{-2}$. This gives a genuine terminating input in the lower window for every w, including $(58,338,4901)$ at 1.

**Limit.** The power 22 of w cannot be lowered uniformly without restricting the class of triples. For remainders three ordinary steps apart let L be the lcm of the square parts' square roots as in R56. Since $w\mid L^2$, we have $n\le M(L^2)$, of degree 44 rather than 68 in L. Sharpness in L does not follow. The extreme family terminates; it is not a nontermination witness.
