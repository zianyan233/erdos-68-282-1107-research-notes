SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R55-X | A finite classification of terminal triples at fixed missing denominator

Consider the original square greedy algorithm on any ordinary suffix beginning with $n\ge5$. At a **terminal triple** the reduced state is
$$ R=a/q=1/n^2+1/m^2+1/N^2,\quad n<m<N, $$
and each ceiling is the actual ordinary one, including equality. Define
$$ W=nm,\quad w=q/(q,W),\quad N/W=r/s\text{ in lowest terms},\qquad b=\max\{d:d^2\mid q\}. $$
Here the maximum denotes the largest positive d. We obtain:

* For each fixed w, counting across **all** q, the number of such reduced states is $O_\eta(w^{2+\eta})$ for every $\eta>0$. The count comes with a finite divisor enumeration. In particular the number with fixed b is $O_\eta(b^{4+\eta})$, and the height is polynomially bounded in b.
* At $w=1$ the complete list $(a/q;n,m,N)$ is
$$
 (3/65;5,13,65),\quad (3/260;10,26,130),\quad
 (3/442;13,34,442),\quad (3/9802;58,338,4901).
$$
For **squarefree q** only the first and third remain. This tests the reduced denominator at the entrance to the triple, **not** necessarily that of the original start.
* Hence every ordinary terminal word of length at least three ends either in one of the two indicated squarefree states or at a triple entrance with a nontrivial square dividing the denominator. In particular it cannot end from a squarefree entrance with $n>13$. No assertion is made that such square divisors cannot occur, or that a general word must have an ordinary triple suffix.

## 1. Exact parameters

We have $s\mid W$ and
$$ a/q=\frac{r^2(n^2+m^2)+s^2}{r^2 W^2}. $$
At any prime dividing r the numerator here is a unit, so the order in q is twice the order in $rW$. At a prime not dividing r the order in q is at most twice the order in W. Comparing orders gives
$$ r\mid w,\quad r\mid b,\quad w/r\mid b,\quad w\mid b^2 . $$
Write
$$ A=(q,n),\quad B=q/A,\quad k=n/A,\quad h=aAk^2-B,\quad \ell=m/B,\quad z=s/r. $$
Then $(k,B)=1$, $h>0$, and $\ell$ has exact denominator w. The residual after n gives $h B\ell^2=n^2+z^2$. Introduce
$$ j=a h\ell^2-A,\qquad J=jk,\qquad g=ja k^2-h.$$
The useful small number is
$$ J=n\left(\frac{a(n^2+z^2)}q-1\right)>0 . $$
Indeed $a n^2>q$. Since $R<(n-1)^{-2}$, we have $m>n(n-1)/\sqrt{2n-1}$, so $m\ge7$ and $n/m<3/4$ for $n\ge5$. Also
$$ z^2/n^2 <(2m-1)/(m-1)^2 < 3/m $$
from the greedy upper gap at m. Consequently
$$ J<\frac{n(2n-1)}{(n-1)^2}+\frac{n^2}{(n-1)^2}\frac{3n}m\le45/16+(25/16)(9/4)<7 . $$
In particular integral J has only six possibilities. Multiplication gives $jB=Ah+a z^2$ and
$$
 h\ell^2 g=J^2+z^2,\quad J n=h^2\ell^2+z^2,\quad
 J^2 B=h^3\ell^2+(2h+g)z^2.                                             \tag{1}
$$
For example $J n=jAk^2=j(B+h)/a$ gives the middle equation, and multiplying $B=aAk^2-h$ by $J^2$ gives the last using $ja k^2=h+g$. Thus $g>0$.

## 2. The denominator of the terminal ratio is itself controlled

Put $l=w\ell,\ j_0=w^2j,\ J_0=k j_0,\ g_0=w^2g,\ S=w^2z$. These are all positive integers, $s\mid S$ and $J_0<7w^2$. Clearing (1) gives
$$
 h l^2g_0=J_0^2+S^2,\qquad
 J_0 w^2 n=h^2l^2 w^2+S^2,\qquad
 J_0^2 w^2 B=h^3l^2 w^4+(2h w^2+g_0)S^2.                                \tag{2}
$$
Multiply the last two equations and then multiply by l. The left side is divisible by s since $nBl=wW$. Reducing the right side modulo s shows $s\mid (hl)^5w^6$. Multiplying by $(lg_0)^5$ and using the first equation yields
$$ \boxed{\quad s\mid J_0^{10} w^6 .\quad}                              \tag{3}
$$
This prevents arbitrarily large common rescaling, without a height cutoff. No modular division is used.

Loop over $J_0<7w^2$, $k\mid J_0$, $r\mid w$ and s as in (3). Now $h,l,g_0$ are obtained by factoring the first integer on the right of (2), with at most divisor-many choices squared. Recover
$$ a=(h w^2+g_0)/(j_0 k^2),\quad A=(a h l^2-j_0)/w^2,\quad B=aAk^2-h . $$
Check the resulting roots and fraction directly. All bounds here are polynomial: $s\ll w^{26}$, $J_0^2+S^2\ll w^{56}$, and $h,l^2,g_0$ are bounded by this last quantity. The elementary divisor bound proves the claimed estimates by summing first over $J_0$ and then, for fixed b, over $w\mid b^2$.

## 3. The small table

If $w=1$ then $r=1$, and $gl=(J^2+s^2)/(hl)<J^2+3$ since $s^2<3n^2/m<3hl$. The [table program](triples.py) uses the slightly larger list $s\mid kJ^{12}$, which contains (3), and $gl\le J^2+3$. It tests 118142 tuples by exact integer reconstruction and rational ceilings. [An independent implementation](../r55-redteam/triples.py) instead factors $J^2+s^2$ and verifies the three greedy inequalities by cross multiplication. Squarefreeness is checked only after the table is complete. Both $65=5\cdot13$ and $442=2\cdot13\cdot17$ are squarefree; $4\mid260$, and $9802=2\cdot 4901$ with $4901=13^2\cdot29$.
