SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R36-O | A denominator-four exception in the critical three-step test

Use [R35](../../round35/r35-O/report.md) at the critical constant $D=9/2$. Here $a,x,y,z$ are the consecutive reduced numerators at its last prime and three following states, the first two choices are $p,3r$, and $b$ is the initial denominator of this window. Thus $a/y\to9c/2$, $x/y\to3/2$, $z/y\to1$. The short CRT height $h=h(p,r)$ satisfies $h/(pr)\to1$. We give a quantitative obstruction to **simultaneous** sharp concentration at a rational centre. We also construct genuine three-step paths explaining why an unrestricted version is false.

## 1. Decoding and the obstruction

Write $Y=rj$ for the orientation in $[0,3pr)$ with $Y\equiv-1\bmod p$, $Y\equiv1\bmod3$. Put $\delta=1$ if $Y<3pr-1-Y$, and 2 otherwise, $e=j-\delta p$. By the reflected construction of h in R35,
$$ |e|r\le pr-h+1 .$$
Indeed the smaller orientation is at distance at most $pr-h$ from $pr$. Put
$$ s=2x-3y>0,\qquad d=y-z,\qquad f=(ey+x)/p .$$
The exact subtractions give
$$ ap-b=x,\quad bp=3(xr-y),\qquad bpr\equiv-z\bmod y .$$
Since $xr\equiv y\bmod p$ we have integral $f$, $(f,y)=1$ and $|f|\le y(1-h/(pr))+O(y/p)=o(y)$, using $x\asymp y$. From $(bp)^2\equiv-3xz\bmod y$, multiplication by $f^4$ and cancellation of the unit x give
$$ x^3(a-f)^2\equiv 3d f^4\pmod y .\tag{1}$$

For any integers $M,B$ with $B>0$ write $w=Ba-My$. Then
$$ E=s^3(w-Bf)^2-24d B^2 f^4\equiv0\bmod y .\tag{2}$$
**If $4\nmid B$, then E cannot vanish.** More generally for arbitrary B it can only vanish if y is even, d positive and $6sd$ a square. To see the latter conditions, d is odd by opposing parities, $f\ne0$, and equality forces $24ds$ a square by taking the ratio of squares. Odd y makes s odd, impossible by the valuation at 2.

Let y be even, $t=v_2(y)$, $S=x-3y/2$. Then x,f are odd, a even. If $E=0$, putting $A=a-f$ and $W=A-My/B$ gives $S^3W^2=3d f^4$. For $v_2(B)\le1$ the rational W has nonnegative 2-adic order. At $t=1$ the integer S is even, a contradiction. For $t\ge2$, both W and A are odd 2-adic units, with $A-W$ of order at least $t-1$. Thus $A^2-W^2$ has order at least t. But $x^3-S^3$ has order exactly $t-1$ since $x-S=3y/2$ and the remaining factor is odd. This contradicts (1) modulo $2^t$. In this last step it is essential to keep the **original** congruence, not just its multiple by eight.

Consequently, for each fixed centre $M/B$ with $4\nmid B$,
$$ \max\big\{s,|d|,|Ba-My|,\ y(1-h/(pr))\big\}\gg_B y^{1/5} .\tag{3}$$
Indeed the nonzero multiple E has magnitude at least y, and $y/p=o(1)$ in the R35 window. This forbids an overly accurate simultaneous approach, not an arbitrary $o(y)$ approach. For example it applies to $c=2/3$ with centre 3. The condition that c actually be rational is not assumed in R35.

## 2. Why the qualification matters

For every sufficiently large prime P and any integer $7\le K<P$, there are reduced positive odd-denominator starts whose **actual first three greedy choices** are $p,3r,5t$ with cancellations $1,3,1$, and with the following properties. Here t denotes the third factor, not the index in R35.

* $P\mid b$ and remains in the denominators through all three steps. With $H=P^3$, $a=H/2+O(\sqrt H)$, $x=H/3+O(\sqrt H)$, $y,z=2H/9+O(\sqrt H)$.
* No prime $\le K$ divides $prt$. Both consecutive pairs $(p,r),(r,t)$ are coprime and their reflected CRT heights, defined by the same formula as for primes, are within relative $O(1/y)$ of the product. Also $r/p^2\to1/2,\ t/r^2\to9/10$.
* At the centre $M/B=9/4$ one has $s=2,\ d=3,\ w=-8,\ f=1,\ E=0$ exactly. Thus all four quantities in (3) remain bounded.

This constructs no infinite orbit. In particular, roughness up to K is **not** simultaneous primality, and there is no requirement that b was reached from an earlier first-loss pair. The point is that an exclusion using just the three subtractions, their small prime tests and the reflected barriers would miss this possibility.

### Construction

Choose L a positive multiple of $60\cdot193\cdot11$ within a bounded distance of $\sqrt{H/(21\cdot193^2)}$. Set
$$ x=193^2(1+7L^2),\quad y=2(x-1)/3,\quad z=y-3,\quad a=9y/4-2 .$$
Require $P\nmid axyz$: among ten successive candidate multiples at most eight are forbidden by the four quadratics modulo a sufficiently large P. Here $32\mid y$, $x\equiv7\bmod9$, $3\nmid yz$, $x\equiv4\bmod5$ and $x\equiv2\bmod7$. The integers $x,y,z$ are pairwise coprime: for x and z use $3z=2x-11$ and $11\nmid x$. Also $2a=3x-7$ and $(a,x)=1$.

For an integer p set $b=ap-x$, $T=bp$, and require
$$ r=(T+3y)/(3x),\qquad 5t=(Tr+z)/y .$$
Use the following compatible local conditions.

1. Set $p\equiv x\bmod 2y$, $p\equiv1\bmod z$, $p\equiv x/a\bmod P$.
2. Impose $7p^2\equiv-4\bmod x$. This is soluble: 42 solves it modulo 193 with nonzero derivative, hence lifts to the square, and $2L$ solves it modulo $1+7L^2$, coprime to 193. Since $2a=3x-7$ and $3y=2x-2$, this makes $T+3y$ divisible by x.
3. Take $p\equiv1\bmod3$, so $3\mid b$. Choose its lift modulo 9 giving $r\equiv1\bmod3$, possible since $2ap-x$ is a unit modulo 3. Then r is integral and odd. To check that the third choice is integral and odd, work modulo $2y$: $Tr\equiv x^3(a-1)^2/3+yx(a-1)$. Substitution of $x=1+3y/2$, $a-1=9y/4-3$ gives $x^3(a-1)^2\equiv9-3y\bmod 2y$ (all terms of degree at least two vanish since $32\mid y$). Thus $Tr+z\equiv y\bmod2y$.
4. Put $N=T(T+3y)+3xz=3x(Tr+z)$. At 5 take $p\equiv1\bmod5$. Here $(x,y,z,a)\equiv(4,2,4,0)$; $T\equiv1$, $T+3y\equiv2$, $N\equiv0$ with derivative $(2T+3y)(2ap-x)$ nonzero. Choose a lift modulo 25 with $25\nmid N$. Thus $5t$ has precisely one factor 5, and neither p nor r has any. The third choice is a unit modulo 3 since $z\equiv y\bmod3$.
5. For each prime $7\le q\le K$ dividing z (including 7), $p\equiv1$, $b\equiv-3/4$, $r\equiv1/2$ modulo z using the formulas, so all three factors are units at q. For $q\mid x$ the next digit of p after the prescribed power of q can make r any residue because $2ap-x$ is a unit. Avoid zero for r and $Tr+z$, at most two exclusions since T is a unit. For $q\mid y$, $T\equiv-3$, r a unit, and $N'=(2T+3y)(2ap-x)$ is a unit since $x\equiv p\equiv1$ and $a\equiv-2$. Choose the next digit to make $5t$ a unit. For all remaining q, necessarily $q\ge11$, avoid the roots of $p(T+3y)N$ modulo q, at most seven since its constant factors at $p=0$ after removing p are units.

Choose p arbitrarily large in this progression, say $p>H^2$. The denominator b is odd and coprime to a. The first step has no cancellation since $(x,p)=1$ and $(a,x)=1$. The next reduced denominator is $Tr$, coprime to y since $Tr\equiv3\bmod y$. Finally $Tr$ is a unit modulo z by condition 5's residue computation, so $5t$ is too. These facts give exactly the stated cancellations. The inequalities $0<x<2a$, $0<3y=2x-2<2x$, $0<z<2y$ give the greedy choices, increasing with no deletions. P was excluded from all four heads and is retained. The two factor ratios follow by taking leading terms.

For the first pair, $p,r$ are coprime by $T+3y=3xr$ and $(p,3y)=1$. Its CRT coefficient is $j=p+(p-x)/y$, since $xr\equiv y\bmod p$ and $p\equiv r\equiv x\equiv1\bmod3$. It gives the smaller orientation, just above the product, with deficit $2r(p-x)/y+2$ and $f=1$. For the second pair, $(r,t)=1$ by $5yt=Tr+z$ and $(r,z)=1$. Its coefficient is $r+(30r-5y)/z$, integral by $r\equiv1/2\bmod z$ and $y\equiv3\bmod z$; the orientation is 1 modulo 3 since $t\equiv2\bmod3$. Again its relative deficit is $O(1/y)$. This proves the assertions.

[Decoder](decode.py) · [lifting construction](lift.py) · [internal review](../r36-redteam/audit_o.py)

## 3. A fourth subtraction repairs the quarter-centre exception

Return to the actual R35 windows, with third choice $ut$ where $u=u_2$ and t is the third large prime. Denote the fourth resulting numerator by V, put $d'=z-V$, and let $e_2$ be the signed CRT displacement defined as e but for the pair $(r,t)$. Define
$$ F=(e_2 z+uy)/r .$$
It is integral since $uyt\equiv z\bmod r$; here $r$ is much larger than the heads. As before $|F|\le z(1-h(r,t)/(rt))+O(z/r)$. Cancellations on both the third and fourth steps are one. The denominator before the third is $C=3r(xr-y)$ and $yut=C+z$. Therefore $C^2\equiv-yV\bmod z$. Multiplying by $F^4$, cancelling y and substituting $y\equiv d,\ 2x\equiv s+3d\bmod z$ gives
$$ E_2=9u^2d^3\big(u(s+3d)-2F\big)^2-4d'F^4\equiv0\pmod z . \tag{4}$$
If y is even, s is even and d odd, so $E_2$ is **odd**. If y is odd, E in (2) is nonzero. Thus for *every* fixed rational centre $M/B$ without any restriction on B,
$$
 \max\{s,|d|,|d'|,|Ba-My|,\ y(1-h(p,r)/(pr)),\ z(1-h(r,t)/(rt))\}
 \gg_B y^{1/5} . \tag{5}
$$
The proof uses $y\asymp z$ and the degree-five bounds on the nonzero multiple. In the even-y case the bound from (4) alone does not require a centre at all. In the R35 limit case $cu=9/2$ both normalized heights must tend to 1: $t/r^2\to(9/2)/u$ by recurrence and $h(r,t)/r^3\ge c-o(1)$ by the unmarked-pair test. The applicable centre is then $81/(4u)$. The theorem quantifies a necessary departure from that boundary but does not prohibit convergence at a slower rate.

In particular our constructed three-step family does **not** model a full critical window. It has $F=30$ and $C\equiv-3/8\bmod z$. If the fourth step has cancellation one then $64d'\equiv3\bmod z$, hence $|d'|\ge(z-3)/64$. This contradicts $d'=o(z)$ as required in R35. This distinction persists even if the three rough factors could all be taken prime.
