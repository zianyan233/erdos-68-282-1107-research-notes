SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R113-O | One collision of two identical units suffices, at arbitrary scale

**Unresolved.** The following reduces the **whole** problem to a one-direction carry at a single chosen scale. The carry has not been proved. In particular no infinite run follows from failure of any proof strategy below.

Use odd-denominator rationals throughout. On $D=[0,1/3)$ set $f(x)=1$ for nonterminating fresh runs, zero otherwise (including zero). This suffices by [R107](../../round107/r107-O/report.md). Write $L_j=2/[j(j-2)]$ for odd $j\ge5$. The automatic equalities are
$$
 f(x+1/j)=f(x),\qquad 0\le x<L_j.
$$
A period on $[0,W)$ means agreement whenever both arguments are in that interval.

**Criterion.** Choose just one odd $q\ge45$, or $q=35$. Put $m=\lceil q/2\rceil_{\rm odd}$ (least odd integer at least the argument). It suffices, and is necessary, to show
$$
 f(v)=0\quad\Longrightarrow\quad f(v+2/q)=0,\qquad 0\le v<L_m.       \tag{C}
$$
In particular, choose any odd $n\ge9$ and $q=n(n-2)$. Then (C) only asks to extend the already automatic implication
$$
 f(x+1/n)=0\quad\Longrightarrow\quad f(x)=0
$$
from $0\le x<L_n$ to $0\le x<L_n+L_m$. Indeed on the extension strip $x=L_n+v$, $x+1/n=1/(n-2)+v$ and $v<L_m<L_{n-2}$. Extending one unit's downward implication by order $n^{-4}$, once, would decide the question for **every** ordinary legal rational.

## Rotation and propagation

For $1/j\le h=1/j+r<1/(j-2)$, odd $j\ge7$, and $0\le v<L_j$, the first residual of $h+v$ is exactly
$$
 (r+v)\bmod L_j.
$$
Equality at the crossing chooses $j-2$, leaving zero; $L_j<L_{j-2}$ prevents a second crossing. Hence even just the implication that termination at $v$ implies termination at $v+h$ on this interval forces the period $\gcd_{\mathbb Q}(r,L_j)$ there: rotating a fiber by $r$ is a finite cycle, so the set of terminating points is empty or the entire fiber. Here the rational gcd is the positive generator of the additive subgroup.

For $h=c/Q$, $Q$ odd, $c=2$ or $4$, let $j=\lceil Q/c\rceil_{\rm odd}$, $P_c=j(j-2)$, $A_c=cj-Q$. Then $A_c$ is odd with $1\le A_c<2c$. The period is
$$
 \frac{d_c}{QP_c},\qquad d_c=\gcd(A_c(j-2),2Q)\mid Q.
$$
Moreover $d_c$ divides $A_c(2c-A_c)$ because $c(j-2)=Q-(2c-A_c)$, so $d_2\le3$, $d_4\le15$. Under (C), taking $c=2$ and temporarily replacing $Q$ by $q$, we obtain
$$
 \text{period }1/Q\text{ on }[0,W),\quad Q=qm(m-2)/d_2,\quad W=2/[m(m-2)].
$$

Two standard propagation facts (all domains used are inside D):
* If $a,b$ are periods on $[0,W)$ with $a+b\le W$, then their rational gcd is a period there: reduce modulo $a$, add $b$ to each representative, reduce again to get all rotations. In fact $b$ need only be valid as a translation from each representative in $[0,a)$.
* Thus given period $1/B$ on $[0,W)$, one may adjoin $1/k$ whenever $1/B\le L_k$ and $1/B+1/k\le W$, obtaining period $1/\operatorname{lcm}(B,k)$. If the inequalities initially hold for two consecutive odd digits $k,k+2$, all later odd digits follow. After adjoining two consecutive odd digits $i-2,i$, the modulus contains $i(i-2)\ge i(i+2)/2$ for $i\ge7$. Consequently all odd denominators eventually divide a modulus (use a sufficiently large odd multiple). All points of this interval then agree with zero; every infinite run must eventually enter the interval, a contradiction.

## Starting from any large scale

If $q\ge45$, then $Q\ge q^2(q-4)/12>6000$ and $W\ge5/Q$. We prove any period $1/Q$ on $[0,5/Q)$, $Q$ odd at least 6000, suffices. Apply the rotations twice, for $c=2,4$ with this new $Q$. Indeed $c/Q+2/P_c\le5/Q$ since $P_2>P_4\ge Q^2/25$.

The two new periods $1/B_c=d_c/(QP_c)$ coexist on $[0,2/P_2)$ and sum to at most $128/(QP_2)$ using $P_2\le Q^2/3$ and $P_4\ge Q^2/25$. To bound their combined modulus, note that $\gcd(P_2,P_4)\le15$. In detail, each cross gcd between the factors of $P_2$ and $P_4$ divides the odd part of a difference between offsets in the two sets $\{A_2,A_2-4\},\{A_4,A_4-8\}$; none coincide since the scaled odd labels differ modulo four. The product of the four bounds is $9,15,15,9$ respectively for $Q\equiv1,3,5,7\pmod8$, and bounds the product gcd (prime by prime). Therefore
$$
 \operatorname{lcm}(B_2,B_4)
 \ge \frac{Q P_2P_4}{15\cdot3\cdot15}
 \ge \frac{Q}{5625}P_2^2\ge P_2^2.
$$
The first inequality uses $Q P_c=d_c B_c$. The two initial propagation inequalities now hold for $k=P_2$ and $P_2+2$ on $[0,2/P_2)$, as required.

## The explicit smaller choice q=35

Here $m=19$, $Q=11305$, $W=70/Q$, so the same argument applies directly. There is also a short independent check of propagation. On the circle $[0,1)$ in units $1/Q$, use automatic translations by $1/165$ and $1/167$. They are rotations by
$$
 s=17/33,\qquad t=116/167,
$$
valid from $x<w=2Q/(165\cdot163)$ and $x<z=2Q/(167\cdot165)$ respectively; before reduction all endpoints are below $70$. Here $0<s<t\le w<1$, $z=1-t+s\le w$. For $w\le x<1$, put $y=x-t$. Then $0\le y\le y+s=x-1+z<z$. Reversing the $t$ edge, taking $s$, then $t$, links $x$ to $(x+s)\bmod 1$. Thus $s$ is a full rotation and yields period $1/(33Q)$. Now $167,169$ both start the propagation.

**Boundary of proof.** Condition (C) concerns an arbitrarily long terminating suffix, not just $v=0$. The first residual wraps through a whole rational circle, so proving (C) by simply appending the finite expansion of $2/q$ is not valid. [check.py](check.py) verifies identities, domain limits and finite graph tests only.
