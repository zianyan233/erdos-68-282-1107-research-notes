SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R94-X | A return after a class change and full rank at three cuts

This is an arithmetic obstruction on the **original square-greedy orbit**. It uses no polynomial recipe, cancellation bound, assumed list of classes, or number-theoretic conjecture. It is a growth-dependent necessary condition, not a solution of Erdős #282.

## 1. Results

On an infinite rational trajectory set $\lambda=\liminf \log n_{i+1}/\log n_i$ using the actual late ordinary roots. Let $h(t)=1/(t-1)-1$. Define the two thresholds
$$
 \alpha=1.83041485\ldots,\qquad 6h(\alpha)+8-2\alpha+2\alpha^2-2\alpha^3=0,
$$
$$
 \beta=1.86516155\ldots,\qquad 8h(\beta)+8+2\beta-2\beta^3=0.
$$
The defining functions decrease strictly on $(1.8,2)$ and change sign there.

* If $\lambda>\alpha$, then after a finite prefix there is **no return to the same square class at distance two**, even when the intervening remainder has a different class.
* If $\lambda>\beta$, **every** sufficiently late triple of consecutive remainders is linearly independent modulo rational squares. This includes the three-factor relation, not just the three possible pair coincidences.

The local laws below are stronger than the exclusions: after excluding explicitly specified shorter relations, they give **integer-valued** restrictions at the thresholds. The two new relations have different natural integer grids. Using an unrestricted single square-root expansion would lose an important power of the starting denominator in the three-factor case.

## 2. Raw variables and the two centers

Let $n,m,z,w$ be four actual consecutive ordinary roots, with incoming reduced rational $R_0=A/B$. Write $R_1,R_2,R_3$ for successive remainders and
$$ C=A n^2-B,\qquad W=C m^2-B n^2,\qquad
 R_1=C/(Bn^2),\qquad R_2=W/(Bn^2m^2). $$
No reduction is made after the first cut. Then
$$
 [R_0 R_2]=[A W],\qquad [R_0 R_1 R_2]=[A B C W],\qquad [R_0 R_1]=[A C].
$$
The brackets are positive rational square classes. Write $e=z-R_2^{-1/2}\in(0,1)$, and
$$
 X=A n^2-C/2,\quad T=n\sqrt{A B},\quad Y=m\sqrt{A C},\quad P=C^2-4 A W.
$$
The two exact square identities are
$$
 T^2=X^2-C^2/4,\qquad Y^2=T^2+AW=X^2-P/4.             \tag{1}
$$
At ordinary roots with each jump at least a fixed power $t\in(1.8,2)$, meaning $m\ge n^t,z\ge m^t,w\ge z^t$,
$$
 C=\frac{A n^4}{m^2}(1+O(n^{-1})),\quad
 W=\frac{A n^4m^2}{z^2}(1+O(n^{-1})),\quad
 e=\frac{z^3}{2w^2}(1+O(n^{-1})).                                  \tag{2}
$$
Indeed $B=A(n-O(1))^2$, use the next two cells, and $e=z[1-(1+z^2R_3)^{-1/2}]$. The w choice itself may terminate. Set
$$ \eta=\frac{C^2+A W}{A^2 n^4}\ll \frac{n^4}{m^4}+\frac{m^2}{z^2}\ll n^{-2}.$$
Then $T,Y,X\asymp A n^2$ and both $2Y/(T+X)$ and $2T/(Y+X)$ are $1+O(\eta)$ by (1). It is the **differences of the squares** in (1) that give this second-order error.

## 3. One skipped class

Suppose $A W=D^2$ with D a positive integer. Set
$$ E=2D z-2mX,\qquad I_2=C^3-16A E^2.$$
They are integers. Since $z=mT/D+e$,
$$ E=2D e-\frac{C^2}{4\sqrt{AC}}\frac{2Y}{T+X}.                       \tag{3}$$
Consequently
$$
 I_2=16\sqrt A\, C^{3/2} D e(1+O(\eta))
       +O(C^3\eta + A D^2 e^2).
$$
Under the local hypotheses $t=1.830$ and $A\le n^{0.410}$, we get the uniform law
$$
 \boxed{ I_2=\frac{8 A^3 n^8 z^2}{m^2 w^2}+O(n^{-0.7}). }             \tag{4}
$$
To check the absolute margins, the main term before the $O(n^{-1})$ relative error of (2) is $O(n^{0.011})$. The other errors are bounded by a constant times
$$
 A^3\left(\frac{n^{16}}{m^{10}}+\frac{n^{12}}{m^4 z^2}
                    +\frac{n^4m^2z^4}{w^4}\right);
$$
each log exponent in base n is below $-0.78$, using the lower growth bounds from right to left. If $A C$ is nonsquare, $I_2=0$ is impossible since $C^3=16A E^2$ would make $AC$ square. Thus in this case $I_2$ is eventually a **positive integer** in (4). This uses no factorization of the norm $m^2+n^2$ and no restriction on its large prime factors.

## 4. The three-factor relation

Suppose now that $A B C W$ is square. This does **not** require D of §3 to be rational. Set
$$
 F=z\sqrt{A B C W},\quad G=8F-8nBX,\qquad I_3=A G^2/B-P^2 .
$$
These are integers: $B\mid F^2$ gives $B\mid G^2$, with no assumption $B\mid F$. Multiplying by $\sqrt{A/B}$ only inside a real estimate, use $z=nm\sqrt{B/W}+e$ to obtain
$$
 \sqrt{A/B}\,G=8T(Y-X)+8A\sqrt{CW}\,e
              =-P\frac{2T}{Y+X}+8A\sqrt{CW}\,e.                    \tag{5}
$$
This reverses the roles of the two centers in (3). Squaring now gives
$$
 I_3=-16P A\sqrt{CW}\,e(1+O(\eta))
          +O(P^2\eta + A^2 C W e^2).
$$
Under $t=1.865$ and $A\le n^{0.313}$ the uniform integer law is
$$
 \boxed{ I_3=\frac{32 A^4 n^8 m^2}{w^2}+O(n^{-0.2}). }              \tag{6}
$$
In fact $-P=4AW-C^2$. The first part gives the displayed main term by (2), of size $O(n^{0.009})$ with a relative error $O(n^{-1})$. The part from $C^2$ and the remaining errors are bounded by a constant times
$$
 A^4\left(
 \frac{n^{12} z^2}{m^4w^2}
 +\frac{n^{20}}{m^{12}}+\frac{n^8 m^6}{z^6}
 +\frac{n^8 z^4}{w^4}\right).
$$
All four exponents are below $-0.22$. No relative comparison of $C^2$ and $AW$ is needed. If $I_3=0$ and $P\ne0$, $A/B$ is a rational square. If $P=0$, (1) gives $Y=X$ so $AC$ is square. Thus when neither shorter relation holds, (6) has a **positive integer** on the left for all sufficiently large n.

## 5. Return to the orbit

A rational infinite orbit on the original windows eventually follows the ordinary ceiling rule by [R80-X §1](../../round80/r80-X/report.md). Take a fixed lower growth exponent t strictly between the threshold under discussion and $\min(\lambda,2)$. The input denominator at each late cut divides the initial denominator times the product of previous squared roots. Summing their logs backwards yields
$$ A\le n^{2h(t)+o(1)} .$$
Here $2h(1.83)<0.410$ and $2h(1.865)<0.313$. The shorter pair relations at consecutive cuts are excluded by [R93-X §1](../../round93/r93-X/report.md). For (4) the log exponent of the main term is at most $6h(t)+8-2t+2t^2-2t^3+o(1)$, proving the first claim.

No individual late remainder can be square in either regime. For completeness if $R_0=(a/b)^2$ in lowest terms then $A=a^2$ and $n-b/a\ge1/a$, whereas the cell at m gives $n-b/a\ll n^3/m^2$. This already precludes recurring squares if $\lambda>1+1/\sqrt 2$, since $h(t)+3-2t<0$ then for a suitable lower exponent. Thus all shorter relations are absent above $\beta$. The main exponent in (6) is at most $8h(t)+8+2t-2t^3+o(1)$, giving the contradiction for the remaining three-factor relation.

## 6. Checks and boundary

Run **python3 -B verify.py** here. It scans true rational inputs, evaluates the two signed identities in exact quadratic arithmetic after removing one radical, and checks the exponents using rationals. The result gives neither a lower bound of the required size for the growth of a general orbit nor a contradiction from independence by itself.
