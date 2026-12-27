SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R34-X | Numerator growth after an actual change of square class

Consider the original square greedy rule, first root $X\le n<2X$. Write
$$ R=a/b,\quad b=an^2-B,\quad (a,B)=1,\quad S=R-1/n^2,\quad
 m=\lceil S^{-1/2}\rceil,\quad W=S-1/m^2. $$
All counts below are of **distinct reduced starting rationals**. Count $W=0$ with numerator zero. Assume $1\le a,B\le U=X^\epsilon$, $0\le\epsilon\le1/20$. This forces the stated first root and $S>0$ for large X. The initial class changes exactly when $aB$ is nonsquare since $S/R=B/(an^2)$.

**Theorem.** Fix $17\epsilon<\tau\le1$. Among class-changing starts, the number with $\operatorname{num}(W)\le X^{2-\tau}$ is
$$
 \boxed{\ \ll X^{1-\tau/5+(17/5)\epsilon+o(1)}.\ } \tag{1}
$$
There is no hypothesis on later states. For any fixed coprime a and B with nonsquare product, the exponent is $1-\tau/5+o(1)$ (take constant U instead of 1 at $\epsilon=0$). Thus for every fixed such pair the exponent of the second remainder numerator tends to 2 in density over n: the upper bound follows from $\operatorname{num}(W)\le B(2m-1)=O_{a,B}(X^2)$.

**Joint consequence.** At $\epsilon=1/20,\tau=1$ the exponent in (1) is $97/100$. Remove the initial class restriction. For $J\ge(\log_2 X)/2$ there are at most $X^{97/100+o(1)}$ starts with these same small $a,B$, strict through index J and with reduced numerators $a_i\le n_i^{1/20}$ through J. Indeed for the changing class, $m\ll X^{2+1/40}$ and $a_1\le B$, so the third root $n_2\ll m^2\sqrt{a_1}$ by the strict gap. Hence $a_2<X$ and (1) applies. For the unchanged class apply [R33](../../round33/r33-X/report.md), whose exponent $3049/3200$ is smaller. In particular outside an exceptional set of at most this many first roots, **every** small-defect start in the specified range must terminate in the window or exceed one of the numerator caps. This is not a statement of density along a trajectory. Large B and subsequent large numerators remain uncontrolled.

## 1. Reduction and the rotating quadratic

Fix a,B. Set $h=\sqrt{B/a}$ and $\alpha=1/h$. With $a'/b'=S$ reduced,
$$
 b'=n^2 b/(B,n^4),\quad L=a'm^2-b',\qquad
 L=\operatorname{num}(W)\,(L,m^4).
$$
Indeed $(B,bn^2)=(B,n^4)$ and $(L,b'm^2)=(L,m^4)$ by reduction at the second step. These hold also for $L=0$. Write
$$ u=(n,m),\quad v=(b,m),\quad d=\operatorname{lcm}(u,v). $$
For $L>0$, $(L,m^4)$ divides $(b'^2,m^4)$ because $L\mid a'm^2-b'$. As $b'^2\mid n^4 b^2$, this last gcd divides $u^4 v^4$ (compare prime orders). Hence also in the zero case
$$ 0\le L\le X^{2-\tau}(uv)^4,\qquad uv=d(u,v)\le dB. \tag{2} $$
The change of class makes both $\alpha$ and $\beta=1/\sqrt{aB}$ irrational. For either $\theta=\alpha,\beta$ and integer $q\ge1$,
$$ \|q\theta\|\gg (Uq)^{-1}. \tag{3} $$
Subtract the square of the nearest integer from $q^2\theta^2$: after multiplying by B or $aB$ the result is a nonzero integer. If the nearest integer is positive, the sum of the two square roots is at most $3q\theta$; otherwise use $\theta\ge1/U$ directly. Here $\|\cdot\|$ denotes distance to the nearest integer.

Uniformly, by the identity for the reciprocal root,
$$ x=S^{-1/2}=\alpha n^2-h/2+O(U^{3/2}/X^2),\qquad
 0\le m-x=\frac{L}{a'(m+x)}<1,\quad m\asymp\alpha X^2. \tag{4} $$
For example the positive difference $\alpha n^2-h/2-x$ is $h^3/[2(n+\sqrt{n^2-h^2})^2]$.

## 2. An averaged spacing bound

Put
$$ \kappa=(\tau-9\epsilon/2)/5,\qquad \lambda=3(1+\epsilon)/5. $$
We have $0<2\kappa<\lambda<1$. For $D\le X^\lambda$, for each integer $D\le f<2D$ take at most $H$ residue classes of n modulo f, and for each class a target $\xi$ on the circle. The number of matches
$$ \|\alpha n^2/f-\xi\|\ll X^{-\kappa} $$
summed over those classes and f is at most
$$ H X^{o(1)}(X^{1-\kappa}+\sqrt{DUX}). \tag{5} $$
It suffices to sum one arbitrary progression per f, then repeat. Use a Fejér kernel of length $K\asymp X^\kappa$ with sufficiently small constant. On the target arc of radius $1/(2K)$, $K^{-2}|\sum_{j=0}^{K-1}\exp(2\pi i j t)|^2$ is bounded below by $4/\pi^2$ by the sine formula. Expansion gives the first term and an error bounded by a constant times
$$ K^{-1}\sum_{f}\sum_{1\le j<K}|S_{fj}|,\qquad
 S_{fj}=\sum_{n\text{ in the progression}}\exp(2\pi i j\alpha n^2/f). $$
Squaring each sum and grouping by the difference $fr$ gives
$$ |S_{fj}|^2\ll X/D+\sum_{1\le r\le X/f}\min(X/D,\|2\alpha jfr\|^{-1}) $$
by the finite geometric sum. Crucially, combine the **three** positive factors $jfr$ before estimating. Each product up to $KX$ occurs $X^{o(1)}$ times by the divisor bound. By (3), the points $2\alpha l$ modulo one, $1\le l\le KX$, are separated from each other and zero by $\gg1/(UKX)$. Ordering distances to zero and summing reciprocals therefore costs $\ll UKX\log(2KX)$. The diagonal costs $O(KX)$. Cauchy–Schwarz proves (5). This does not assume independence of roots or random rounding.

## 3. Three ranges

**Small overlap:** if $d<X^\kappa$, (2)–(4) give
$$ m-x\ll X^{-\tau+4\kappa+9\epsilon/2}=X^{-\kappa}. $$
Use (5) with only $f=1,\xi=h/2$.

**Medium overlap:** if any of $d,u,v$ is in $[X^\kappa,X^\lambda]$, use that number as f. It divides m, hence (4) gives the target $\xi=h/(2f)$ in (5) with error $O(1/f)$. Every prime power exactly dividing f divides either n or b. Assign each to one side, writing $f=f_1f_2$ coprime with $f_1\mid n$ and $f_2\mid an^2-B$. At most $X^{o(1)}$ assignments are possible. Necessarily $(a,f_2)=1$; the quadratic congruence has at most $4^{\omega(f_2)}\sqrt{(B,f_2)}$ solutions by prime powers (strip the even valuation before solving for unit roots, or count roots of zero directly). Thus $H\le X^{o(1)}\sqrt U$ suffices in (5). Sum dyadic blocks; $(1+\lambda+\epsilon)/2\le1-\kappa$.

**Large overlap:** otherwise $d\ge X^\kappa$ forces either $u$ or $v$ above $X^\lambda$, since $uv<X^{2\kappa}$ if both are below $X^\kappa$. In a dyadic block $D\le u<2D$, put $j=n^2/u\ll X^2/D$. Then n divides j, and $\|\alpha j\|\ll(1+h)/D$ by (4). By (3) and separation from zero there are $\ll U(1+h)X^2/D^2$ possible j (no additive one is needed); each costs only a divisor factor.

In a block $D\le v<2D$, put $j=b/v\asymp aX^2/D$. Since $\beta b=\alpha n^2-h$, we have $\|\beta j\|\ll(1+h)/D$. There are $\ll Ua(1+h)X^2/D^2\ll U^2 X^2/D^2$ such j, again using the distance from zero. Recover n by $an^2\equiv B\bmod j$, costing at most $X^{o(1)}\sqrt U(1+D/(aX))$ per j. Thus both large ranges cost at most $X^{o(1)}\sqrt U X^{2+2\epsilon-2\lambda}$, since $D\ge X^\lambda$ and $\lambda<1$. Here $2+2\epsilon-2\lambda\le1-\kappa$.

In total we have at most $X^{1-\kappa+o(1)}\sqrt U$ possibilities at fixed a,B. Summing over at most $U^2$ pairs gives (1). [Initial check](change.py) · [arithmetic checks](scales.py) · [independent finite review](../r34-redteam/audit_x.py).
