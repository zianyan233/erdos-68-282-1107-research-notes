SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R33-X | Polynomial numerator budgets, and a matching obstruction at short horizons

Use the [R32](../../round32/r32-X/report.md) notation for the original square greedy subtraction. Count distinct positive reduced starting rationals with strict steps through index $J\ge6$, initial root $X\le n_0<2X$, $R_1/R_0$ a rational square, and $a_i\le n_i^\eta$ for $0\le i\le J$, with **fixed** $0\le\eta\le1/20$. No further equal classes are assumed.

**Claim.** Uniformly in the horizon, the count is at most
$$
 X^{o(1)}\left(X^{E(\eta)}+X^{1+\eta/2}/2^J\right),
 \qquad E(\eta)=\tfrac12+\tfrac92(2+\eta/4)\eta .
$$
For $2^{J-1}\le X$ the count is at least $\gg X^{1+\eta/2}/2^J$. In particular the upper bound is sharp up to subpower factors whenever the second term dominates. At $\eta=1/20$ we have $E=3049/3200<1$; for $J\ge(\log_2 X)/2$ the first term suffices. This is a finite-window statement with a positive power allowance; the count is neither a time frequency nor an estimate without the initial class restriction.

## 1. Inversion with the right grid

Write a rational gap $g=\sqrt{z^2-1/R}=U/V$ reduced at root z and $z^2/g=W/T$ reduced. The next root is y, with offset $c=2y-2z^2/g+g$. The current and next numerators are $V^2,T^2$ by the two reciprocal identities. Also $T=U/(U,z^2)$ and $(T,V)=1$. Thus
$$ \operatorname{den}(c)=VT/(T,2),\qquad
 0\le c<2,\qquad y\asymp z^2/g . $$
The sign holds for sufficiently large z under our caps: $c>-O(z^{-1/2})$ by [R27 §1](../../round27/r27-X/report.md), while $VT\ll z^{(3+\eta/2)\eta/2}$ since $y\ll z^{2+\eta/2}$. For fixed g there are only divisor-many T, and for a given T at most T choices of c since $c-g$ lies on a grid of spacing $2/T$. The divisor counts below are $X^{o(1)}$ for a fixed number of initial steps, where sizes are polynomial in X.

Call $c=0$ a halving D, $c=g$ a collision C, and the other cases regular. At a regular step write $K$ for the next squared gap, r for the root after y, and A for the numerator at r. Then
$$
 K=cy+(g^2-c^2)/4=(c/g)z^2+(g-c)^2/4,\qquad
 r\ll y^{3/2}(VT)^{1/2}
$$
because $K\gg y/(VT)$. As in R32, with $F=\operatorname{den}(4T^2c)$,
$$ L=T^2K,\quad B=FT^2(g^2-c^2)=4FL-4FT^2cy,\quad L\mid A B^4. $$
At fixed $g,T,c,A$, the positive divisors of the nonzero right side give at most that many starts: L recovers y linearly, then $z^2$ and R. Write $\lambda=2+\eta/4$. The combined cost of choosing c and A is at most
$$ O(T r^\eta)\ll y^{\lambda\eta} V^{\eta/2} . $$

## 2. Counting short prefixes without collisions

For a regular initial step, $g<2\sqrt X,\ V\ll X^{\eta/2}$ give $O(X^{1/2+\eta})$ gap choices. Using $y\ll X^{2+\eta/2}$ gives exponent
$$ \tfrac12+\eta[1+(2+\eta/2)\lambda+\eta/4]\le E(\eta). $$

For exactly $s=1,2$ initial halvings before a regular step, the starting gap h is an integer (indeed divisible by $2^s$), and $g=h/2^s$ at the regular step. Each halving sends $(z,g)$ to $(z^2/g-g/2,g/2)$. On $H\le h<2H$ with $H\le 2\sqrt X$, the regular step has
$$ y\ll X^b/H^{b-1},\qquad b=2^{s+1}. $$
Each recovered state lifts uniquely through the specified halvings. The dyadic cost is at most $X^{o(1)} H(X^b/H^{b-1})^{\lambda\eta}$. Since $7\lambda\eta<1$, the largest H gives exponent $1/2+(b+1)\lambda\eta/2$, as required.

## 3. Collisions: count rather than exclude

Start with a collision at root N with gap $h=U/V<2$. Then $U\mid N^2$, the next root is $N^2/h$ and the next gap N. Suppose there follow $s=0,1,2$ halvings, then a regular step. Set $g=N/2^s$ (integral) and
$$
 Q_0(t)=t,\quad Q_{j+1}=2Q_j^2-1,\quad
 z=g Q_s(N/h),\quad T=\operatorname{den}(z^2/g).
$$
These follow directly from the root/gap ratio during D. Here $T\mid U^{2^{s+1}}$ and $T\le U^2$: the denominator of $N/h$ has square dividing U, so that of $Q_s(N/h)$ is at most $U^{2^{s-1}}$. As z is integral, $T=\operatorname{den}(z Q_s(N/h))$ divides this latter denominator.

**Counting lemma.** At fixed $h,s,T,c,A$ there are $X^{o(1)}$ possible N. In fact with variable t set
$$ P(t)=4c t Q_s(2^s t/h)^2+(t-c)^2. $$
Then $P(g)=4K$. Its degree is $2^{s+1}+1$. Strip all factors $t\pm c$; a nonconstant polynomial remains. For $s=0$, $P(c)\ne0$ and the linear coefficient is negative, excluding a multiple of $(t+c)^3$. For $s\ge1$ the next-to-leading coefficient vanishes and an odd number of roots among $\pm c$ cannot have sum zero.

Clear denominators after stripping to obtain an integer polynomial $B^*$ of positive bounded degree. More explicitly, write $c=u/v$ reduced and $T^2P(t)/4=(a/b) B^*(t)(vt-u)^j(vt+u)^k$ with a,b positive integers after choosing the sign. By $L\mid A B^4$ in §1,
$$
 B^*(g)\mid b A (FT^2)^4 (vg-u)^4(vg+u)^4.
$$
Here $B^*(g)\mid bL$ and $v^8 B(g)^4=(FT^2)^4(vg-u)^4(vg+u)^4$ where B denotes the §1 constant evaluated at g. The gcd of $B^*(g)$ with either linear value divides $v^{\deg B^*} B^*(\pm c)$ by evaluation. Therefore the nonzero $B^*(g)$ divides a fixed nonzero integer of polynomial size, obtained by replacing the linear values in the last display by these evaluation constants. All denominators, clearing factors and evaluations have polynomial size since degrees are bounded and the parameters have polynomial height. For each signed divisor there are boundedly many g. This proves the lemma without assuming subpower coefficient heights.

For a collision at index zero there are $O(X^\eta)$ choices of h. The T choices cost a divisor factor; c costs $O(U^2)\ll X^\eta$. Moreover
$$ y\ll X^{9+4\eta},\qquad r\ll y^{3/2}T^{1/2} $$
by the expression for z and $1/h\le V$. Counting A gives total exponent at most $\eta[2+3(9+4\eta)/2+\eta/2]\le E(\eta)$.

A D immediately followed by C forces initial gap 2, initial root even, and collision root $N=n_0^2/2-1$ odd, with collision gap 1. Thus another D immediately after C is impossible; the next gap is N, too large for C, hence regular. The lemma applies with $s=0,h=T=1$, $y\ll X^6$ and $r\ll X^9$, giving exponent $9\eta$. Two consecutive C are impossible since the new gap is large. A run of two or more D cannot end in C when enough later caps are available, as made precise next.

## 4. Long runs, exits and the horizon

If three or more consecutive D end at the first non-D step t with at least three later caps, write g,z for its gap and root. The last three halvings, starting at gap $8g$ and root $>32g^2$, give $z\gg g^9,\ y\gg g^{17}$. For $g\ge2$, [R24 §1](../../round24/r24-X/report.md) gives $a_{t+2}\ge y/(g^8 T^7)\gg y^{1-8/17-7\eta/2}$, whereas $a_{t+2}\le r^\eta\ll y^{(3/2+\eta/4)\eta}$. These contradict for large X. For $g=1$ after **at least two** D the root z is odd. R24 gives $a_{t+3}\gg z^2$ and $n_{t+3}\asymp z^{9/2}$, also impossible. This covers in particular the only possible collision after exactly two D. The bounds at exits use the local scale, not a fixed polynomial bound in X.

Thus an initial D run, or one immediately after an initial C, either falls under §§2–3 or continues at least through edge $J-3$. To see the endpoint convention, test for a non-D only through $t=J-3$; earlier short exits have their needed caps, including the case D then C. If no exit is found the run length is at least $J-2$ at index zero or $J-3$ after C. By R32 §3 both starting gap and starting root at a run of length l are divisible by $2^l$. Thus $2^{J-3}\mid n_0$ also after C, because the new gap is $n_0$. At fixed $n_0$ the initial D gap divides $n_0^2$, while in case C the numerator U of h divides $n_0^2$ and $V\ll X^{\eta/2}$. The total cost is $\ll X^{o(1)}X^{1+\eta/2}/2^J$ (if there is a multiple then $2^{J-3}<2X$). This completes the upper bound.

For the matching term take every multiple N of $2^{J-1}$ in $[X,2X)$ and every integer $1\le V\le X^{\eta/2}$. Start at $1/(N^2-1/V^2)$, with reduced numerator $V^2$. The next reciprocal is $(VN^2)^2-N^2$, giving root $VN^2$ and gap N. The root is a multiple of the gap. As in R32 §3 we can now halve $J-1$ times, keeping unit numerators and strict inequalities through J. Distinct N or V give distinct starts. These finite examples are not infinite trajectories.

[Grid check](caps.py) · [polynomial identities](exit.py) · [independent audit](../r33-redteam/audit_x.py).
