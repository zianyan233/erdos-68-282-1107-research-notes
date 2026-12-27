SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R103-X | Attempted exact infinite rational orbit; handoff

No terminal-height truncation. No proof or counterexample. The first two exact mechanisms below fail; the last is an open construction constraint, not evidence of an infinite solution. All calculations concern the original square greedy rule, taking an ordinary tail with roots at least 5. Reproduce the identities on the small test set with python3 -B verify.py here.

## The odd-gap reset fails

Take odd t at least 3, $s=t^2-2$, $n=s(s-1)t/2$, $R=1/(n^2-s^2)$. Then $0<s^2<2n-1$ and
$$
 (R-1/n^2)^{-1}=m^2-h^2,\qquad
 h=(s^2-1)/2,\qquad m=h(s^2-2)/2 .
$$
In particular h is divisible by four, and $m=h z/2$ with z odd and $h^2<2m-1$. At any such gap the next post-subtraction reciprocal is
$$ ((z^2-2)h/4)^2 - (h/2)^2 .$$
As long as four divides h this gives the same shape with h halved and z replaced by $z^2-2$, still odd and larger. When exactly one factor of two remains in h, the proposed next root is a half-integer, not an integer. Therefore the formulas do not give an infinite construction. The failed extension does not decide the actual subsequent orbit.

## An exact two-variable telescope fails on integrality

For positive x put $P(x)=x(x+2)/(2(x+1))$, $Q(x)=((x+1)^2+1)/(2(x+1))$, so $Q^2-P^2=1$. Write
$$ F(x,y)=x^{-2}+(1+P(x)^{-2})y^{-2},\qquad
 z=P(x)yQ(y)/P(y)=\frac{x(x+2)((y+1)^2+1)}{2(x+1)(y+2)}.$$
Then $F(x,y)-F(y,z)=x^{-2}$ exactly. If there were an infinite positive integer orbit starting with $y>x\ge5$, this would give a counterexample: $z\sim xy/2$, the consecutive log ratios approach the golden ratio (by the Fibonacci linear recurrence with bounded additive errors and positive exponential growth), and hence the extra part of F is $o(x^{-3})$. The tail would be strictly greedy and positive at every step.

But along any such orbit put $A_i=x(x+2)/(y+2)$ at an adjacent pair of roots. Integrality of z implies $2A_i$ integral, since $\gcd(y+2,(y+1)^2+1)$ divides two. Direct multiplication gives
$$
 A_i A_{i+1}=2(x+1)\frac{y(y+2)}{(y+1)^2+1}\frac{z}{z+2}.
$$
The right side is strictly below $2(x+1)$ by $O(x/y^2+x/z)=o(1)$, impossible on the quarter-integer grid. No finite height assumption occurs here.

## A movable Pythagorean parameter

For an alternate exact construction allow a different rational parameter at each step. With $H_i=1/\sqrt{R_i}$ suppose the primitive Pythagorean leg and hypotenuse are
$$ A_i=(m_i^2-1)/2,\quad B_i=m_i,\quad C_i=(m_i^2+1)/2 $$
for odd $m_i>1$, and $H_i/n_i=A_i/C_i$. This is a **restriction**, not a reduction of arbitrary trajectories. Writing $H_i$ in lowest terms gives
$$ H_i=A_i U_i/D_i,\quad D_i\mid C_i,\quad (U_i,D_i)=1,\quad 0<U_i<D_i,\quad n_i=U_i C_i/D_i.$$
Indeed $A_i,C_i$ are coprime and $n_i-H_i=U_i/D_i$. The exact subtraction gives $H_{i+1}=n_i A_i/B_i$. Thus writing $g_i=(U_i,m_i)$ the required recursion is
$$
 D_{i+1}=m_i/g_i,\qquad
 (m_{i+1}^2-1)U_{i+1}=(U_i/g_i)(m_i^4-1)/(2D_i).
$$
Conversely these identities and the displayed constraints at **every** index would produce a rational counterexample starting with any root at least 5. In particular, reducing modulo $D_{i+1}\mid m_{i+1}^2+1$ gives
$$4U_{i+1}D_i\equiv U_i/g_i\pmod{D_{i+1}}.$$
A genuine first transition is $(m,D,U)=(5,13,6)\to(7,5,3)$: the roots are 6 and 15, and then $H_2=360/7$. Here the next required value of $m_2^2$ would be 181, so this is **not** a continued construction. The new congruence does not prove there is any infinite sequence.
