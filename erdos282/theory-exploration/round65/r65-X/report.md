SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R65-X | A cost for every projective lift of the return vector

Use the original [R63 sample, primes, and cut](../../round63/r63-X/report.md), with fixed C and $\epsilon$ as there. We do **not** sample general rational numbers uniformly. With probability tending to one the following holds **if the expansion terminates**.

Choose **any** nonempty subset of the selected primes with product D, for which no late root is divisible by $p^2$ at any $p\mid D$. In particular the subset may use exactly two returns per prime, with or without a common pair by [R64 §4](../../round64/r64-X/report.md). Include every root x after the cut divisible by at least one of these primes. Choose any nonzero integer a coprime to D. Take **arbitrary simultaneous integer lifts**
$$ z_x\equiv a n/x\pmod{D^2},\qquad J=a^2+\sum_x z_x^2. $$
Here n is the first ordinary root; cancellation in the rational $n/x$ is performed first. Put $F(D)=\log D\,(\log\log D)^2$. Then simultaneously
$$
 \boxed{J^{1/2}>(D^2/F(D))^{1/3},\qquad |a|J>D^2/(F(D)\log D).} \tag{1}
$$
This is a restriction on actual roots with **no hypothesis about preassigned predictions**, number of roots, or which indices coincide. In particular the unscaled choice $a=1$ costs norm nearly D. Small lifts with many entries are penalized by the sum of squares, not just the largest entry.

For a prime p with highest return order $e>1$ there is a simpler deterministic alternative. Fix one such maximal root y. Lift the ratios $a y/x$ on all maximal roots x modulo $p^2$, taking $z_y=a$ a p-unit. Then $\sum_x z_x^2\ge p^2$. Indeed scaling the terminating sum by $a^2 y^2$ kills the input and all lower orders modulo $p^2$, and the positive sum cannot vanish as an integer. This does not require a common maximizing index across different primes. Together these tests apply even if some primes return at high order while others do not.

## 1. Keep the first root in the norm

Write $S=t/(wnm)$ for the starting rational. On the R63 high-probability event, no root other than n through the cut meets D. After scaling by $a^2 n^2$ the exact finite sum gives
$$
 J\equiv a^2 n t/(wm)\pmod{D^2},\qquad
 D\mid J,\qquad J/D\equiv a^2 H_D\pmod D,\quad H_D=(n/D)t/(wm)\bmod D .
$$
The second digit of the **original input**, which could be lost by reducing only modulo D, is critical here. In particular $H_D$ is a unit. If only two late roots $Dr,Ds$ carry D their two entries are $a(n/D)/r,a(n/D)/s$ modulo $D^2$. The [proposed](candidate.md) use of a gcd and the real gap alone does not force these entries to have short lifts: one can prescribe any two unit cofactor residues, choose arbitrarily large representatives with the gap, and even make their gcd one by choosing the second representative also 1 at every prime dividing the first. That construction does not impose the actual input sum.

## 2. Count norms rather than root tuples

In the [R63 cells](../../round63/r63-X/report.md) take a proposed eligible D, and fix any allowed $t\bmod D$. Conditional on exact valuation one in n, $H_D$ is uniform on the units modulo D in the complete residue count modulo $D^2$: the n-root is simple at every component, and $t/(wm)$ is a fixed unit modulo D. We only condition on inclusion of these primes, **not** on other selections, absence of returns up to the cut, or termination. We test for exceptional input residues before imposing any such conditions.

A failure of the norm bound at threshold $T=(D^2/F(D))^{1/3}$ supplies integers $1\le |a|\le T,\ 1\le J/D\le T^2/D$. Each pair with positive a (sign is irrelevant) fixes $H_D$ modulo D. Hence at most $T^3/D=D/F(D)$ possible residues, without listing any z. A failure of the second inequality implies $1\le |a|\le D$ and
$$ 1\le J/D\le D/(|a|F(D)\log D). $$
Summing over positive a gives at most $2D/F(D)$ residues. Restrict to $D\le Q^{1/\sqrt L}, L=\log\log Q$, which suffices by [R64 §1](../../round64/r64-X/report.md). Since every prime exceeds $P_0=\exp(L^4)$, $D/\varphi(D)=1+o(1)$ uniformly by $\omega(D)\ll\log Q$. Thus failure costs $O(1/F(D))$ conditional on selection.

## 3. Pay for every possible D

The total rounding cost over products, classes and cells is $w^5 Q^{o(1)}$, negligible as in [R64 §3](../../round64/r64-X/report.md) (only modulus $D^2$ is needed). The main fraction is bounded up to constants by
$$
 \sum_D F(D)^{-1}\prod_{p\mid D}2/p .
$$
Group by $2^j\le\log D<2^{j+1}$. Each group's total weight before the F penalty is at most
$$ \prod_{p\equiv3(4),\ p\le\exp(2^{j+1})}(1+2/p)\ll 2^j $$
by the inert reciprocal sum in R63. The group therefore costs $O(j^{-2})$, and the minimum j tends to infinity. This proves simultaneous avoidance and (1). The proof does not use any random-tail model.

## Boundary

No upper bound of the needed size is known here on the shortest simultaneous lift of a terminating tail. In particular (1) does not contradict trivial lifting or the late roots' real growth. It gives a necessary condition on termination, not a proof of nontermination.
