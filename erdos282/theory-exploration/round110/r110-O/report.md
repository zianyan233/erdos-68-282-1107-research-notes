SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R110-O | Rejected induction at the unit input of the doubling test

One route to [R109](../../round109/r109-O/report.md) would start with $2/b$, try to force successive reduced heads to increase by one on an infinite trajectory, and then rule out that climb for positive b. The last part works: every prime divisor of the initial b persists without fees during a +1 climb and eventually divides a head. **The attempted unrestricted local forcing is false.** Even if one requires all primes to carry the same head and fee history at every depth, the history can leave at 17:
$$
 2,3,4,\ldots,17,26,51,100,61,64,83,128,53,
 \underbrace{26,43,26,43,\ldots}_{43\to26\text{ pays }3}.
$$
All other fees are one. This is only a rejection test for the induction. Different local coordinates need not come from one integer, so it does **not** furnish a bad input; there is no point increasing the prefix search.

[check.py](check.py) certifies full local image balls of the prefix up to the underbraced 26. At each p it starts with all classes modulo p. On a row $x\to y$ discard any class violating $p$-reducedness or the no-fee condition, and require $b+y$ divisible by the p-part of x, exactly at 2. Refine the ball $a+p^h\mathbb Z_p$ if necessary to fix these tests and to ensure $w=v_p(2a+y)<h$; dropping some refinements is harmless. Its image under $b\mapsto b(b+y)/x$ is **all** of the ball at the image center of depth $h+w-v_p(x)$: after factoring out that power the increment polynomial has unit linear and p-divisible quadratic coefficient. This proves surjectivity by successive digit lifting, including at 2. The code reports balls $15\bmod32$, $126\bmod243$, $9\bmod13$, $37\bmod43$; for each other head prime it certifies at least one ball. All untracked odd primes divide no prefix or suffix head or fee.

For the suffix, $y=b(b+43)/26$ and $F=y(y+78)/129$. The starting restrictions $b=3\bmod4$, $9\mid b$ persist by substitution (at 3 the second digit has order one). With $b=9+13z$, $F\bmod13$ equals $-[(9/2)(4+z)]^2$ and has simple preimages of 9. With $b=37+43z$, $y=8\bmod43$, so F is integral and affine modulo 43 in z with nonzero slope $(2\cdot37/26)(16+78)/3$. At each prime one simple inverse branch maps the target ball into itself and contracts by a factor p. Thus an infinite local continuation exists, as in [R3 §4](../../round3/r3-O/report.md). Ordinary integrality is still the missing constraint.
