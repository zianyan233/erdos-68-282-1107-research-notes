SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R78-O | A compulsory large fall or a discrete negative exit

In the [R77](../../round77/r77-O/report.md) transition suppose $0<d\le A^{1/4}/3$ and $j=C-B\in\{-3,-1,1,3\}$. Do not bound the size of the next fall or impose unit cancellation on it. The following are necessary at sufficiently large A.

* If $j>0$, either $j=3$ and the next jump is also 3, with the quadratic drop menu of R73, **or**
$$ D\le C-C/(3d^4) . \tag{1} $$
In particular any $+1$ immediately after such a drop forces (1). The bound exceeds a bounded fall for fixed d as the peak grows.
* If $j=-a$ for $a=1,3$, either (1) holds or the next jump is
$$ D-C=-a t^2,\qquad t=\frac{3a\,|3(d+a)-f|}{f^2}\in\mathbb Z_{>0},\qquad t\ll d . \tag{2} $$
Here $0<|f|<d$ is the orientation integer. At $a=1$ one needs $3\mid t$ when $C=1\bmod3$. A negative exit of bounded size therefore lies in a square progression, not an arbitrary odd residue class.

Indeed the step into C still has cancellation one. Denote the next cancellation by G; its **raw** output U satisfies $U=GD<2C$. Thus $G\ge3$ implies (1) without any modular argument. For $G=1$ put $r=D-C$. The proof of R77 (2) uses no bound on r, and gives
$$ C\mid r f^4-E,\qquad E=9j^3(3(d-j)-f)^2 . $$
We still have $0<|f|\le d$ with strict inequality for $j<0$, and $|E|\le243(4d+9)^2<C/2$. If the multiple is nonzero then $|r|\ge C/(2d^4)>3$ by the cutoff for large A, hence r is negative by the rise cap. In the zero case $r\ne0$ by parity, so it has the sign of j. For positive j both rises are now covered by R73. For negative j the square relation gives (2): a rational t with $a t^2$ integral is integral since a is squarefree. The bound follows from $|f|\ge1$.

In the exact negative case at $a=1$, C and D are units modulo 3 since $3\mid b_C$ and $G=1$. Thus if $C\equiv1\bmod3$ one needs $3\mid t$; if $C\equiv2\bmod3$ that argument alone places no condition on t. Also $B=C+1$, $3BQ=AP^2-BP+C$ and $b=AP-B$ a unit modulo 3 imply: for $B=0\bmod3$, $d=1\bmod3$; for $B=2\bmod3$, either $P=1\bmod3$ and $d=2\bmod3$, or $P=-1\bmod3$ and $d=1\bmod3$ (check the unit b as well).

**Limit.** A negative jump in (2) can grow with d. Neither this statement nor (1) prevents recovery over a much longer time. This is a local cost at a specified transition, not an average drift assertion.
