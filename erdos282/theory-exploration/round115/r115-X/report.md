SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R115-X | Attempt to stay just inside the *upper* cell

Instead of subtracting a dominant square from above near the lower endpoint, try \(R=1/a^2-c/(ak)^2\), \(a\ge4,\ k>0\) integral, c a fixed positive integer. To stay in this form at the next step insist on
\[
 k'^2=(2a+1)k^2-ca(a+2),\qquad a'k'=ak(a+1).
\]
An infinite positive integer solution with all \(k^2>c\) disproves the original statement: the equations give \(R-(a+1)^{-2}=1/a'^2-c/(a'k')^2>0\), and the upper bound for the strict greedy cell is automatic.

The first choice c=1 fails immediately. The sum
\[
 c k'^2+(c(a+1)-k^2)^2=k^2(k^2-c)
\]
excludes even k at c=1 by taking out the common power of four from the sum and reducing modulo four. Odd k gives even \(k'\), so no second transition. Certain other c pass this local test, e.g. c=4 and k odd. Searching short exact transitions in neg.py did not supply an orbit.

One constraint on the intended branch (h bounded below) is that the ratio \(a'/a\) must have an unbounded denominator. Put \(h=k/a,\ \epsilon=c/h^2\). Along any such infinite orbit \(a\to\infty\) by the greedy cells and
\[
 \frac{h'}h=2-\frac{1+\epsilon(1+2/a)}{a+1}.
\]
For a fixed rational seed one cannot *assume* h grows from this equation. On the intended branch with h eventually bounded below, the equation and \(\sum 1/a<\infty\) imply \(h\asymp2^i\). With
\(J=4(a'/a)^2-(2a+3)\),
\[
 (2a+1)J-1=\epsilon(1+2/a)(2a+3+J),\qquad
 J=\epsilon+(1+o(1))/(2a).
\]
Then \(J-4J'\sim1/(2a)\), using \(4\epsilon'=\epsilon+O(\epsilon/a)\) and \(a'/a\to\infty\). If v is the denominator of \(a'/a\), this requires \(vv'\gg\sqrt a\).

Also every odd \(p\nmid c\) dividing v is charged to a cube: \(p\) divides a and \(v_p(k')>v_p(k)\), so the first equation forces \(v_p(a)=2v_p(k)\) and \(p^{3v_p(k)}\mid ak\). Arbitrary rational trajectories are not required to have this form. No claim of a solution.

