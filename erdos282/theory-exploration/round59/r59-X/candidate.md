SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R59-X | Transfer with nontrivial initial square part

Retain [R58](../../round58/r58-X/report.md) and set $b_0$ to the square-part root of the four-term sum; this divides the lcm of the roots of the corresponding endpoint square parts on any actual trajectory. Then $A=h b_0/b$ is integral, $A\mid b_0^2$. For every p with $v_p(r)>v_p(b_0)$ the h and N orders must coincide; the second largest triple order is at most $v_p(N)-v_p(r)$. Thus after multiplying the sum by $N^2$, at least $2(v_p(r)-v_p(b_0))-1$ powers of p remain. With $r_*=r/\gcd(r,b_0)$ expect
$$ r_*\mid (uG^2 x b_0)^2+(C y t A)^2 .$$
The same transfer as R58 would imply $b\ll b_0^5 D^4$, thus $n\ll b^{127/4} b_0^{5/4}$. Optimize using $A=h b_0/b$ rather than its uniform majorant. In particular if the largest term involves $A^2$, eliminate A before optimizing. Seek a counting consequence using j to fix G when the loss D is small.
