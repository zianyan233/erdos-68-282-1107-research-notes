SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R65-O | Price an entire forced lane by one integer evolution

Continue [R64](../../round64/r64-O/report.md). For a unit-cancellation lane $x\to x+s$, $s=1,3$, denominator b jumps to $b(b+x+s)/x$. The formal fixed branch $b=-s$ suggests the **exact** normalized distance
$$ u=(x-s)(b+s),\quad u'=u+u^2/(x-s)^2. $$
Write $j=x-s$. At prime p the order r of u is preserved if $r>2v_p(j)$, drops to $2r-2v_p(j)$ if smaller, and may increase only at equality. For the +1 restart from 2, p=3 has only the stationary residue after the first few steps if the lane is long: a denominator multiple of 3 cannot persist through the next 3-divisible height, and at height 1 mod 3 the residue 1 sends it to zero. At $r=2k$ each equality with $v_3(j)=k$ sends the leading unit c to $c+c^2\bmod3$. Determine which precision can be regenerated before the next higher-order row. Try to bound actual long runs or the density of inputs, rather than increase a finite height cutoff. For the +3 lane also test small primes coprime to 3. A formal -s run at every finite resolution is not an actual positive orbit.
