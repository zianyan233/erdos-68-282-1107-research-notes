SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R44-O / work in progress

Try to improve [the exponent-one restart](../../round41/r41-O/report.md). An erasure at $p^2$ with peak below $2p^2$ forces absence of 3 on the last high stretch. Test the idea that this excludes both constant-rise attractors of [the sign sieve](../../round42/r42-O/report.md).

[Finite-field core](phase.py): at 3 the step +3 has empty core, but +1 has four surviving states. In fact $b=-1,d=1$ formally satisfies the +1 equations at every modulus and every height. Thus the attempted removal of +1 fails even at arbitrary fixed precision; one cannot infer linear excess merely from absence of 3. The density of forced exceptions near multiples of the remaining primes matters. Next: on the 3-free stretch the only long constant runs are +1, so a **single** p with $p>m$ obstructs m residues (not two primes and $m^2$ residues). Determine how far this goes for higher peaks where 3 survives; at a 3-present stretch the sign sieve instead allows +3. Separate costs by the exact payment output and prove any amplification with no assumed permanent 3 status.
