SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R25-O | Mixed signs at the lag prime

New candidate beyond the two [R24 ranges](../../round24/r24-O/report.md). No validation yet of the global inference. Fix a good prime lag $p$ at which 2 and the head primes are squares. On one phase, test the character of $U=(P^p(z)-z)/(P(z)-z)$ modulo $p$ whenever both are units. For every other good prime $q$ contributing to this quotient at a shorter period, the geometric sum forces $q\equiv1\bmod p$. Thus a negative sign forces odd valuation at exact base period $p$, but possibly at a critical input.

Key possible repair: compare signs in the **same cut progression modulo $8p$**. Critical contributions at $q$ can start only once there; after entry at the critical residue $t$ the map $P^p$ has zero derivative there modulo $q$. Writing $\Delta=P^p(t)-t$, the deviations from $t$ evolve by $\delta'=\Delta+O_q(\delta^2)$. Thus the valuation of $\delta'+\delta$ stabilizes to $v_q(\Delta)$ (odd prime), and the sign from these primes becomes a fixed mask. Bound the number of exceptional transitions globally by summing the stabilization costs over the critical displacement numerator. Check that base period one cancels in the quotient and that each critical prime of period $p$ occurs in **one** progression per phase. Mixed signs should force a genuinely new prime with nonsquare residue modulo $p$ and odd valuation regardless of the mask. Seek a bound over arbitrary moving windows, not just an eventual fixed-lag claim.

[First scan](probe.py): for the five words, primes below 4000 passing the square conditions and $p\equiv1\bmod4$, 247 of 1216 phase cycles have mixed signs. In the first word phase 1 at $p=521$, the local cycle $15,39,62$ has signs $+,-,-$. These are local states only, not evidence that a global survivor visits such a cycle. In particular zero cycles present a real obstruction.
