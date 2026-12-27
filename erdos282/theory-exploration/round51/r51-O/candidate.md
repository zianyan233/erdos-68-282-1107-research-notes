SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Price two long flanks rather than a single landing

[Finite test](transfer.py) for p between 5 and 101 compares all jump residues other than 3 in a constant +3 run. Use at least 2p regular jumps on each side so unit denominators at all tested positions are necessary. The previous zero height resets the allowed denominator to all units after its outgoing step. At the next zero the prescribed outgoing step requires input denominator -3. Intersect the forward and reverse sets through the switched step. The one-sided test omits the forward restriction. An initial negative-array-key error at the modular wrap was corrected by reducing the previous height modulo p. No asymptotic density claim.

For each regular-run flank, two distinct incoming denominators coalesce under the quadratic row iff their sum equals minus the next height. Can the number of failed stitches forced by this collision rule grow uniformly in p for nonidentity switches? Need a proof and a way not to lose the benefit on clusters of descents. The R50 unneeded exploratory single-prime sweep was interrupted (130); neither approach depends on that sweep.
