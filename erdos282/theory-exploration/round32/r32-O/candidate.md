SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R32-O | Can the nontrivial residue witnesses have bounded p-parts of periods?

[R31](../../round31/r31-O/report.md) needs arbitrarily many primes; that does not itself imply deep p-parts in their periods. At a clean cut compare $C_i(pt)$ and $C_i(t)$ with p the bad prime. For a good prime $q\not\equiv1\bmod p^h$, promotion through residue powers adds at most $h-1$ to the p-order of the base period (derivative order divides q-1, later lifts add only q). Thus bounded p-parts would force exact dilation invariance for sufficiently divisible t, after accounting also for finitely many nonprivate critical factors. Distinguish a cutoff per cut from a uniform one. Start on word 3 with h=1. [Angular pair test](dilate.py) checks the binary reduction including the reflected first slope. Determine whether a nonperiodic itinerary can support these identities; do not infer bounded p-order from finite samples.
