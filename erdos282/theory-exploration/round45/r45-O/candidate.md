SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R45-O | active, not reviewed

The [R44 directional obstruction](../../round44/r44-O/report.md) pays nearly all the oriented intervals separately as demands, not necessarily with distinct rises. The [first packing test](packing.py) computes the maximum disjoint subfamily by right-endpoint selection. At X=8000, D=41 it retained 40663 out of 45936 assigned intervals. These are stress parameters, not a numerical assessment of the asymptotic log exponent. The third-hit diagnostic counts only interior hits, not neighbors just outside.

Seek an upper estimate for clusters of three or more shifted numbers with prime factors in $[X,1.1X]$ up to height $2X^2$. The three-prime CRT period exceeds the interval by a factor of order X; R43 truncation by itself cannot be used here. Alternatively target only triples whose shorter part ruins an interval packing. A lower bound on the packing of order $\gg k^2 D^\eta$ with fixed $\eta>0$ must also survive deletion of the sieve-exception fraction (use the explicit power margin in R44). Do not assume every rise meets only one interval: disjointness charges crossed integer levels, not jumps.
