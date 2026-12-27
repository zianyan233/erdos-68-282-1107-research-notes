SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R32-X | Drop the norm condition on the exceptional branch

[R28 §1](../../round28/r28-X/report.md) bounds the size of a divisor. Instead list its divisors for fixed rational gap h, subpower offset c and small neighboring numerators. For c positive and different from h, a choice of L reconstructs m and n uniquely. Exact halving transfers the problem to the next gap h/2; consecutive halvings and the collision are already excluded on the subpower suffix. Investigate a uniform count over *all* equal-class edges, not only the near-square branch omitted by [R31](../../round31/r31-X/report.md). Audit the quantifiers: an eventual exclusion per orbit is not a uniform cutoff over seeds. [First inversion](fibres.py).
