# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Screen normalized post-anomaly power slots in the exact limiting inequalities.
The previous prime has log mass 1. The next non-three budget is at most 1;
the following choice has log mass 4. For a final power v^e of mass U from it,
all earlier non-three mass is at most U/e. Also L_v>=2 from the prime.
These are necessary inequalities, not actual choices."""
from fractions import Fraction as F
if not __debug__:raise RuntimeError
for e in range(1,13):
    # earlier mass includes old prime and its history (~2), excluding
    # the anomalous three-part; discarding the anomalous cofactor is safe
    lo=max(F(6*e,e+1),F(4*e,e+1))
    print(e,'minimum mass',lo,'feasible',lo<=4)
    if e>2:assert lo>4
