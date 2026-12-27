# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from fractions import Fraction as F
from math import lcm

def b(n): return F(1,n*n)
for N in (4,8,16,32):
    d = b(N-1)-b(N)
    roots = [n for n in range(4, 4*N) if b(n-1)>d]
    # This checks the entire core in the first two cases.
    q = N*N//2 * lcm(*(i*i for i in range(1,4*N,2)))
    offsets = {(q*b(n)) % 1 for n in roots}
    if N<=8:
        assert b(4*N-1)<=d and offsets=={0,F(1,2)}
        assert [n for n in roots if q%(n*n)] == [N]
    else:
        assert b(2*N-1)>d and F(1,8) in offsets and F(5,8) not in offsets
    print(N, roots[-1], list(map(str,sorted(offsets))))

