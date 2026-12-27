# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Count permissive predecessor words by the exact preceding-root threshold."""
from math import log
if not __debug__:raise RuntimeError()
N=200000
S=[0]*(N+1)
j=3;maxload=0
for n in range(4,N+1):
    # Can n follow j? Need 1/n^2 < 1/(j-1)^2-1/j^2.
    while j+1<n and (2*j+1)*n*n>j*j*(j+1)**2:j+=1
    if j>=4:assert (2*j-1)*n*n>(j-1)**2*j*j
    w=S[j]+(n in (4,5))
    S[n]=S[n-1]+w
    maxload=max(maxload,w*(log(n)+2)/(n*n))
    if n in (4,5,10,100,720,1000,10000,N):print(n,j,w,round(w*log(n)/n**2,6))
print('finite max normalized load',round(maxload,6))
