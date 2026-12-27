# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Work backwards with choices satisfying b'=b*d/g. Intersection must be empty."""
if not __debug__:raise RuntimeError
for p,H,low,mid,g in [(41,193,98,85,3),(71,67,50,13,1)]:
    def back(dest,a,z,c):
        return {(a*d-c*z)%p for d in range(p) if (a*d-c*z)*d*pow(c,-1,p)%p in dest}
    required={p-1}
    for k in range(p-1,1,-1):required=back(required,k,k+1,1)
    print('p',p,'required at 2',sorted(required))
    for a,z,c in [(mid,2,9*g*g),(low,mid,1),(H,low,g)]:
        required=back(required,a,z,c)
    for a in range(H-3,3,-3):
        if a%p==0:break
        required=back(required,a,a+3,1)
    assert not required,(H,required)
