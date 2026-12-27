# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Direct rational replay of the extremizers, plus broad reconstruction cross check."""
from fractions import Fraction as F
from math import gcd,isqrt
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
import runpy
if not __debug__:raise RuntimeError()
def test(w):
    n=32*w**22+16*w**12+8*w**10+2*w**2
    H=1+4*w**10
    m,rem=divmod(w*(n*n+16*w**10),2*w*w*H)
    assert rem==0
    N,rem=divmod(n*m,4*w**5)
    assert rem==0
    t=sum(F(1,i*i) for i in (n,m,N))
    q=t.denominator
    assert q//gcd(q,n*m)==w and t==F(1+w*w*H,w*n*m)
    assert (w*n*m)//q==(2 if w%2 else 1)
    assert n*(t*(n*n+16*w**10)-1)==2
    for i in (n,m,N):
        assert isqrt((t.denominator-1)//t.numerator)+1==i
        t-=F(1,i*i)
    assert t==0
    return (n,m,N)
for w in [*range(1,1001),10**28+1,2**200,3**300]:test(w)
print('extreme replay 1003')
f=Path(__file__).resolve().parent.parent/'r57-X'/'rebuild.py'
enum=runpy.run_path(str(f))['enum']
for w in (1,2,3,4):
    with redirect_stdout(StringIO()):rows=enum(w)
    assert rows[-1][:3]==test(w)
    assert len([r for r in rows if r[0]==rows[-1][0]])==1
    for n,m,N,a,q,X,r,s,Y in rows:
        E=X*X+(w*w*s//r)**2
        assert w*X*gcd(X,Y)%s==0 and (w*w*(E//Y)+Y)%X==0
        assert E//Y<=X+w**6*X**3 and n<=X*(1+w**6*X*X)**2+w**4*X**3
        assert X<=2*w*w or n<144*w**4
    print(w,len(rows),rows[-1][:3])
