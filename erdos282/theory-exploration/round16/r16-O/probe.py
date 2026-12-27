# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
import sys
from pathlib import Path
if not __debug__:raise RuntimeError("assertions required")
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"round15/r15-O"))
from verify import words
from itertools import product
def test(l,pw,digits):
 w={tuple(int(i in (9,11)) for i in u):x for u,x in words(l).items()}
 def strip(a):
    h=0
    while a%13==0:a//=13;h+=1
    return a,h
 def good(x,t,y):
    u,h=strip(x+t+11);v,k=strip(x+y+11)
    m=13**max(0,min(digits,l-max(h,k)))
    return pow(u,pw,m)==pow(v,pw,m)
 E=set()
 for u in product((0,1),repeat=l+2):
    x=w[u[:l]];t=w[u[2:]]
    for v,y in w.items():
        if good(x,t,y):E.add(((u[:-2],v[:-2]),(u[2:],v[2:])))
 nums=[]
 while True:
    nums.append(len(E));a={x for x,y in E};b={y for x,y in E}
    h={(x,y) for x,y in E if x in b and y in a}
    if len(h)==len(E):break
    E=h
 if digits==5:
    assert nums==[1460,290,256]
    assert E=={((u[:6],u[2:6]),(u[2:],u[4:])) for u in product((0,1),repeat=8)}
 else:
    assert nums==[1786,352,302,298]
    assert any(x[2:4]!=y[:2] for x,y in a)
 print("projected digits",digits,"pruned edges",nums,"mismatches",sum(x[2:4]!=y[:2] for x,y in a))
if __name__=="__main__":
 for m in (4,5):test(6,12,m)
 print("PASS: lag-one alignment with five digits; four-digit relaxation not decisive")
