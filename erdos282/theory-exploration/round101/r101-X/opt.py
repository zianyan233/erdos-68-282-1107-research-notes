# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


"""Optional floating-point exploration of the all-RC branch; not part of proof."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"round100"/"r100-X"))
from search import *
D=B-T
def base():
    return [N,3*K-2*M,3*M-2*N,A-t,K-B,T-B,M-T,X-T-4*K+2*B,3*X-3*T-2*K+B,B-N]+[q-z for q,z in zip(I,U)]
def branch(i,s):
    p=[v+a,u+a,u+b][i];m=[M,N,N][i];r=m-t-U[i]
    return {'H':T-m-p+2*I[i],'L':T-m+I[i],'p':p-D,'d':I[i]-D}[s]
def go():
    for su,sv,sw in product('Hpd','HLp','HLp'):
        eq=base()+[branch(i,s) for i,s in enumerate((su,sv,sw))]+[T-L+A+U[i]+Ls[i] for i in range(3)]
        score,pt,du=simplex(eq,X,False)
        if score>.863:
            print(su,sv,sw,round(score,6),' '.join(n+'='+str(Q(x).limit_denominator(500)) for n,x in zip(lab,pt) if x>1e-8))
if __name__=='__main__':go()
