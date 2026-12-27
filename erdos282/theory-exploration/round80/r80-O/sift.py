# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Substitute the exact R73 identities at each surviving residue class."""
from verify import series,gcd,lru_cache

@lru_cache(None)
def local(h,peak,M,z,m):
    s=h*h+h+1; f=9*h
    n=16 if m==8 else m
    table={(1,1):{3,7},(5,1):{1,5},(5,2):{3,7},(3,1):{2,6},
           (7,1):{0,4},(7,2):{2,6}}
    for p in range(n):
        if gcd(p,n)>1: continue
        q0=M*pow(p,-1,m)%m
        e=z*pow(q0,-1,m)%m
        for B in range(n):
            A=B+3*s; b=A*p-B; C=B+3
            if (f*p-e*C-3*B)%m: continue
            if not any((3*B*q-b*p-C)%n==0 for q in range(q0,n,m)): continue
            if peak:
                if m==8 and B%8 not in table.get((s%8,(s+1)%3),()): continue
                if not any(((A-1)*l*l-A*l-b)%n==0
                           for l in range(n) if m!=8 or l%2): continue
            return True
    return False

def allowed(h,pairs,peak):
    return {(M,z) for M,z in pairs if M%3==1 and
            all(local(h,peak,M%m,z%m,m) for m in (8,5,7))}

if __name__=='__main__':
    # h^2+h+1 > 3 c |h| precisely past these first cutoffs (|h|>=5).
    for sign,c,expected in ((-1,4,13),(1,14,41)):
        first=next(n for n in range(5,100) if n*n+sign*n+1>3*c*n)
        assert first==expected
        print("first signed h",sign*first, "drop",3*(first*first+sign*first+1))
    rows=[
      (-1,(7,10,13,16,19),range(13,22),[-13,-17,-19],[]),
      (-1,(10,13,16,19),range(22,31),[-23,-27,-29,-30],[-23,-29,-30]),
      (1,(17,20,23,26),range(41,50),[41,42,45,49],[42])]
    for sign,ds,ns,ordinary,peak in rows:
        pairs=series(sign,ds,False)
        assert all(3*(ds[0]-3)*n < n*n+sign*n+1 <= 3*ds[0]*n for n in ns)
        for pk,ref in enumerate((ordinary,peak)):
            found=[sign*n for n in ns if allowed(sign*n,pairs,pk)]
            assert found==ref
            print("gaps",ds,"peak" if pk else "ordinary",found)
    # The last rejection of h=-23 is by quadratic reciprocity in the report.
    assert (-23)**2-23+1==3*13**2
    assert 3*((-29)**2-29+1)==2439
    assert 3*(42**2+42+1)==5421
    print("analytic -23 rejection; peak bounds 2439 and 5421")
