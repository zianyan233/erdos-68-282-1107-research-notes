# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""One ordinary guarded prefix; selected private powers, not all factors."""
from math import gcd,isqrt,prod
from verify import words,A
if not __debug__:raise RuntimeError("assertions required")
def lam(x):
    a=(pow(x,12,2197)-1)//13
    return (a-13*a*a*85)%169
def seq(b,d,m):
    B=[b%m];D=[1]
    for j in range(d):
        x=B[-1];r=A[(j+1)%8];u=pow(A[j%8],-1,m)
        B.append(x*(x+r)*u%m)
        D.append(D[-1]*(2*x+r)*u%m)
    return B,D
def find(i,s,after):
    for p in range(after+1,2000):
        if any(p%d==0 for d in range(2,isqrt(p)+1)) or lam(p)%13==0:continue
        for b in range(1,p):
            B,D=seq(b,i+8*s,p)
            if (B[i]+11)%p==0 or (B[-1]+B[i]+11)%p or (D[-1]+D[i])%p==0:continue
            if (B[i+8]+B[i]+11)%p==0 and s>1:continue
            if B[i]==B[-1] or 0 in B:continue
            if any((2*B[j]+A[(j+1)%8])%p==0 for j in range(i+1,i+8*s+1)):continue
            return p,b
    raise ValueError
def main():
    for s in (1,2,3):
        w=words(2*s+2)
        vals=[]
        for e in (4,11):
            u=(6,4)*s+(6,e)
            x=words(2)[u[:2]];y=words(2)[u[-2:]]
            vals.append(lam(11*(x+y+11)*pow(x+11,-2,2197))%13)
            assert w[u]%169==x
        assert len(set(vals))==2
        print('s',s,'two tags',vals)
    m=286*prod(A)**4
    b=27241900084549248349%m
    p=13
    marks=[]
    for i,s,target in [(4,1,5),(4,2,13),(4,3,97),(12,1,0)]:
        p,z=find(i,s,p)
        f=target*pow(lam(p),-1,169)%169 or 169
        for d in range(1,f):
            B,D=seq(z,i+8*s,p**(d+1))
            c=B[i]+B[-1]+11
            assert c%p**d==0
            z+=p**d*(-(c//p**d)*pow(D[i]+D[-1],-1,p)%p)
        q=p**(f+1)
        B,D=seq(z,i+8*s,q)
        if (B[i]+B[-1]+11)%q==0:z+=p**f
        b+=m*((z-b)*pow(m,-1,q)%q);m*=q
        marks.append((i,s,target,p,f))
    for i,s,target,p,f in marks:
        B,D=seq(b,40,p**(f+1))
        assert (B[i]+B[i+8*s]+11)%p**f==0 and (B[i]+B[i+8*s]+11)%p**(f+1)
        assert (B[i]+11)%p and lam(p)*f%169==target
        seen={}
        for j,v in enumerate(B):
            state=(j%8,v%p)
            if state in seen:
                assert seen[state]==i+1 and j-i-1==8*s
                break
            seen[state]=j
        else:raise ValueError
    print('marks (row,s,target,p,f):',marks,'seed bits',b.bit_length())
    m=286*prod(A)**4
    assert b>24
    for j in range(32):
        a,r=A[j%8],A[(j+1)%8]
        assert gcd(b,286)==1 and (b+r)%a==0 and gcd((b+r)//a,286)==1
        assert 0<r<2*a
        b=(b*(b+r)%m)//a;m//=a
    print('PASS: 32 ordinary rows and four exact marked contributions')
if __name__=='__main__':main()
