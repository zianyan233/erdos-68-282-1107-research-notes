# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""One ordinary seed for each long mixed word, verified at finite precision."""
from check import D,H,P,Q,Y,fee,template,rowroots,forward,real


def odd(h,p):
    # Determine a compatible chain on the full word before lifting digits.
    S=set(range(1,p))
    L=[]
    for x,y in reversed(list(zip(h,h[1:]))):
        g=fee(x)
        T={}
        for b in range(1,p):
            if (2*b+g*y)%p==0:continue
            w=b*(b+g*y)%p
            if x%p==0:
                if w==0:T[b]=min(S)
            else:
                t=w*pow(x*g,-1,p)%p
                if t in S:T[b]=t
        assert T
        S=set(T);L.append(T)
    A=[min(S)]
    for T in reversed(L):A.append(T[A[-1]])
    m=p;c=A.pop()
    for x,y in reversed(list(zip(h,h[1:]))):
        g=fee(x)
        if not x%p:m*=p
        v=A.pop();k=p
        while k<m:
            a=min(k,m//k)
            r=(g*x*c-v*(v+g*y))//k
            v+=k*(r*pow(2*v+g*y,-1,a)%a)
            k*=a
        assert (v*(v+g*y)-g*x*c)%m==0
        c=v
    return c,m


def invert(h,c,m):
    if len(h)==1:return c,m
    x,y=h[-2:]
    z=x
    while not z%2:z//=2;m*=2
    for b in rowroots(x,y,c,2,m):
        t=invert(h[:-1],b,m)
        if t:return t
    return None


def build(bits,initial=0,trap=0):
    h=template(bits)[:-2]
    if trap:
        h=h[:-1]+[D,P,H,Q,H,P,D,Q]+[Y,Q]*trap
    else:h+= [P,H]
    if initial:
        h=[D,Q]+([Y,Q] if initial==2 else [])+h
    c=(D-P)%(2*D);m=2*D
    if trap:
        c,m=invert([D,P,H,Q,H,P,D],(D-Q)%(2*D),2*D)
    for bit in reversed(bits):
        c,m=invert(template(bit)[:-2],c,m)
    if initial:
        c,m=invert(([D,Q,D] if initial==1 else [D,Q,Y,Q,D]),c,m)
    b=c
    for v,k in [odd(h,P),odd(h,Q)]+([(0,9)] if initial else []):
        b+=m*((v-b)*pow(m,-1,k)%k)
        m*=k
    if b<=3*D:b+=m
    forward(h,b)
    if len(h)<=13:real(h,b)
    print('word',bits,'initial',initial,'trap loops',trap,'rows',
          len(h)-1,'seed bits',b.bit_length())


if __name__=='__main__':
    build('01')
    build('10')
    build('0110100110010110',initial=2)
    build('0010100010010000',initial=1,trap=24)
    build('',initial=2,trap=1)

