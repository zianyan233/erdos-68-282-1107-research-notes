from math import factorial as fac
from fractions import Fraction as F

def traj(n,x,N):
    v=x; a=fac(n); u=0; out=[]
    for i in range(n,N+1):
        q,r=divmod(v,a-1)
        u+=q
        v+=i*r
        a*=i+1
        out.append((u,v))
    return out

def lift(n,N,lim):
    T=[traj(n,x,N) for x in range(-lim,lim+1)]
    for i in range(n,N+1):
        a=fac(i+1)
        z=[t[i-n] for t in T]
        for (u,v),(w,f) in zip(z,z[1:]):
            assert w>=u and (w-u)*a+f-v>=a//fac(n)
        for step in [1,2,3,4,7,15,86,99,103,391,1001,5432]:
            if step>lim:continue
            ds=set(w-u-z[lim+step][0] for (u,v),(w,f) in zip(z,z[step:]))
            assert ds<={0,1,2}
        ds=set(-u-w for (u,v),(w,f) in zip(z,reversed(z)))
        assert ds<={0,1,2}
    print(n,N,lim,'ok')
if __name__=='__main__':
    for n in [3,4,5,6,7,8,9]:
        lift(n,n+6,12000)
