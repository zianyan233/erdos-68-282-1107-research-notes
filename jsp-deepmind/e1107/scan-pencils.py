"""枚举 3U^3+V1^3+V2^3+V3^3 中高次项消失的正二次根。"""
import sys
from math import gcd
def scan(k):
    for a in range(1,k+1):
        for b in range(a,k-a+1):
            c=-a-b
            S=a*a+b*b+c*c
            T=a**3+b**3+c**3
            if T%6: continue
            for u in range(1,S):
                y=T//6-a*u-c*(S-u)
                if y%(b-c):continue
                v=y//(b-c)
                w=S-u-v
                if min(v,w)<=0:continue
                X=u*u+v*v+w*w-a*a*u-b*b*v-c*c*w
                if X%S or X<=0:continue
                B=X//S
                x,y,z=u-B,v-B,w-B
                if min(x,y,z)<=0:continue
                A=3*(a*x*x+b*y*y+c*z*z)
                N=3*B**3+x**3+y**3+z**3
                if not A:continue
                assert all(3*(t*t+B)**3+(-t*t+a*t+x)**3+(-t*t+b*t+y)**3+(-t*t+c*t+z)**3==N+A*t for t in range(-3,4))
                yield a,b,c,B,x,y,z,A,N
if __name__=='__main__':
    L=list(scan(int(sys.argv[1])))
    print(len(L))
    for t in sorted(L,key=lambda v:abs(v[7]))[:15]:print(t,'gcd',gcd(*t[7:]))
