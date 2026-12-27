"""以中心 x 为变量，枚举 (x+1/2)^s−(x−1/2)^s 的三项混阶有理解。
只筛小有理节点；另作齐次超平面列的有限域测试。"""
import sys,itertools,math
from fractions import Fraction as Q
from math import comb,isqrt,gcd
def nodes(N):
    yield Q(0)
    for a in range(1,N+1):
        for b in range(1,a+1):
            if gcd(a,b)!=1:continue
            yield Q(a,b);yield -Q(a,b)
            if a!=b:yield Q(b,a);yield -Q(b,a)
def col(t,d,n):
    return tuple(comb(d,i)*t**(d-i) if i<=d else 0 for i in range(n))
def vals(n,h=Q(1,2)):
    return tuple(2*comb(n,i)*h**(n-i) if (n-i)%2 else Q(0) for i in range(n))
def sub(z,p,c):return [x-y*c for x,y in zip(z,p)]
def check(e,R):
    n=e[0]+1
    z=vals(n); v=list(nodes(R))
    if e[0]>e[1]:
        for x in v:
            c=z[-1]
            y=sub(z,col(x,e[0],n),c)
            if e[1]==e[2]:
                d=e[1]
                if any(y[d+1:]):continue
                G=[y[d-i]/comb(d,i) for i in range(d+1)]
                D=G[0]*G[2]-G[1]**2
                if not D:continue
                a=(G[0]*G[3]-G[1]*G[2])/D
                b=(G[1]*G[3]-G[2]**2)/D
                if any(G[i+2]-a*G[i+1]+b*G[i] for i in range(d-1)):continue
                h=a*a-4*b
                if h<=0:continue
                u=Q(isqrt(h.numerator),isqrt(h.denominator))
                if u*u!=h:continue
                Y,Z=(a+u)/2,(a-u)/2
                w=(G[1]-Z*G[0])/u
                print(e,x,Y,Z,'wt',c,w,G[0]-w,flush=True)
            else:
                d=e[1];j=e[2]
                if any(y[d+1:]) or not y[d]:continue
                for Y in v:
                    t=sub(y,col(Y,d,n),y[d])
                    if any(t[j+1:]) or not t[j]:continue
                    Z=t[j-1]/(j*t[j])
                    if any(sub(t,col(Z,j,n),t[j])):continue
                    print(e,x,Y,Z,'wt',c,y[d],t[j],flush=True)
    else:
        d=e[0];j=e[2]
        for x,Y in itertools.combinations(v,2):
            if j==d:
                # 末根三阶矩递推
                G=[z[d-i]/comb(d,i) for i in range(d+1)]
                b=G[2]-(x+Y)*G[1]+x*Y*G[0]
                if not b:continue
                Z=(G[3]-(x+Y)*G[2]+x*Y*G[1])/b
                if Z in (x,Y):continue
                w=b/((Z-x)*(Z-Y))
                c=(G[1]-Y*G[0]-(Z-Y)*w)/(x-Y)
                u=G[0]-w-c
                if any(sub(sub(sub(z,col(x,d,n),c),col(Y,d,n),u),col(Z,j,n),w)):continue
                print(e,x,Y,Z,'wt',c,u,w,flush=True)
            elif j==d-2:
                c=(z[d-1]/d-Y*z[d])/(x-Y)
                u=z[d]-c
                t=sub(sub(z,col(x,d,n),c),col(Y,d,n),u)
                if not t[j]:continue
                Z=t[j-1]/(j*t[j])
                if any(sub(t,col(Z,j,n),t[j])):continue
                print(e,x,Y,Z,'wt',c,u,t[j],flush=True)
            elif j==d-1:
                # 残差等比条件
                W=col(x,d,n);V=col(Y,d,n)
                t=sub(z,V,z[d])
                g=sub(W,V,Q(1))
                a,b,c=[t[j-h]/comb(j,h) for h in range(3)]
                A,B,C=[g[j-h]/comb(j,h) for h in range(3)]
                l=A*C-B*B;m=2*b*B-A*c-a*C;r=a*c-b*b
                D=m*m-4*l*r
                if D<0 or not l:continue
                s=Q(isqrt(D.numerator),isqrt(D.denominator))
                if s*s!=D:continue
                for P in {(-m+s)/(2*l),(-m-s)/(2*l)}:
                    t0=sub(t,g,P)
                    if not t0[j]:continue
                    Z=t0[j-1]/(j*t0[j])
                    if any(sub(t0,col(Z,j,n),t0[j])):continue
                    print(e,x,Y,Z,'wt',P,z[d]-P,t0[j],flush=True)
if __name__=='__main__':
    R=int(sys.argv[1])
    for e in sys.argv[2:]:
        print('scan',e,flush=True)
        check(tuple(map(int,e)),R)
