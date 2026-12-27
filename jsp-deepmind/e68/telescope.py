"""O：真尾有理包围、逐项非负证书、固定 n 的振荡相位。"""
from math import factorial as fac, comb, isqrt, pi, exp, sqrt, cos
from decimal import Decimal as Dec, localcontext

def wave(n,h):
    # 以整数 / B 逐项向下逼近 D_h；每项误差 <=1/B。停在绝对项小且后续几何比 <1/2。
    B=1<<(5*isqrt(h)+240)
    a=fac(n); c=1; t=0
    for j in range(h+1):
        v=c*B//(a-1)
        t+=(-1 if j%2 else 1)*v
        if v==0 and 2*(h-j)<=(j+1)*(n+j+1):
            break
        a*=n+j+1
        c=c*(h-j)//(j+1)
    # 尾(含首个绝对项<1/B) <2/B
    tol=j+4
    assert abs(t)>tol and abs(t)>tol*(1<<100)
    with localcontext() as ctx:
        ctx.prec=32
        r=Dec(h)**(Dec(1)/3)
        norm=Dec(t)/B*Dec(str(pi))*Dec(3).sqrt()*r**(2*n+1)/((3*r/2).exp())
    main=cos(1.5*sqrt(3)*float(r)-(2*n+1)*pi/3)
    return float(norm),main,j

def difference(v):
    a=list(v); out=[]
    while a:
        out.append(a[0])
        a=[y-x for x,y in zip(a,a[1:])]
    return out

def nodes(m,ell):
    # 精确包含 M S 和 Y(M)，以及 a_n
    low=0; high=0; elow=0; ehigh=0
    a=1; B=1<<(m.bit_length()+100)
    p=[0,0]
    for j in range(2,4*ell+120):
        a*=j
        g=a-1
        q,r=divmod(m,g)
        p.append(q)
        low+=B*m//g
        high+=B*m//g+1
        elow+=B*r//(a*g)
        ehigh+=B*r//(a*g)+1
        if a>B*m and j>=ell+20:
            high+=4;ehigh+=4
            break
    else:raise AssertionError('insufficient precision')
    u=low//B
    assert u==high//B and p[-1]==0
    return u,low-u*B,high-u*B,low-u*B-ehigh,high-u*B-elow,B,p

def eval_newton(b,n):
    return sum(v*comb(n,j) for j,v in enumerate(b))

def certificate(m,u,p,N):
    # Q 以 0,…,N 的整数值决定；P 由二项式基系数现算。
    vals=[0,u]
    for n in range(2,N+1):vals.append(n*vals[-1]-m-p[n])
    b=difference(vals)
    assert b[0]==0 and b[1]==u
    c=[m]+[b[j]-j*b[j-1] for j in range(1,N+1)]+[-(N+1)*b[N]]
    assert c[:-1]==difference([m,m+u]+[-x for x in p[2:N+1]])
    if c[-1]<=0:return False
    # 任意整数 n>=N+1 由 P 在 N+1 的非负各阶前差保证，非只检查有限 n。
    t=N+1
    # 直接重建若干值，另由平移矩阵算各阶前差
    for n in [2,N,t,t+1]:
        v=m+eval_newton(b,n)-n*eval_newton(b,n-1)
        assert v==eval_newton(c,n)
    for k in range(N+2):
        if sum(c[j]*comb(t,j-k) for j in range(k,N+2))<0:return False
    return True

def test(ell):
    t=fac(ell)
    for k in range(1,ell):
        m=k*t
        u,l,h,d,e,B,p=nodes(m,ell)
        if d*8>B and h<B:break
    else:raise AssertionError('no point')
    lowdeg=1
    # Δ^h a > 3 (h+n)! 是该 h 对任何更低次数的无条件排除
    for n in [2,3]:
        for order in range(ell+8,1,-1):
            r=sum((-1)**j*comb(order,j)*p[n+j] for j in range(order+1))
            if abs(r)>3*fac(order+n):
                lowdeg=max(lowdeg,order-1);break
    for N in range(max(lowdeg,ell-15),ell+16):
        if certificate(m,u,p,N):
            assert (h-l)*2**60<B and (e-d)*2**60<B
            print('L',ell,'k',k,'MS.frac',round(l/B,5),'delta',round(d/B,5),'degree',lowdeg,N,flush=True)
            return
    raise AssertionError('increase range')

if __name__=='__main__':
    for ell in [12,24,48,72,100,150,200,300,450]:
        test(ell)
    for h in [100,1000,4096,10000,32768,100000,262144,1000000,2000000]:
        vals=[wave(n,h) for n in [2,3]]
        print('h',h,'(norm,main,last.term)',[(round(x,6),round(y,6),j) for x,y,j in vals],flush=True)
