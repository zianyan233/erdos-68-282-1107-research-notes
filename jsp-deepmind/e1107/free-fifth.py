"""AI 原四项的整数构造/复核；只有正整数幂、整除、同余，无浮点或外部包。
python3 -B free-fifth.py   或   python3 -B free-fifth.py H m
H,m 允许 0x 十六进制。输出的幂/底数证书不要求分解巨大 m 或 H。
"""
import sys, math, hashlib, json
if not __debug__:
    raise SystemExit("禁止 -O")
def support(a):
    assert a>0
    p=2
    while p*p<=a:
        if a%p==0:
            yield p
            while a%p==0:
                a//=p
        p=3 if p==2 else p+2
    if a>1: yield a

def outside(A,B):
    while (r:=math.gcd(A,B))>1:
        A//=r
    return A

def cr(x):
    assert x>=1
    hi=1<<((x.bit_length()+2)//3)
    while True:
        z=(2*hi+x//(hi*hi))//3
        if z>=hi:
            assert hi**3<=x<(hi+1)**3
            return hi
        hi=z

def construct(H,m):
    assert H>0 and m>0
    mo=outside(m,2)
    j=1
    while True:
        b=3*j+1
        F=81*j**6+243*j**5+315*j**4+225*j**3+93*j**2+21*j+2
        if (not H%2 or m%2 or (m-F*H)%8==0) and math.gcd(b*(b+1),mo)==1:break
        j+=2
    S=6*b*(b+1)*j*(j+1)*(2*j+1)
    g=math.prod(p for p in support(S) if (2*m)%p)
    w=g**6
    p=next(support(b+1))
    B=w*S
    assert p>=5 and B%p==0 and m%p
    T=(10*(j+1))**40
    if not (H*T<=m and T**24*m**3<=H**5):
        raise ValueError("所选 j 的理论区间不符，不能据此否定表示")
    D=1
    while H*T*(D*p)**6<=m:D*=p
    k=H*D
    # l = floor((sqrt(5)-1)*j*k/4)
    l=(math.isqrt(5*(j*k)**2)-j*k)//4
    M=B*D**5
    U=m-w*D**5*(F*k+S*(l+1))
    assert 0<2*U and 2*U>=m and U%p
    A=U%B or B
    Q=outside(A,B) # 用完整互素部分，不必开根号分解
    assert 1<=Q<=A<=B and math.gcd(M,Q)==1
    z=1
    mod=B
    while mod<M:
        y=(U-A*z**3)//mod
        z+=mod*(y*pow(3*A*z*z,-1,p)%p)
        mod*=p
    assert mod==M and (A*z**3-U)%M==0
    if Q>1:z+=M*(-z*pow(M,-1,Q)%Q)
    C=cr(U//A)
    t=C-(C-z)%(M*Q)
    assert 0<t and t%Q==0 and A*t**3<=U<A*(t+M*Q)**3 and (U-A*t**3)%M==0
    v=l+1+(U-A*t**3)//M
    assert 1<=v-l and 10*(v-l)<=k
    x=4*v*v+2*j*k*v-j*j*k*k
    y=(2*j+1)**2*k*k+2*(2*j+1)*k*v-4*v*v
    z=(j+1)**2*k*k-2*(j+1)*k*v-4*v*v
    assert min(x,y,z)>0 and z%2==0
    return (H,m,j,g,A,t,x,y,z)

def verify(cert):
    H,m,j,g,A,t,x,y,z=cert
    b=3*j+1
    assert min(cert)>0
    roots=(g*g*x,g*g*y,g*g*z,t)
    coeff=(b+1,1,b,A)
    # 若 c 的每个素因子都被根吸收，c·r³ 即 Full；
    # 第四项另许 p|H，及 c 的完整 2-部分（指数 ≥3）。
    for r,c in zip(roots[:3],coeff[:3]):
        assert outside(c,r)==1
    leftover=outside(A,H*t)
    assert leftover==1 or leftover%8==0 and outside(leftover,2)==1
    parts=(coeff[0]*roots[0]**3,roots[1]**3,coeff[2]*roots[2]**3,H**5*A*t**3)
    n=H**5*m
    assert min(parts)>0 and sum(parts)==n
    return {'Nbits':n.bit_length(),'j':j,'bits':[x.bit_length() for x in parts],
        'sha256_of_hex': hashlib.sha256(('|'.join(map(hex,parts))).encode()).hexdigest()}

def tests():
    # 全部 H,m 的模 8 组合；m 特意带小素数的低次，另一个例子用 H 为单个非光滑大因子。
    for i in range(8):
        for j in range(8):
            yield 2**24576+i, 3*5*7*11*13*17*(2**32768+j)
    yield 2**19937-1, (2**25000+11)*2*3*5*7*13

if __name__=='__main__':
    if len(sys.argv)==3:
        c=construct(*[int(v,0) for v in sys.argv[1:]])
        print(json.dumps(dict(zip("H m j g A t x y z".split(),map(hex,c)))))
        print(verify(c))
    else:
        for i,(H,m) in enumerate(tests()):
            c=construct(H,m)
            print(i,H%8,m%8,verify(c),flush=True)
