"""H^5 A u^3 split-power 窗：按证明构造，不穷举根或加数。"""
import math,hashlib
S=720
W=243000000
def crt(x,a,y,b):
    assert math.gcd(a,b)==1
    return (x+a*((y-x)*pow(a,-1,b)%b))%(a*b)
def ceil(a,b):
    return (a+b-1)//b
def shift(start,v,m):
    return start+(v-start)%m
def seal(*args):
    m=hashlib.sha256()
    for a in args:
        assert a>0
        m.update((format(a,'x')+';').encode('ascii'))
    return m.hexdigest()
def run(p,A,H,u,R):
    assert p>5 and p%3==1 and p%5!=1 and all(p%q for q in range(2,math.isqrt(p)+1))
    assert min(A,H,u,R)>0 and math.gcd(A*u*R,30)==math.gcd(u*R,p)==1
    assert (H<=A*u*u or 10**70*R**6*H<=A*u**3)
    assert H**25>=10**770*p**396*R**66*A**25*u**39
    d=1
    while H*d**11<A*u**2:d*=p
    assert 10**70*R**6*H*d**36<=A*u**3
    L=ceil(1300000000*R*H*d**11,A*u*u)
    m=S*R
    r=crt(980*H*d**6*pow(A*u*u,-1,S),S,u*pow(W,-1,R),R)
    l=shift(L,r,m)
    if l%p==0:l+=m
    assert 1300000000*R*H*d**11<=A*l*u*u<=1300010000*R*H*d**11
    q=d**5
    if d>1:
        phi=(q//p)*(p-1)
        a=next(x for x in range(2,p) if pow(x,(p-1)//3,p)!=1)
        omega=pow(a,phi//3,q)
        assert (omega*omega+omega+1)%q==0
        y=pow((1-omega)*u*pow(W*l,-1,q),pow(5,-1,phi),q)
    else:y=0
    h=shift(1000000*R*q,crt(1,m,y,q),m*q)
    assert h<=1001000*R*q
    t=u-W*l*h**5
    assert 99*u<=100*t and t%R==0
    T=u*u+u*t+t*t
    assert T%q==0
    k=H*d*h
    v,rem=divmod(A*l*T-3*980*k*q,2160*q)
    assert rem==0 and 2*k<=5*v and 2*v<=k
    x=4*v*v+2*k*v-k*k
    y=9*k*k+6*k*v-4*v*v
    z=4*k*k-4*k*v-4*v*v
    assert 5*x**3+y**3+4*z**3==k**5*(980*k+720*v)
    n=H**5*A*u**3
    parts=[5*30**6*x**3,30**6*y**3,4*30**6*z**3,H**5*A*t**3]
    assert A==R and min(parts)>0 and sum(parts)==n
    assert (A*u**3)**3>H**5  # 超过旧的固定幂边界
    return (A,p,u.bit_length(),H.bit_length(),n.bit_length(),d.bit_length(),seal(n,*parts))
if __name__=='__main__':
    print('# A p bits(u) bits(H) bits(n) bits(d) sha256(n;F1;F2;F3;F4; lowercase hex)')
    with open('cubic-1e9.log') as fp:misses=list(map(int,fp.readlines()[1].split()[1:]))
    for i,A in enumerate(m for m in misses if math.gcd(m,30)==1):
        p=next(p for p in (7,13,19) if A%p)
        q=10**(330+i)+1
        u=q**5
        while math.gcd(u,30*A*p)>1:u+=2
        H=q**8+6
        while math.gcd(H,A*u)>1:H+=1
        print(*run(p,A,H,u,A))
