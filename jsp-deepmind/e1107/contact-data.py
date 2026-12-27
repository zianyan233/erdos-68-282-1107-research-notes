"""为六次常和未命中的十个 m 提供 ContactRows 的整数输入。
每个证书均由 Lean 核验；本程序不参与核计算。"""
from fractions import Fraction as Q
from math import gcd,prod,lcm
import runpy,sys
lib=runpy.run_path('tiny-rows.py')
facts=lib['facts']; vp=lib['lib']['vp']
picks=[(5,35937,35152),(12,2401,2197),(14,84375,83521),(20,2413071,2248091),
       (21,390625,389344),(23,648,625),(53,6912,6859),(69,21484952,21434375),
       (95,279936,279841),(231,52577024,48828125)]
def crt(z,m,t,n):return z+m*((t-z)*pow(m,-1,n)%n)
def setup(m,r,s):
    d=(r-s)//m
    assert m*d==r-s and gcd(m*r,d)==1 and all(h>=3 for n in [r,s] for h in facts(n).values())
    k=Q(r,s)
    x=0;D=1;data=[]
    for p,j in facts(d).items():
        if j==1:X=next(i for i in range(p) if (i*i+1)%p==0 and (93-24*i)%p)
        else:X=2 if p in [11,13,223] else 1
        x=crt(x,D,X,p**max(j,2));D*=p**max(j,2)
    assert gcd(x,D)==1
    b0=(-x*x-x)%D
    aim=Q(1,4)+(k-1)/2
    P=prod(p for p,j in facts(d).items() if j==1)
    D1=D//P
    for i in range(1,100000):
        if gcd(i,D)>1:continue
        u=(b0*i)%D1
        for j in [round((aim*i-u)/D1)]:
            b=Q(u+D1*j,i)
            if m in [5,12,14]:b={5:Q(206,789),12:Q(89,299),14:Q(265,1041)}[m]
            if abs(b-aim)>=min((k-1)/4,Q(1,400)):continue
            a=1-5*k+6*b;q=(b+1)*(b-k)
            e=(b-k)*((k+1)*b-k*(k-1))
            f=(k+1)*b**3-3*k**2*b*b+3*k*k*(k-1)*b-k*k*(k-1)**2
            L=3*(e-q*q/a);G=f-q**3/a**2
            if not (a<0 and -a/2+q>0 and L<0 and G<0 and G>L/2):continue
            r0=x*x+x+b.numerator*pow(b.denominator,-1,D)
            assert not r0%D1
            x=(x-D1*((r0//D1)*pow(2*x+1,-1,P)%P))%D
            assert not ((x*x+x)*b.denominator+b.numerator)%D
            return d,D,x,k,b,a,q,-m*k*L,-m*k*G,m*k/a**2
    raise ValueError(m)
def v(r,p):
    return vp(r.numerator,p)-vp(r.denominator,p)
def split(w,primes):
    x=y=z=1
    assert w>0 and w.denominator==1,w
    n=int(w)
    for p in primes:
        if n%p==0:
            h=vp(n,p)
            assert h>=3,(p,n)
            n//=p**h
            if h%3==1:y*=p;h-=4
            elif h%3==2:z*=p;h-=5
            x*=p**(h//3)
    if n>1:
        # 原权已全分解；剩余来自二次根的公因数，直接核对为整立方。
        a,b=0,2**((n.bit_length()+2)//3)
        while b-a>1:
            k=(a+b)//2
            if k**3<=n:a=k
            else:b=k
        assert a**3==n,n
        x*=a
    assert x**3*y**4*z**5==w
    return x,y,z
def generate(m,r,s):
    d,D,x,k,b,a,q,F0,G0,C=setup(m,r,s)
    B=k*(b+1-k)
    primes=set()
    for n in [r,s,d,m,b.denominator,a.numerator,a.denominator,q.denominator,
              C.denominator,F0.denominator,G0.denominator,
              gcd(F0.numerator,G0.numerator)]:
        t=abs(n)
        for p in primes:
            while not t%p:t//=p
        primes.update(facts(t))
    N=1
    for p in primes:
        if not d%p:continue
        for h in range(100):
            if min(h+v(k,p),2*h+v(b,p),2*h+v(B,p))<0:continue
            if min(v(a,p)+h,v(q,p)+2*h)+v(C,p)//3<1:continue
            if min(v(F0,p)+5*h,v(G0,p)+6*h)<0:continue
            if v(G0,p)+6*h and v(F0,p)+5*h:
                if v(F0,p)+5*h<3 or v(F0,p)+5*h>=v(G0,p)+6*h:continue
            N*=p**h;break
        else:raise ArithmeticError(p)
    U=pow(N*x,-1,D)
    assert gcd(N,D)==1
    R=G0*N**6
    assert R.denominator==1
    V=int(R)*D
    F=F0*N**5+R*U
    G=R*V
    assert F.denominator==G.denominator==1
    F=int(F);G=int(G)
    assert F>0 and G>0 and not V**2%G
    # T = N(UH+Vt); S=-U H-Vt; W=F H+G t
    def coeff(c0,c1,c2,w):
        vals=[c0+c1*N*U+c2*N*N*U*U,c1*N*V+2*c2*N*N*U*V,c2*N*N*V*V]
        d1=lcm(*(z.denominator for z in vals))
        a1=gcd(*(int(z*d1) for z in vals))*(1 if w>0 else -1)
        mul=Q(a1,d1)
        return tuple(int(z/mul) for z in vals)+split(w*mul**3,primes)
    rows=[coeff(1,1,b,Q(r,d)),coeff(1,k,B,-Q(s,d)),coeff(0,a,q,C)]
    # 在 T/H=−2 周围取宽 1 的线性窗
    T0=F0*N**5-2*G0*N**5
    J=int(T0)
    assert J>0 and V*F>G*U+V*(J+1)
    for t in range(7):
        assert sum((A+B*t+C*t*t)**3*i**3*j**4*l**5 for A,B,C,i,j,l in rows)-(U+V*t)**5*(F+G*t)==m
    for A,B,C1,*_ in rows:
        l=J-F
        assert min(A*G*G+B*G*l+C1*l*l,A*G*G+B*G*(l+1)+C1*(l+1)**2,
                   2*A*G*G+B*G*(2*l+1)+2*C1*l*(l+1))>0
    print(m,'a,b weights',r,s,'pole',d,'b',b,'N',N,'Gdigits',len(str(G)),
          'cutoff bits',(27*G**7*(J+1)**2).bit_length(),flush=True)
    return [m,J,F,G,U,V],rows,split(gcd(F,G),primes)
def emit(out):
    row=runpy.run_path('tiny-lean.py')['row']
    with open('ContactTen.lean','w') as f:
        print('import ContactRows\nimport Finite\nnamespace Erdos1107.Flex.Contact\nopen Nat Filter\nset_option maxRecDepth 4096\nset_option maxHeartbeats 6000000',file=f)
        print('def data : List Data := [',file=f)
        for head,rows,tail in out:
            print('  ⟨'+',\n    '.join(map(str,head))+',\n    '+',\n    '.join(map(row,rows))+',\n    '+
                  ','.join(map(str,tail))+'⟩'+(',' if head[0]!=out[-1][0][0] else ']'),file=f)
        print('def more : List ℕ :=', [h[0] for h,_,_ in out],file=f)
        print('theorem accept : data.all Data.ok := by decide +kernel',file=f)
        print('theorem additional {m : ℕ} (hm : m ∈ more) : ∀ᶠ H in atTop, PositiveFour (m*H^6) := by',file=f)
        print('  have e : data.map Data.m=more := by decide +kernel\n  rw [←e] at hm',file=f)
        print('  obtain ⟨d,h,rfl⟩ := List.mem_map.mp hm\n  exact (eventually_ge_atTop (cutoff d.J d.G)).mono (fun _ hb => d.lift (List.all_eq_true.mp accept d h) hb)',file=f)
        print('#print axioms accept\n#print axioms additional\nend Erdos1107.Flex.Contact',file=f)
if __name__=='__main__':emit([generate(*p) for p in picks])
