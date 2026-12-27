"""生成供 Lean 直接用整数恒等式验证的三份证书；不使用数值近似。"""
import math
def roots(p,e,q):
    r=[0]
    for i in range(e):
        P=p**i
        r=[v+k*P for v in r for k in range(p) if not q(v+k*P)%(P*p)]
    return r
def cert(name,j,B,a):
    A,C=3*j+2*B,3*j+B
    b,c=2*j+B,j+B
    poly=[(1,j,-j*j),(-1,b,b*b),(-1,-c,c*c)]
    wt=[A,B,C]
    def quad(k,h,u):
        t,v,w=poly[k]
        return t*u*u+v*u*h+w*h*h
    N=1
    # 把 X, Y, Z 中必定整除的部分提出来
    if B==1:
        u,R=2,10
        div=[5,1,2]
    else:
        u,R=0,2
        div=[1,2,1]
        for k,w in enumerate(wt):
            for p in [5,11,401]:
                if w%p:continue
                e=0
                while not w%p:w//=p;e+=1
                N*=p**e
                r=1 if p==5 else e
                # 3r-e 至少三或等于零；11⁵ 时取 r=3 足矣
                if p==11 and e==5:r=3
                i=(k+1)%3
                l=(k+2)%3
                x=roots(p,r,lambda v:quad(i,1,v))[0]
                P=p**r
                assert not quad(l,1,x)%P
                div[i]*=P;div[l]*=P
                u+=R*((x-u)*pow(R,-1,P)%P)
                R*=P
            assert not (w&(w-1))
    ws=[w*d**3//N for w,d in zip(wt,div)]
    def total(h,z):
        return sum(w*quad(k,h,z)**3 for k,w in enumerate(wt))
    f=total(1,0)//N
    g=3*A*B*C*j*(j+B)*(2*j+B)//N
    F,S=f+g*u,g*R
    L=f+g*a if B>1 else 313
    print(name,'N',N,'w',ws,'div',div,'u',u,'R',R,'f',f,'g',g,'F',F,'S',S,'L',L,'gcd',math.gcd(F,S),'mod8',F%8)
    def fact(w):
        if w==1:return '(full_pow 1 3)'
        fs=[]
        for p in [2,5,11,401]:
            if w%p:continue
            e=0
            while not w%p:w//=p;e+=1
            assert e>=3
            fs.append('(full_of_le_full 3 _ (by decide : 3≤'+str(e)+') (full_pow '+str(p)+' '+str(e)+'))')
        assert w==1
        t=fs.pop()
        while fs:t='(full_mul '+fs.pop()+' '+t+')'
        return t
    def shape(k,h,z):
        v,r=divmod(quad(k,h,u*h+R*z),div[k])
        assert r==0
        return v
    tm=[f'theorem {name} : Strip {L} {F} {S} := by',
        '  intro H T hH hl hr he',
        '  obtain ⟨v,hv⟩ := Nat.modEq_iff_dvd.mp he.symm',
        '  push_cast at hv',
        f'  let t := ({F}:ℤ)*H+{S}*v',
        '  have ht : (T:ℤ)=t := by unfold t;omega',
        f'  have hl\' : 0≤t-{L}*(H:ℤ) := by omega',
        f'  have hr\' : 0≤{L+1}*(H:ℤ)-t := by omega',
        f'  have hp : 0<t-{L}*(H:ℤ)+({L+1}*(H:ℤ)-t) := by omega']
    for k,r in enumerate('xyz'):
        A1=shape(k,1,0);C1=shape(k,0,1);B1=shape(k,1,1)-A1-C1
        def bq(x,y):return shape(k,S*(x+y),x+(L-F)*(x+y))
        a1=bq(1,0);d1=bq(0,1);b1=bq(1,1)-a1-d1
        assert min(a1,b1,d1)>0
        tm.extend([f'  let {r} := ({A1}:ℤ)*(H:ℤ)^2+({B1})*H*v+({C1})*v^2',
                   f'  have h{r} : 0<{r} := by',
                   f'    apply posQuad hl\' hr\' hp (a:={a1}) (b:={b1})',
                   f'      (d:={d1}) (c:={S*S}) (by decide) (by decide) (by decide) (by decide)',
                   f'    unfold {r} t;ring'])
    tm+=['  refine cubeTriple (a:=%s) (b:=%s) (c:=%s) (by decide) (by decide) (by decide)'%tuple(ws)]
    tm+=['    '+fact(w) for w in ws]
    tm+=['    hx hy hz ?_', '  rw [ht]', '  unfold t x y z;push_cast;ring','','#print axioms '+name,'']
    return '\n'.join(tm)
with open('FlatShape.lean','w') as out:
    print('import FlatBase\n/-! 由 flat-tables.py 生成；Lean 只核整数多项式恒等式、符号及满性。 -/\nnamespace Erdos1107.Flex.Flat\nopen Nat\nset_option maxHeartbeats 2000000\n',file=out)
    for row in [('cheap',1,1,None),('two',53517,250,33100),('four',39,4,25)]:
        print(cert(*row),file=out)
    print('end Erdos1107.Flex.Flat',file=out)
