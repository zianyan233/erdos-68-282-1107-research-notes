"""BE 实验：H^5 R^4 V^3 m 的逐点四正项。只用整数重算并生成 MixedWitness.lean。
运行 python3 -B mixed-fifth.py；不必重搜 mixed-primes.py。"""
from math import gcd,isqrt,prod
from pathlib import Path
import hashlib,json
if not __debug__: raise SystemExit('禁止 -O')
def proth(s,u,b):
    # P=u*2^s+1，u 奇且 <2^s。每个质因数 q 都令 b 的阶为 2^s 的倍数，故 q>√P。
    P=(u<<s)+1
    assert 0<u<2**s and u%2 and pow(b,P//2,P)==P-1
    return P
R0=proth(840,817,3)
R1=proth(841,723,5)
H=proth(1560,1387,3)
M0=proth(3400,1651,3)
M1=proth(3401,309,7)
assert R0%3==2 and R1%9==7
W,F,S=15**6,980,720
B=W*S
def icb(x):
    h=1<<((x.bit_length()+2)//3)
    while True:
        y=(2*h+x//h**2)//3
        if y>=h:
            assert h**3<=x<(h+1)**3
            return h
        h=y
def prep(x):return '0x'+format(x,'x')
def digest(terms):return hashlib.sha256('|'.join(map(hex,terms)).encode()).hexdigest()
def run(R,m,aux):
    V=prod(aux)
    G=H**5*R**4*V**3
    K=H*R*V
    Q=R*V**2
    n=G*m
    assert K**5==G*Q and gcd(n,K**5)==G and gcd(m,Q)==1
    assert m>H**2 and H**20<n**3 and gcd(m,30)==1
    # 有意不套超大保守 T。直接校验实际实窗、同余、表示。
    D=1;r=0
    while K*Q*2*W*(F+2*S)*(5*D)**6<=m:
        D*=5;r+=1
    k=K*D
    l=(isqrt(5*k*k)-k)//4
    U=m-Q*W*D**5*(F*k+S*(l+1))
    assert 0<m<=2*U and gcd(U,30*Q)==1
    A=U%B or B
    while gcd(A,Q)!=1:A+=B
    assert gcd(A,B*Q)==1
    # 选择小扭转：试 a=1+Bj，R 以外 V 只用 2、3、5、11（11≡2 mod3）。
    a=1
    while True:
        C=A*a**4
        if gcd(C,Q)==1 and (R%3==2 or pow(U*pow(C,-1,R)%R,(R-1)//3,R)==1):
            break
        a+=B
    assert (C-U)%B==0
    z=1
    M=B
    # 不变式 C z³ ≡ U mod M。3 处 M/3 平移，重合素数逐次提升。
    for p in [5]*(5*r)+[R]+aux*2:
        assert (C*z**3-U)%M==0
        if M%p==0:
            f=3 if p==3 else 1
            assert M%f**2==0 and gcd(z*C,p)==1
            d=((U-C*z**3)//M)*pow((3//f)*C*z*z,-1,p)%p
            z+=d*(M//f)
        else:
            order=(p-1)//3 if p%3==1 else p-1
            y=pow(U*pow(C,-1,p)%p,pow(3,-1,order),p)
            assert (C*y**3-U)%p==0
            z+=M*((y-z)*pow(M,-1,p)%p)
        M*=p
        assert (C*z**3-U)%M==0
        z%=M
    assert M==B*D**5*Q
    z+=M*((-z)*pow(M,-1,A)%A)
    Z=M*A
    bound=icb(U//C)
    t=bound-(bound-z)%Z
    assert 0<t and t%A==0 and C*t**3<=U<C*(t+Z)**3
    assert C*Z**3<=U and 40**3*27*C*A**3*U**2<=k**3
    v,rem=divmod(m-C*t**3-Q*W*F*K*D**6,M)
    assert not rem and l<v and 10*(v-l)<=k
    x=4*v*v+2*k*v-k*k
    y=9*k*k+6*k*v-4*v*v
    z=4*(k*k-k*v-v*v)
    terms=(5*(225*x)**3,(225*y)**3,4*(225*z)**3,G*A*a**4*t**3)
    assert z%2==0 and min(terms)>0 and sum(terms)==n
    print(json.dumps({'Rmod9':R%9,'mbits':m.bit_length(),'V':V,'nbits':n.bit_length(),
        'D':D,'A':A,'a':a,'termsbits':list(map(int.bit_length,terms)),
        'sha256_of_hex':digest(terms)}))
    return n,R,V,m,k,v,A,a,t

head="""import FifthWitness
/-! BE 由 mixed-fifth.py 生成，数值见证只经内核。 -/
namespace Erdos1107.Flex.MixedNumeric
open Nat
open Erdos1107.Flex.Example (X Y Z W)

theorem cert (n H R V k v A a t : ℕ) (hx : 0<X k v) (hy : 0<Y k v) (hz : 0<Z k v)
    (ha : 0<H^5*R^4*V^3*A*a^4*t^3) (he : 2 ∣ Z k v) (ht : A ∣ t)
    (eq : W*5*(X k v)^3+W*(Y k v)^3+W*4*(Z k v)^3+H^5*R^4*V^3*A*a^4*t^3=n) :
    SumOfRPowerful 3 n := by
  have hw : Full 3 W := full_of_le_full 3 _ (by decide : 3≤6) (full_pow 15 6)
  have fw : 0<W := by decide
  apply positive_goal
  refine ⟨_,_,_,_,?_,?_,?_,ha,?_,?_,?_,?_,eq⟩
  · positivity
  · positivity
  · positivity
  · exact multiply hw (fun p _ hp => Or.inl (hp.trans (by decide : 5∣W)))
  · exact full_mul hw (full_pow _ 3)
  · apply multiply hw
    intro p hp h4
    have h2 := hp.dvd_of_dvd_pow (show p∣2^2 from h4)
    exact Or.inr (h2.trans he)
  · have hg := full_mul (full_mul
       (full_of_le_full 3 _ (by decide : 3≤5) (full_pow H 5))
       (full_of_le_full 3 _ (by decide : 3≤4) (full_pow R 4))) (full_pow V 3)
    rw [show H^5*R^4*V^3*A*a^4*t^3=H^5*R^4*V^3*A*t^3*a^4 by ring]
    exact full_mul (multiply hg (fun _ _ e => Or.inr (e.trans ht)))
      (full_of_le_full 3 _ (by decide : 3≤4) (full_pow a 4))

#print axioms cert
"""
def main():
    global head
    head+=f'\ndef H : ℕ := {prep(H)}\n'
    i=0;count=0
    for R in [R0,R1]:
        for m in [M0,M1]:
            for aux in [[],[2],[3],[11],[2,3,5],[2,3,5,11]]:
                n,R,V,m,k,v,A,a,t=run(R,m,aux)
                i+=1;count+=int(a!=1)
                head+=f"""
namespace Case{i}
def R : ℕ := {prep(R)}
def m : ℕ := {prep(m)}
def n := H^5*R^4*{V}^3*m
theorem range : H^20 < n^3 ∧ H^2 < m := by decide
theorem original : SumOfRPowerful 3 n := by
  apply cert _ H R {V} {prep(k)} {prep(v)} {A} {a} {prep(t)} <;> decide
#print axioms range
#print axioms original
end Case{i}
"""
    head+='\nend Erdos1107.Flex.MixedNumeric\n'
    assert count>0
    Path('MixedWitness.lean').write_text(head)
    print('targets',i,'nontrivial twists',count,'source sha256',hashlib.sha256(head.encode()).hexdigest())
if __name__=='__main__':main()

