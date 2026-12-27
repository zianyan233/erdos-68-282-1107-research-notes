"""BD：读取 --cert 输出的每份表示；重算并生成纯 Lean 数值见证。
运行 python3 -B root-audit.py，随后 ./lean-one.sh -o CloudWitness.olean CloudWitness.lean。
只更新本目录 CloudWitness.lean；不调用编译器或外部包。
"""
from pathlib import Path
import subprocess,sys,json,math,hashlib
if not __debug__:raise SystemExit('禁止 -O')
text=subprocess.check_output([sys.executable,'-B','root-cloud.py','--cert'],text=True)
assert ''.join(l+'\n' for l in text.splitlines() if not l.startswith('{"H":'))==Path('root-cloud.log').read_text()
cases=[]
cert=[]
head="""import FifthWitness
/-! BD：脚本 root-audit.py 生成的整数证书；核内直接核验，不调用外部判定。 -/
namespace Erdos1107.Flex.Cloud
open Erdos1107.Flex.Example Nat

theorem witness (h n k v t : ℕ) (hx : 0<X k v) (hy : 0<Y k v) (hz : 0<Z k v)
    (ha : 0<tail h t) (he : 2 ∣ Z k v)
    (eq : 5^6*5*(X k v)^3+5^6*(Y k v)^3+5^6*4*(Z k v)^3+tail h t=n) :
    HasTail n (tail h t) := by
  have hw : Full 3 (5^6) := full_of_le_full 3 _ (by decide : 3≤6) (full_pow 5 6)
  refine ⟨_,_,_,?_,?_,?_,ha,?_,?_,?_,?_,eq⟩
  · positivity
  · positivity
  · positivity
  · exact multiply hw (fun p _ hp => Or.inl (hp.trans (by decide : 5∣5^6)))
  · exact full_mul hw (full_pow _ 3)
  · apply multiply hw
    intro p hp h4
    have h2 := hp.dvd_of_dvd_pow (show p∣2^2 from h4)
    exact Or.inr (h2.trans he)
  · exact full_mul (full_of_le_full 3 _ (by decide : 3≤5) (full_pow h 5)) (full_pow t 3)

#print axioms witness
"""
for s in text.splitlines():
    if not s.startswith('{'):continue
    c=json.loads(s)
    if 'J' in c:
        cases.append([c,[]])
        assert not cert
    elif 'H' in c:
        cert.append(dict((a,int(b,16)) for a,b in c.items()))
    elif 'hits' in c and c['hits']:
        model,arr=cases[-1]
        z=cert.pop(0)
        H,m,j,g,A,t,x,y,q=[z[k] for k in 'H m j g A t x y z'.split()]
        assert (j,g,A)==(1,5,1)
        D=c['h']*math.prod(model['P'])
        k=H*D
        v,r=divmod(m-t**3-5**6*980*H*D**6,5**6*720*D**5)
        assert not r and t%(720*5**6)==1 and pow(t,3,D**5)==m%D**5
        assert x==4*v*v+2*k*v-k*k and y==9*k*k+6*k*v-4*v*v and q==4*(k*k-k*v-v*v)
        terms=(5**7*x**3,(25*y)**3,4*(25*q)**3,H**5*t**3)
        assert min(terms)>0 and q%2==0 and sum(terms)==H**5*m
        assert hashlib.sha256('|'.join(map(hex,terms)).encode()).hexdigest()==c['sha256_of_hex']
        assert not arr or (H,m)==arr[0][:2]
        assert all(t!=r[-1] for r in arr)
        arr.append((H,m,D,v,t))
assert not cert
for i,(model,arr) in enumerate(cases):
    assert arr
    H,m=arr[0][:2]
    R=model["m/H^(5/3) floor"]
    head+=f"""
namespace Case{i}
def H : ℕ := {hex(H)}
def m : ℕ := {hex(m)}
def n := H^5*m
theorem band : {R}^3*H^5 ≤ m^3 ∧ m^3 < {R+1}^3*H^5 := by decide
#print axioms band
"""
    for u,(_,_,D,v,t) in enumerate(arr):
        head+=f"""def T{u} : ℕ := {hex(t)}
theorem hit{u} : HasTail n (tail H T{u}) := by
  apply Cloud.witness H _ (H*{hex(D)}) {hex(v)} <;> decide
#print axioms hit{u}
"""
    head+=f"""theorem original : SumOfRPowerful 3 n := by
  obtain ⟨x,y,z,h⟩ := hit0
  exact positive_goal ⟨x,y,z,_,h⟩
#print axioms original
end Case{i}
"""
Path('CloudWitness.lean').write_text(head+'\nend Erdos1107.Flex.Cloud\n')
print('number of targets',len(cases),'independent exact rechecks per target',[len(a) for _,a in cases])
print('source SHA256',hashlib.sha256(Path('CloudWitness.lean').read_bytes()).hexdigest())

