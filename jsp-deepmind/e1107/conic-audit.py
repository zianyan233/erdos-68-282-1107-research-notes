"""BJ 独立复验及 Lean4 证书导出。不采用快速素性概率。"""
import json,math,re
from pathlib import Path
d=json.loads(Path("conic-cert.json").read_text())
primes=set()
assert len(d['rows'])==45
miss=list(map(int,re.search(r'def gaps3 : List ℕ :=\s*\[([\d,\s]+)\]',Path("Finite.lean").read_text()).group(1).split(',')))
assert miss==[r[0] for r in d['rows']]
out=['import LucasCheck','import ConicLift','import Finite','/-! BJ 整体证据见 conic-cert.json；由 conic-audit.py 再生成。 -/',
'namespace Erdos1107.Conic.Examples','open LucasCheck','set_option maxRecDepth 4096',
'set_option maxHeartbeats 2000000','']
for p,(u,l) in sorted((int(k),v) for k,v in d['primes'].items()):
    assert p>=2 and math.prod(l)==p-1 and all(q in primes for q in l)
    assert pow(u,p-1,p)==1 and all(pow(u,(p-1)//q,p)!=1 for q in l)
    primes.add(p)
    if p<50: out.append(f'theorem pr{p} : Nat.Prime {p} := by decide')
    else:
        qs=''.join(f'pr{q},' for q in l)
        out.append(f'theorem pr{p} : Nat.Prime {p} :=\n  prime {p} {u} {p.bit_length()} {l} ⟨{qs}trivial⟩ (by decide +kernel)')
forms=[]
for m,b,p,c,x,y,z,t,a,e,f,s,r in d['rows']:
    assert p in primes and p>m>=3 and min(c,x,y,z,t)>0 and a==(1 if m%3==2 else -1) and b==m-a
    assert x**3+y**3+z**3+b**4*t**3==m*p**3
    assert x+y+z+b*b*t==m*p
    assert f*(x+y)==e*(p-b*t)
    assert r*(y+z)==s*(x+y)//e
    assert (6*e*s-3*e*(2*b*f-e)*r)**2+3*e*(4*b*(b*b-1)*f**3-3*e*(2*b*f-e)**2)*r*r==12*e*c*p
    name='multiple'+str(m)
    out.extend([f'theorem {name} : Nat.Prime {p} ∧ ∀ H : ℕ, {p} ∣ H → SumOfRPowerful 3 ({m}*H^3) :=',
                f'  ⟨pr{p}, certify {m} {b} {p} {c} {x} {y} {z} {t} ({a}) {e} {f} {s} {r} (by decide +kernel)⟩',
                f'#print axioms {name}'])
    forms.append(f'  · exact ⟨{p}, (multiple{m}).1, by decide, (multiple{m}).2⟩')
out.extend(['','theorem all_gaps : ∀ m ∈ gaps3, ∃ p : ℕ, Nat.Prime p ∧ m < p ∧',
            '    ∀ H : ℕ, p ∣ H → SumOfRPowerful 3 (m*H^3) := by',
            '  intro m hm',
            '  simp only [gaps3,List.mem_cons,List.not_mem_nil,or_false] at hm',
            '  rcases hm with '+'|'.join('rfl' for _ in forms),*forms,
            '#print axioms all_gaps','end Erdos1107.Conic.Examples'])
Path('ConicExamples.lean').write_text('\n'.join(out)+'\n')
print('verified exact signed linear and cubic constraints, discriminants and primality')
print('m:',len(forms), 'Lucas:',len(primes), 'max p:',max(primes))
print('all m are precisely gaps3 from Finite.lean')
