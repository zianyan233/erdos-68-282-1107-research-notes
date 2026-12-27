import Local
import Mathlib.Tactic.Ring

/-! 椭圆三根纤维的两列良约化计数。只用自然数余数。 -/
namespace Erdos1107.Flow

structure Tri where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving Repr

def co (j : ℕ) : Tri :=
  match j with
  | 0 => ⟨18506625075069516,5810196552628347,67908914705215172⟩
  | 1 => ⟨34973825059908025,1324519155467100,3053777740551252⟩
  | 2 => ⟨33180474231,2277835560,78013442920⟩
  | _ => ⟨602875243850880,269172788223360,5727644509017293⟩

def affine (p i : ℕ) : ℕ := if i=p then 1 else i
def chart (p i : ℕ) : ℕ := if i=p then 0 else 1
def diff (p i : ℕ) := p + chart p i - affine p i

def hit (T : Tri) (p i j : ℕ) : ℕ :=
  let r := T.a*affine p i*affine p j
  let s := T.b*diff p i*diff p j
  let t := T.c*chart p i*chart p j
  if (r*s+r*t+s*t)%p=0 then 1 else 0

def size (T : Tri) (p : ℕ) : ℕ :=
  let x := List.range (p+1)
  (x.map (fun i => (x.map (hit T p i)).sum)).sum

def check (T : Tri) (p n : ℕ) : Bool :=
  let a := T.a
  let b := T.b
  let c := T.c
  decide (a*b*c%p ≠ 0 ∧ (a*b+b*c+c*a)^3%p ≠ 27*(a*b*c)^2%p ∧ size T p = n)

def passes (T : Tri) (p n q m : ℕ) : Bool :=
  check T p n && check T q m && decide (Nat.gcd n m = 3 ∧ n%q ≠ 0 ∧ m%p ≠ 0)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
theorem first : passes (co 0) 13 18 17 21 := by decide +kernel
theorem second : passes (co 1) 7 9 19 24 := by decide +kernel
theorem third : passes (co 2) 23 30 37 27 := by decide +kernel
theorem fourth : passes (co 3) 17 24 19 27 := by decide +kernel

theorem minor {K : Type*} [CommRing K] (r s t : K) :
    (r+s)*(s+t)-s^2 = r*s+r*t+s*t := by ring

#print axioms first
#print axioms second
#print axioms third
#print axioms fourth
#print axioms minor
end Erdos1107.Flow
