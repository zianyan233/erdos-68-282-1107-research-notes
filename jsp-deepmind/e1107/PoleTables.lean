import Mathlib.Data.Nat.Prime.Defs

/-! 3,5 处：深极点的首项系数、弱偏导及两个小特征障碍证书。
  用 ∏(z+x)；与 ∏(z−x) 相差把中心换为相反数。 -/
namespace Erdos1107.PoleTables

def coeff (xs : List ℕ) (i : ℕ) : ℕ :=
  match xs with
  | [] => if i == 0 then 1 else 0
  | x :: t => x * coeff t i + if i == 0 then 0 else coeff t (i-1)

def ready (p i : ℕ) (xs : List ℕ) : Bool :=
  (coeff (xs++xs) i % p != 0) &&
  xs.all fun x => coeff (xs ++ xs.erase x) i % p != 0

theorem deep :
    ready 3 0 [1] && ready 3 2 [0,1] && ready 5 0 [1,2] &&
    ready 5 2 [0,1,2] && ready 5 4 [1,2,3,4] := by decide

def weak (i : ℕ) (xs : List ℕ) (c : ℕ) : Bool :=
  let atM := fun l => (coeff l i + c * coeff l (i+5)) % 5
  let bad := xs.filter fun x => atM (xs ++ xs.erase x) == 0
  atM (xs++xs) == 0 && bad.length == 1 &&
    bad.all fun x => atM (xs.erase x ++ xs.erase x) != 0

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
theorem weak_derivative :
    [1,2,3,4].all fun c => weak 2 [1,2,3,4] c && weak 4 [0,1,2,3,4] c := by
  decide

def quad (c : ℕ) (ys : List ℕ) : Bool :=
  let s := ys.sum
  (c + 2*s*s)%5 == (ys.map fun x => x*x).sum % 5 &&
  ys.all fun y => (2*s)%5 != y%5

theorem quadFive :
    quad 0 [1,2,3,4] && quad 1 [2] && quad 2 [1,4] && quad 3 [2,3] && quad 4 [1] := by
  decide

def subsets : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: t => subsets t ++ (subsets t).map (x :: ·)

theorem six_five :
    (subsets [0,1,2,3,4]).all (fun l =>
      !(1 ≤ l.length && l.length ≤ 3) || coeff (l++l) 2 % 5 != 0) := by decide

theorem nineteen_three :
    (subsets [0,1,2]).all (fun l =>
      (coeff (l++l) 2 + coeff (l++l) 0) % 3 != 0) := by decide

#print axioms deep
#print axioms weak_derivative
#print axioms quadFive
#print axioms six_five
#print axioms nineteen_three
end Erdos1107.PoleTables
