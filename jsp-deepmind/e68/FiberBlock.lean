import CoupledEval
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! 在相邻阶乘节点上做根筛，无需限制多项式次数。 -/
namespace E68.Fiber
open Finset
noncomputable section
set_option maxHeartbeats 1250000

abbrev Exp (r : ℕ) := Fin r → ℕ
variable {r n s k : ℕ}

def mass (a : Exp r) := ∑ i, a i
def label (a : Exp r) := ∑ i, a i * i.val
def block (r s : ℕ) : Finset (Exp r) :=
  (Fintype.piFinset (fun _ : Fin r => range (s+1))).filter (fun a => mass a=s)

def shift (a : Exp r) (i : Fin r) (k : ℕ) : Exp r :=
  fun j => a j + if i=j then k else 0

def wt (n : ℕ) (a : Exp r) := ∏ i, (n+i.val).factorial ^ a i

theorem mass_le (a : Exp r) (i : Fin r) : a i ≤ mass a :=
  single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem mem {a : Exp r} : a ∈ block r s ↔ mass a=s := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  rw [mem_range]
  exact Nat.lt_succ_of_le ((mass_le a i).trans h.le)

theorem at_zero (r : ℕ) : block r 0 = {0} := by
  ext a
  rw [mem,mem_singleton]
  refine ⟨fun h => ?_,fun h => by simp [h,mass]⟩
  funext i
  exact Nat.eq_zero_of_le_zero ((mass_le a i).trans h.le)

theorem mass_shift (a : Exp r) (i : Fin r) (k : ℕ) :
    mass (shift a i k) = mass a + k := by
  simp [mass,shift,sum_add_distrib]

theorem label_shift (a : Exp r) (i : Fin r) (k : ℕ) :
    label (shift a i k) = label a + k * i.val := by
  simp [label,shift,add_mul,sum_add_distrib,ite_mul]

theorem shift_inj {a b : Exp r} {i : Fin r} (h : shift a i k = shift b i k) : a=b := by
  funext j
  exact Nat.add_right_cancel (congrFun h j)

theorem wt_pos (n : ℕ) (a : Exp r) : 0 < wt n a :=
  prod_pos (fun _ _ => by positivity)

theorem wt_dvd {a : Exp r} (ha : a ∈ block r s) (n : ℕ) : n.factorial^s ∣ wt n a := by
  rw [←mem.mp ha,mass,←Finset.prod_pow_eq_pow_sum,wt]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  exact pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial (by omega)) _

theorem wt_le {a : Exp r} (ha : a ∈ block r s) (n : ℕ) :
    wt n a ≤ (n+r-1).factorial ^ s := by
  rw [←mem.mp ha,mass,←Finset.prod_pow_eq_pow_sum,wt]
  apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
  intro i _
  exact Nat.pow_le_pow_left (Nat.factorial_le (by omega)) _

#print axioms label_shift
#print axioms wt_dvd
#print axioms wt_le
end
end E68.Fiber
