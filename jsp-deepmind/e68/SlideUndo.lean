import SlideSystem
import Mathlib.RingTheory.PowerSeries.Trunc
namespace E68.Slide
open E68.Coupled Finset Polynomial
noncomputable section
set_option maxHeartbeats 1600000
variable {K n : ℕ}

def atN (u : ℕ → ℕ) (a : Key K) := if height a = 0 then 0 else N u a
def front (u : ℕ → ℕ) (a : Key K) : Poly :=
  if height a = 0 then 0 else PowerSeries.trunc (N u a + 1) (G a)

theorem undo (u : ℕ → ℕ) (a : Key K) :
    PowerSeries.X^(atN u a)*cutG u a =
      PowerSeries.C ((atN u a).factorial:ℚ) * (G a - (front u a:Series)) := by
  by_cases ha : height a = 0
  · rw [(root_iff a).mp ha]
    simp [atN,front,height_root,root_cutG,root_G]
  rw [atN,ite_eq_right ha,front,ite_eq_right ha]
  apply PowerSeries.ext
  intro j
  rw [PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_C_mul,map_sub,coeff_coe,
    PowerSeries.coeff_trunc,shift_coeff u ha]
  by_cases hj : j < N u a
  · simp [hj.not_ge,show j < N u a + 1 by omega]
  · rw [ite_eq_left (by omega : N u a ≤ j)]
    by_cases hj' : j = N u a
    · subst j;simp
    · rw [ite_eq_right (by omega : j - N u a ≠ 0),
        ite_eq_right (by omega : ¬ j < N u a + 1),Nat.add_sub_of_le (by omega),sub_zero,
        G,ite_eq_right ha,F_at]

def resize (u : ℕ → ℕ) (n : ℕ) (P : Row (Key K)) : Row (Key K) := fun a =>
  X^(n - atN u a) * C ((atN u a).factorial : ℚ) * P a

theorem resize_zero (u : ℕ → ℕ) (n : ℕ) (P : Row (Key K)) (a : Key K) :
    resize u n P a = 0 ↔ P a = 0 := by
  simp [resize,Nat.factorial_ne_zero]

def Fits (u : ℕ → ℕ) (K n : ℕ) := ∀ k ≤ K, u k ≤ n

theorem unwind {u : ℕ → ℕ} (hu : Fits u K n) (P : Row (Key K)) :
    PowerSeries.X^n * jet (cutG u) P = jet G (resize u n P) -
      ((∑ a, resize u n P a * front u a : Poly):Series) := by
  rw [jet,jet,mul_sum,coe_sum,←sum_sub_distrib]
  refine sum_congr rfl ?_
  intro a _
  have h : atN u a ≤ n := by
    rw [atN]
    split
    · omega
    · exact hu (height a) (Nat.le_of_lt_succ a.val.1.isLt)
  have he : (PowerSeries.X:Series)^n =
      PowerSeries.X^(n-atN u a)*PowerSeries.X^(atN u a) := by
    rw [←pow_add,Nat.sub_add_cancel h]
  rw [he,show (PowerSeries.X:Series)^(n-atN u a)*PowerSeries.X^(atN u a)*
      ((P a:Series)*cutG u a) =
      PowerSeries.X^(n-atN u a)*(P a:Series)*(PowerSeries.X^(atN u a)*cutG u a) by ring,
      undo]
  simp only [resize,Polynomial.coe_mul,Polynomial.coe_pow,coe_X,coe_C]
  ring

#print axioms undo
#print axioms unwind
end
end E68.Slide
