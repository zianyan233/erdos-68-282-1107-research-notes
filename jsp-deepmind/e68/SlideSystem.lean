import CoupledEval
namespace E68.Slide
open Finset E68.Coupled
noncomputable section
set_option maxHeartbeats 1550000

variable {K : ℕ}

def N (u : ℕ → ℕ) (a : Key K) := u (height a)
def base (u : ℕ → ℕ) (a : Key K) : ℚ :=
  ((N u a).factorial:ℚ)*atom (height a) (pos a) (N u a)

def cutG (u : ℕ → ℕ) (a : Key K) : Series :=
  if height a = 0 then 1 else
    PowerSeries.mk fun t => if t=0 then 0 else
      ((N u a).factorial:ℚ)*atom (height a) (pos a) (N u a+t)

def sys (u : ℕ → ℕ) (K : ℕ) : Sys (Key K) where
  wt := fun a => if height a = 0 then 0 else N u a + pos a
  A := fun a b =>
    (if b=rot a then (height a:ℚ) else 0) +
    (if b=root K then (height a:ℚ)*base u (rot a) else 0)

theorem height_root (K : ℕ) : height (root K) = 0 := rfl

theorem root_iff (a : Key K) : height a = 0 ↔ a = root K := by
  refine ⟨fun h => key_eq h ?_,fun h => h ▸ rfl⟩
  exact (a.property.resolve_right (fun t => by unfold height at h;omega)).2

theorem root_cutG (u : ℕ → ℕ) (K : ℕ) : cutG u (root K) = 1 := by
  simp [cutG,height_root]

theorem shift_coeff (u : ℕ → ℕ) {a : Key K} (ha : height a ≠ 0) (t : ℕ) :
    PowerSeries.coeff t (cutG u a) =
      if t=0 then 0 else ((N u a).factorial:ℚ)*atom (height a) (pos a) (N u a+t) := by
  rw [cutG,ite_eq_right ha,PowerSeries.coeff_mk]

theorem shift_add (u : ℕ → ℕ) {a : Key K} (ha : height a ≠ 0) (t : ℕ) :
    PowerSeries.coeff t (cutG u a + PowerSeries.C (base u a)) =
      ((N u a).factorial:ℚ)*atom (height a) (pos a) (N u a+t) := by
  rw [map_add,shift_coeff u ha,PowerSeries.coeff_C]
  by_cases h : t=0 <;> simp [h,base]

theorem row_sum (u : ℕ → ℕ) (a : Key K) :
    (∑ j, PowerSeries.C ((sys u K).A a j) * cutG u j) =
      PowerSeries.C (height a:ℚ)*(cutG u (rot a) + PowerSeries.C (base u (rot a))) := by
  simp only [sys,map_add,add_mul,sum_add_distrib]
  rw [sum_eq_single_of_mem (rot a) (mem_univ _),sum_eq_single_of_mem (root K) (mem_univ _)]
  · simp [root_cutG,mul_add]
  · intro j _ h;simp [h]
  · intro j _ h;simp [h]

theorem slide_solves (u : ℕ → ℕ) (K : ℕ) : solves (sys u K) (cutG u) := by
  intro a
  rw [row_sum]
  by_cases h : height a = 0
  · simp [h,cutG,sys]
  have hr : height (rot a) ≠ 0 := by rwa [rot_h]
  have ht : (sys u K).wt a = N u a + pos a := by simp [sys,h]
  have he : N u (rot a) = N u a := by simp [N,rot_h]
  rw [ht]
  apply PowerSeries.ext
  intro t
  rw [map_sub,euler_coeff,PowerSeries.coeff_C_mul,shift_coeff u h]
  cases t with
  | zero => simp
  | succ t =>
    rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C_mul,shift_add u hr,he,
      rot_h,ite_eq_right (Nat.succ_ne_zero t),←Nat.add_assoc]
    have hz := rot_atom h (N u a+t)
    push_cast at hz ⊢
    linear_combination ((N u a).factorial:ℚ)*hz

#print axioms row_sum
#print axioms slide_solves
end
end E68.Slide
