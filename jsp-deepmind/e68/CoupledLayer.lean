import CoupledCoeff
namespace E68.Coupled
open Finset
noncomputable section
set_option maxHeartbeats 1400000

abbrev Key (K : ℕ) := { p : Fin (K+1) × Fin (K+1) //
    p.1.val = 0 ∧ p.2.val = 0 ∨ p.2.val < p.1.val }

variable {K : ℕ}

def height (a : Key K) := a.val.1.val
def pos (a : Key K) := a.val.2.val
theorem key_eq {a b : Key K} (h : height a = height b) (e : pos a = pos b) : a=b :=
  Subtype.ext (Prod.ext (Fin.ext h) (Fin.ext e))

theorem pos_lt (a : Key K) (h : height a ≠ 0) : pos a < height a :=
  a.property.resolve_left (fun t => h t.1)

def rot (a : Key K) : Key K :=
  if h : pos a + 1 < height a then
    ⟨(a.val.1,⟨pos a + 1, lt_trans h a.val.1.isLt⟩),Or.inr h⟩
  else
    ⟨(a.val.1,0),by
      by_cases he : a.val.1.val = 0
      · exact Or.inl ⟨he,rfl⟩
      · exact Or.inr (Nat.pos_of_ne_zero he)⟩

theorem rot_h (a : Key K) : height (rot a) = height a := by unfold rot;split <;> rfl
theorem rot_p (a : Key K) :
    pos (rot a) = if pos a + 1 < height a then pos a + 1 else 0 := by
  unfold rot;split <;> simp_all [pos]

def bigSys (K : ℕ) : Sys (Key K) where
  wt := pos
  A := fun a b => if b=rot a then (height a:ℚ) else 0

def G (a : Key K) : Series :=
  if height a = 0 then 1 else F (height a) (pos a)

theorem rot_atom {a : Key K} (h : height a ≠ 0) (n : ℕ) :
    ((n:ℚ)+1+pos a)*atom (height a) (pos a) (n+1) =
    height a * atom (height a) (pos (rot a)) n := by
  rw [rot_p]
  split
  · exact atom_step _ _ _
  · next hl =>
    have hh := pos_lt a h
    rw [show pos a = height a - 1 by omega]
    exact atom_wrap (by omega) _

theorem solves_G (K : ℕ) : solves (bigSys K) G := by
  intro i
  have h : (∑ j, PowerSeries.C ((bigSys K).A i j) * G j) =
      PowerSeries.C (height i : ℚ) * G (rot i) := by
    rw [sum_eq_single_of_mem (rot i) (mem_univ _)]
    · simp [bigSys]
    · intro j _ hj
      simp [bigSys,hj]
  rw [h]
  change _ = _ - PowerSeries.C (pos i:ℚ) * _
  by_cases hk : height i = 0
  · have hl : pos i = 0 := (i.property.resolve_right
      (fun t => by unfold height at hk;omega)).2
    simp [hk,hl,G]
  simp only [G,rot_h,ite_eq_right hk]
  apply PowerSeries.ext
  intro n
  rw [map_sub,euler_coeff,PowerSeries.coeff_C_mul,F_at]
  cases n with
  | zero => rw [PowerSeries.coeff_zero_X_mul,atom_base (pos_lt _ hk)];simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C_mul,F_at]
    push_cast
    linear_combination rot_atom hk n

#print axioms rot_atom
#print axioms solves_G
end
end E68.Coupled
