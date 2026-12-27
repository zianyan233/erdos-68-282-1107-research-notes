import SlideMulti
import SlideUndo
import Mathlib.NumberTheory.Chebyshev
namespace E68.Slide
open Finset E68.Coupled Chebyshev
noncomputable section
set_option maxHeartbeats 1450000

variable {u : ℕ → ℕ} {K n L : ℕ}

def eg (u : ℕ → ℕ) (a : Key K) (j : ℕ) :=
  (j.factorial:ℚ)*PowerSeries.coeff j (cutG u a)

theorem hk (a : Key K) : height a ≤ K := Nat.le_of_lt_succ a.val.1.isLt

theorem base_int (hu : Fits u K n) {a : Key K} (ha : height a ≠ 0) :
    ∃ c : ℕ, c ≤ K^n ∧ base u a = c := by
  obtain ⟨c,hc,h⟩ := atom_int (pos_lt a ha) (N u a)
  exact ⟨c,hc.trans ((Nat.pow_le_pow_left (hk a) _).trans (Nat.pow_le_pow_right (by have := hk a;omega) (hu _ (hk a)))),h⟩

theorem eg_scaled (hu : Fits u K n) (hp : 0 < K) (a : Key K) (j : ℕ) :
    ∃ c : ℕ, c ≤ K^(n+j) ∧
      (((N u a+j).choose j:ℕ):ℚ) * eg u a j = c := by
  by_cases ha : height a = 0
  · rw [(root_iff a).mp ha]
    by_cases hj : j=0
    · refine ⟨1,Nat.one_le_pow _ K hp,?_⟩
      simp [eg,hj,root_cutG]
    · exact ⟨0,Nat.zero_le _,by simp [eg,root_cutG,hj,PowerSeries.coeff_one]⟩
  by_cases hj : j=0
  · exact ⟨0,Nat.zero_le _,by simp [eg,shift_coeff u ha,hj]⟩
  obtain ⟨c,hc,h⟩ := atom_int (pos_lt a ha) (N u a + j)
  refine ⟨c,hc.trans ((Nat.pow_le_pow_left (hk a) _).trans (Nat.pow_le_pow_right hp (Nat.add_le_add_right (hu _ (hk a)) _))),?_⟩
  have he : (((N u a+j).choose j:ℕ):ℚ)*j.factorial*(N u a).factorial =
      ((N u a+j).factorial:ℚ) := by
    exact_mod_cast (show (N u a+j).choose j*j.factorial*(N u a).factorial =
      (N u a+j).factorial by rw [mul_right_comm,Nat.add_choose_mul_factorial_mul_factorial])
  rw [eg,shift_coeff u ha,ite_eq_right hj,←h,←he]
  ring

theorem eg_bounds (hu : Fits u K n) (hp : 0 < K) (a : Key K) (j : ℕ) :
    0 ≤ eg u a j ∧ eg u a j ≤ (K:ℚ)^(n+j) := by
  obtain ⟨c,hc,h⟩ := eg_scaled hu hp a j
  have hb : (1:ℚ) ≤ ↑((N u a+j).choose j) := by
    exact_mod_cast Nat.choose_pos (show j ≤ N u a+j by omega)
  have h0 := nonneg_of_mul_nonneg_right (h.ge.trans' (Nat.cast_nonneg c)) (by linarith)
  refine ⟨h0,(le_mul_of_one_le_left h0 hb).trans ?_⟩
  rw [h]
  exact_mod_cast hc

theorem eg_clear (hu : Fits u K n) (hp : 0 < K) (a : Key K) {j : ℕ} (hj : j ≤ L) :
    ∃ c : ℕ, (Nat.lcmUpto (n+L):ℚ) * eg u a j = c := by
  obtain ⟨c,_,hc⟩ := eg_scaled hu hp a j
  have hd := (choose_dvd_lcmUpto (show j ≤ N u a+j by omega)).trans
    (Nat.lcmUpto_dvd_lcmUpto (add_le_add (hu _ (hk a)) hj))
  obtain ⟨z,hz⟩ := hd
  refine ⟨z*c,?_⟩
  rw [hz,Nat.cast_mul,Nat.cast_mul,mul_comm _ (z:ℚ),mul_assoc,hc]

#print axioms base_int
#print axioms eg_bounds
#print axioms eg_clear
end
end E68.Slide
