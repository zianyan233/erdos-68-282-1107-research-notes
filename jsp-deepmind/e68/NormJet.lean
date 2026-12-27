import NormWr

namespace E68.Normalize
open Polynomial Finset
set_option maxHeartbeats 760000

theorem jet_nonzero {A B W U : ℤ[X]} {J : ℕ} {s a b : ℤ}
    (hu : U.eval s ≠ 0) (hb : b ≠ 0) (hw : W ≠ 0)
    (he : wronskian A B = U * W) (hd : W.natDegree < J) :
    ∃ j ≤ J, a * (taylor s A).coeff j ≠ b * (taylor s B).coeff j := by
  by_contra! hz
  let F := C a * A - C b * B
  have hX : X ^ (J+1) ∣ taylor s F := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    simp only [F,map_sub,taylor_mul,taylor_C,coeff_sub,coeff_C_mul]
    exact sub_eq_zero.mpr (hz j (by omega))
  have hg : X ^ J ∣ wronskian (taylor s F) (taylor s A) := by
    have hh := wr_factors hX (show (1:ℤ[X]) ^ (J+1) ∣ taylor s A by simp)
    simpa only [mul_one,Nat.add_sub_cancel] using hh
  have he' : wronskian (taylor s F) (taylor s A) =
      taylor s (wronskian F A) := by
    simp only [wronskian,map_sub,taylor_mul,taylor_derivative]
  have hf : wronskian F A = C b * (U * W) := by
    rw [← he,wronskian,wronskian]
    simp only [F,map_sub,derivative_mul,derivative_C];ring
  rw [he',hf,← mul_assoc,taylor_mul] at hg
  have hn : ¬ X ∣ taylor s (C b * U) := by
    rw [X_dvd_iff,taylor_coeff_zero,eval_mul,eval_C]
    exact mul_ne_zero hb hu
  have ht := natDegree_le_of_dvd (prime_X.pow_dvd_of_dvd_mul_left J hn hg)
    (fun e => hw ((taylor_eq_zero s W).mp e))
  rw [natDegree_X_pow,natDegree_taylor] at ht
  omega

theorem jet_dvd (Q U : ℤ[X]) (t j : ℕ) :
    (U.coeff 0) ^ (t - j) ∣ (Q * U ^ t).coeff j := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,← mul_assoc,coeff_mul]
    apply Finset.dvd_sum
    rintro ⟨i,l⟩ h
    have hij : i+l = j := mem_antidiagonal.mp h
    dsimp only
    by_cases hl : l = 0
    · subst l
      have he : i = j := by omega
      subst i
      exact (pow_dvd_pow (U.coeff 0) (show t+1-j ≤ t-j+1 by omega)).trans
        (by rw [pow_succ]; exact mul_dvd_mul (ih j) dvd_rfl)
    · exact (pow_dvd_pow (U.coeff 0) (show t+1-j ≤ t-i by omega)).trans
        (dvd_mul_of_dvd_left (ih i) _)

theorem jet_int {Q U : ℤ[X]} {t j J : ℕ} (s : ℤ) (hj : j ≤ J) :
    (U.eval s) ^ (t-J) ∣ (taylor s (Q * U ^ t)).coeff j := by
  rw [taylor_mul,taylor_pow,← taylor_coeff_zero]
  exact (pow_dvd_pow _ (show t-J ≤ t-j by omega)).trans (jet_dvd _ _ _ _)

#print axioms jet_nonzero
#print axioms jet_int
end E68.Normalize
