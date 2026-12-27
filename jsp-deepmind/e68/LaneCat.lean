import LaneInv
namespace E68.Lane
open Finset PowerSeries E68.Vert
noncomputable section
set_option maxHeartbeats 1400000

theorem cat_pos (n : ℕ) : 0 < catalan n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [catalan_succ']
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨(n,0),by simp,by simpa using ih⟩

theorem cat_aux {W : Ser} (hw : W + X*W^2 = 1) (n : ℕ) :
    coeff n W = (-1:ℝ)^n * catalan n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h := congrArg (coeff n) hw
    cases n with
    | zero => simpa [coeff_zero_X_mul] using h
    | succ n =>
      rw [map_add,coeff_succ_X_mul,coeff_one,ite_eq_right (by omega),
        sq,coeff_mul] at h
      rw [eq_neg_of_add_eq_zero_left h,catalan_succ',Nat.cast_sum,mul_sum,←sum_neg_distrib]
      apply sum_congr rfl
      rintro ⟨i,j⟩ hij
      have hn : i+j=n := mem_antidiagonal.mp hij
      rw [ih i (by omega),ih j (by omega),Nat.cast_mul,pow_succ,←hn,pow_add]
      ring

def quad : Ser := X+X^2
theorem cat {Z : Ser} (h : Undo quad Z) (n : ℕ) :
    coeff (n+1) Z = (-1:ℝ)^n * catalan n := by
  have he := h.out
  change atS Z (X+X^2) = X at he
  rw [ins h.low',map_add,map_pow,toX] at he
  obtain ⟨W,hw⟩ := X_dvd_iff.mpr h.low'
  have ha : W + X*W^2 = 1 := by
    apply X_mul_inj.mp
    rw [hw] at he
    change X * W + (X * W)^2 = X at he
    rw [mul_one];exact (show X * (W + X*W^2) = X * W + (X * W)^2 by ring).trans he
  rw [hw,coeff_succ_X_mul,cat_aux ha]

theorem exists_quad : ∃ Z, Undo quad Z := by
  apply inverse
  · simp [quad]
  · rw [quad,map_add,coeff_X,coeff_X_pow];norm_num

#print axioms cat_pos
#print axioms cat
#print axioms exists_quad
end
end E68.Lane
