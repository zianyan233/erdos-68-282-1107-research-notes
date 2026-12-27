import LaneLimit
namespace E68.Lane
open Finset PowerSeries E68.Vert
noncomputable section
set_option maxHeartbeats 1450000

theorem compose {F G : Ser} (hF : F.constantCoeff = 0) (hG : G.constantCoeff = 0)
    (T : Ser) : atS G (atS F T) = atS (atS G F) T :=
  subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hF)
    (HasSubst.of_constantCoeff_zero' hG) T

def resize (F : Ser) (c h : ℝ) := C h⁻¹ * atS (lin c) F
theorem low_lin (c : ℝ) : (lin c).constantCoeff = 0 := by simp [lin]
theorem size_at (F : Ser) (c h : ℝ) (n : ℕ) :
    coeff n (resize F c h) = coeff n F * c^n / h := by
  rw [resize,coeff_C_mul,section_at (low_lin c),sum_eq_single n]
  · rw [lin,mul_pow,← map_pow,coeff_C_mul_X_pow,ite_eq_left rfl]
    ring
  · intro i _ hi
    rw [lin,mul_pow,← map_pow,coeff_C_mul_X_pow,ite_eq_right (Ne.symm hi),mul_zero]
  · simp

theorem low_size {F : Ser} (hF : F.constantCoeff = 0) (c h : ℝ) :
    (resize F c h).constantCoeff = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,size_at,coeff_zero_eq_constantCoeff_apply,hF]
  ring

theorem change_var {F Z V : Ser} {c h : ℝ} (hz : Undo F Z) (hh : h ≠ 0)
    (hv : Undo (resize F c h) V) (T : Ser) (M : ℝ) :
    atS V (resize T c M) = resize (atS Z T) h M := by
  have he : atS (resize F c h) (lin h) = atS (lin c) F := by
    rw [ins hv.low,lin,map_mul,toC,toX,resize,← mul_assoc,←map_mul,
      mul_inv_cancel₀ hh,map_one,one_mul]
  have hm : atS (resize F c h) (resize (atS Z T) h M) = resize T c M := by
    rw [show resize (atS Z T) h M = C M⁻¹ * atS (lin h) (atS Z T) from rfl,ins hv.low,map_mul,toC,←ins,compose (low_lin h) hv.low,he,
      ←compose hz.low (low_lin c),hz.returned]
    rfl
  rw [←hm,compose hv.low hv.low',hv.out]
  exact X_subst _

theorem scaled_coeff {F Z V : Ser} {c h : ℝ} (hz : Undo F Z) (hh : h ≠ 0)
    (hv : Undo (resize F c h) V) (T : Ser) (M : ℝ) (n : ℕ) :
    coeff n (atS V (resize T c M)) = coeff n (atS Z T) * h^n / M := by
  rw [change_var hz hh hv,size_at]

#print axioms size_at
#print axioms change_var
#print axioms scaled_coeff
end
end E68.Lane
