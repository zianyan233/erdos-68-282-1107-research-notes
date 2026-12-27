import CoupledMinor
namespace E68.Coupled
open Matrix Finset Polynomial
noncomputable section
set_option maxHeartbeats 1500000
variable {ι : Type} {r : ℕ}

def cross (U : Fin r → Row ι) (J : Fin r → ι) (Q : Row ι) (i : Fin r) :
    Matrix (Fin r) (Fin r) Poly :=
  Matrix.of (fun a b => ((Fin.cons Q U : Fin (r+1) → Row ι) (i.succ.succAbove a)) (J b))

theorem good.clear {U : Fin r → Row ι} {J : Fin r → ι} {Q : Row ι} (h : good U J Q) :
    ∃ c : Fin r → Poly, (cut U J).det • Q = ∑ i, c i • U i := by
  refine ⟨fun i => -((-1:Poly)^i.succ.val * (cross U J Q i).det),?_⟩
  funext a
  have h1 := h a
  have hz : (aug U J Q a).submatrix (0:Fin (r+1)).succAbove Fin.succ = cut U J := by
    ext i j : 1
    simp [aug,cut]
  have hs (i : Fin r) :
      (aug U J Q a).submatrix i.succ.succAbove Fin.succ = cross U J Q i := by
    ext a b : 1
    simp [aug,cut,cross]
  rw [det_succ_column_zero,Fin.sum_univ_succ,hz] at h1
  simp only [hs,Fin.val_zero,pow_zero,one_mul] at h1
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,neg_mul,sum_neg_distrib]
  rw [mul_comm]
  apply eq_neg_of_add_eq_zero_left
  have ha : aug U J Q a 0 0 = Q a := by simp [aug,cut]
  have hb (i : Fin r) : aug U J Q a i.succ 0 = U i a := by simp [aug,cut]
  simp only [ha,hb] at h1
  conv_lhs =>
    arg 2
    enter [2,i]
    rw [mul_right_comm]
  exact h1

#print axioms good.clear
end
end E68.Coupled
