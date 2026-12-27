import SailBase
namespace E68.Sail
open E68.Prism E68.Coupled Polynomial
noncomputable section
set_option maxHeartbeats 1500000

theorem Ddvd {l : ℕ} {f : Poly} (hf : X^l ∣ f) : X^l ∣ D f := by
  obtain ⟨g,rfl⟩ := hf
  rw [Dmul,Dpow]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_right _ _)

theorem cramer_dvd {l : ℕ} {x w y : V} (hy : eval 0 y.1 ≠ 0)
    (hx : X^l ∣ dot x y) (hw : X^l ∣ dot w y) : X^l ∣ det x w := by
  have hh : X^l ∣ y.1*det x w := by
    rw [show y.1*det x w = w.2*dot x y-x.2*dot w y by unfold det dot;ring]
    exact dvd_sub (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hw _)
  apply prime_X.pow_dvd_of_dvd_mul_left l _ hh
  rwa [X_dvd_iff,coeff_zero_eq_eval_zero]

variable {N h r l : ℕ} {x y : V}
theorem short {s : Poly} (h₁ : r<h) (h₂ : r<N) (hx : cap r x) (hne : x≠0)
    (hm : isMode (L h) (T N h-X) s y) (hy : eval 0 y.1 ≠ 0)
    (hd : X^l ∣ dot x y) : l ≤ 2*r+1 := by
  let w := rise (L h) (T N h-X) x
  have hw : X^l ∣ dot w y := by
    rw [show w=rise (L h) (T N h-X) x from rfl,response hm]
    exact dvd_add (Ddvd hd) (dvd_mul_of_dvd_right hd _)
  have hdet : det x w ≠ 0 := orbit_det (p_hit h₁ hx hne) (q_hit h₂ hx hne)
    0 (by rw [zero_smul,add_zero])
  have he := natDegree_le_of_dvd (cramer_dvd hy hd hw) hdet
  rw [natDegree_X_pow] at he
  have ht : (T N h-X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by rw [T,natDegree_C,natDegree_X];decide)
  exact he.trans ((hx.det_le (hx.rise_le (Ldeg h) ht)).trans (by omega))

theorem short_P (h₁ : r<h) (h₂ : r<N) (hx : cap r x) (hne : x≠0)
    (hd : X^l ∣ dot x (p N h)) : l ≤ 2*r+1 :=
  short h₁ h₂ hx hne (p_mode N h) (rawNZ N h) hd

theorem short_Q (h₁ : r<h) (h₂ : r<N) (hx : cap r x) (hne : x≠0)
    (hd : X^l ∣ dot x (q N h)) : l ≤ 2*r+1 :=
  short h₁ h₂ hx hne (q_mode N h) (by rw [q];simp only [flip_zero];exact rawNZ h N) hd

end
#print axioms short_P
#print axioms short_Q
end E68.Sail
