import CoupledDark
namespace E68.Coupled
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 1700000

variable {ι : Type} [Fintype ι] {S : Sys ι} {v : ι → ℚ} {Q : Row ι} {n : ℕ}

theorem dark.power (h : dark S v (((X - C (1:ℚ))^n : Poly) • Q) (n+1)) :
    test v Q = 0 := by
  induction n generalizing Q with
  | zero =>
    rw [pow_zero,one_smul] at h
    exact (dark_more.mp h).1
  | succ n ih =>
    have h1 := (dark_more.mp h).2
    let R := (X * C ((n:ℚ)+1)) • Q + (X-C (1:ℚ)) • flow S Q
    have he : flow S (((X - C (1:ℚ))^(n+1) : Poly) • Q) =
        ((X-C (1:ℚ))^n:Poly) • R := by
      rw [flow_scale,derivative_pow_succ,derivative_X_sub_C,pow_succ]
      unfold R
      funext j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he] at h1
    have hr := ih h1
    simp only [R,test_add,test_scale,eval_mul,eval_X,eval_sub,eval_C,sub_self,
      one_mul,zero_mul,add_zero] at hr
    exact (mul_eq_zero.mp hr).resolve_left (by positivity)

theorem dark.peel {f : Poly} {L D : ℕ} (hf : f ≠ 0)
    (ha : f.natDegree ≤ D) (he : (X:Poly)^L ∣ f)
    (h : dark S v (f • Q) (D-L+1)) : test v Q = 0 := by
  obtain ⟨g,hg⟩ := he
  have hn : g ≠ 0 := fun ht => hf (by rw [hg,ht,mul_zero])
  have hb : L + g.natDegree ≤ D := by
    rwa [hg,natDegree_mul (pow_ne_zero _ X_ne_zero) hn,natDegree_X_pow] at ha
  obtain ⟨a,hga,hna⟩ := g.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn 1
  have hle := natDegree_le_of_dvd (g.pow_rootMultiplicity_dvd 1) hn
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at hle
  have hx := h.smaller (show g.rootMultiplicity 1 + 1 ≤ D-L+1 by omega)
  have hid : f = (X-C (1:ℚ))^(g.rootMultiplicity 1) * (X^L*a) := by
    rw [hg,←mul_assoc,mul_comm _ ((X:Poly)^L),mul_assoc,←hga]
  rw [hid,mul_smul] at hx
  have hy := hx.power
  rw [test_scale,eval_mul,eval_pow,eval_X,one_pow,one_mul] at hy
  rw [dvd_iff_isRoot,IsRoot] at hna
  exact (mul_eq_zero.mp hy).resolve_left hna

#print axioms dark.power
#print axioms dark.peel
end
end E68.Coupled
