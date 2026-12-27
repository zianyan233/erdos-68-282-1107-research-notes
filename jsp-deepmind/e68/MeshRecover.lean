import MeshWord
namespace E68.Mesh.Rule
open Polynomial Finset
noncomputable section
variable {α ι κ : Type} [DecidableEq α] [Fintype α] (g : Rule α)
variable {M h : ℕ} (s : Finset ι) (a : ι → Word α)

theorem force (n : α → ℕ)
    (hc : ∀ u i, i ≤ M → u = g.hi i ∨ u = g.lo i → i+1 ≤ n u)
    (ha : ∀ i ∈ s, high n (a i).l ≤ M)
    (hp : (∑ i ∈ s, markPure h (a i)) ≠ 0) :
    ∃ k, k ≤ M ∧ (∑ i ∈ s, g.subst M h (a i)).coeff k ≠ 0 := by
  let p : R := ∑ i ∈ s, g.mark M h (a i)
  have hd : (X:R)^(M+1) ∣ p - (∑ i ∈ s, g.subst M h (a i)) := by
    dsimp [p]
    rw [← sum_sub_distrib]
    exact dvd_sum fun i _ => g.subst_mod M h (a i)
  have hb : p.natDegree ≤ M := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    unfold mark
    split
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_C,zero_add]
      exact (g.read_cap M n hc _).trans (ha i hi)
    · simp
  by_contra! he
  have hz : p = 0 := by
    ext k
    by_cases hk : k ≤ M
    · have eq := X_pow_dvd_iff.mp hd k (by omega)
      simpa only [coeff_sub,he k hk,sub_zero,coeff_zero] using eq
    · rw [coeff_eq_zero_of_natDegree_lt (hb.trans_lt (by omega)),coeff_zero]
  apply hp
  have h0 := congrArg (eval (1:ℚ)) hz
  simpa [p,eval_finsetSum,markEval] using h0

/-- b 是以带符号基本对称坐标表示的输出齐次片。 -/
theorem lift_price (n : α → ℕ)
    (hc : ∀ u i, i ≤ M → u = g.hi i ∨ u = g.lo i → i+1 ≤ n u)
    (ha : ∀ i ∈ s, high n (a i).l ≤ M)
    (hp : (∑ i ∈ s, markPure h (a i)) ≠ 0)
    (b : Finset κ) (l : κ → List α) (c : κ → ℚ)
    (hb : ∀ i ∈ b, (l i).length = h)
    (he : (∑ i ∈ s, g.subst M h (a i)) =
           ∑ i ∈ b, C (c i) * g.read M (l i))
    (d : α → ℕ) (w : α → ℝ) (L : ℝ)
    (hd : ∀ u i, i ≤ M → u = g.hi i ∨ u = g.lo i → d u ≤ i)
    (hw : ∀ u, w u ≤ (9/10:ℝ) * d u + L) :
    ∃ i ∈ b, c i ≠ 0 ∧ cost w (l i) ≤ (9/10:ℝ)*M + L*h := by
  obtain ⟨k,hk,hf⟩ := g.force s a n hc ha hp
  rw [he,finsetSum_coeff] at hf
  obtain ⟨i,hi,hn⟩ := exists_ne_zero_of_sum_ne_zero hf
  have hdi : low d (l i) ≤ k := by
    by_contra! ht
    exact hn (X_pow_dvd_iff.mp (dvd_mul_of_dvd_right
      (g.read_floor M d hd (l i)) (C (c i))) k ht)
  refine ⟨i,hi,fun h0 => hn (by simp [h0]),?_⟩
  have e := cost_estimate d w L hw (l i)
  rw [hb i hi] at e
  have hm : (low d (l i) : ℝ) ≤ M := by exact_mod_cast (hdi.trans hk)
  linarith

#print axioms force
#print axioms lift_price
end
end E68.Mesh.Rule
