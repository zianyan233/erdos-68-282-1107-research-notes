import MeshTerm
import Mathlib.Basic.Real.Basic
namespace E68.Mesh
open Polynomial Finset
noncomputable section
variable {M h : ℕ} {ι : Type} (s : Finset ι) (a : ι → Tm)

def evalSum (M h : ℕ) : R := ∑ i ∈ s, full M h (a i)
def testSum (h : ℕ) : R := ∑ i ∈ s, base h (a i)

theorem detect (ha : ∀ i ∈ s, (a i).w + (a i).r ≤ M)
    (hp : (∑ i ∈ s, pureTerm h (a i)) ≠ 0) :
    ∃ k, k ≤ M ∧ (evalSum s a M h).coeff k ≠ 0 := by
  have hc : (X:R)^(M+1) ∣ testSum s a h - evalSum s a M h := by
    rw [testSum,evalSum,← sum_sub_distrib]
    exact dvd_sum fun i _ => full_congr (a i)
  have hb : (testSum s a h).natDegree ≤ M :=
    natDegree_sum_le_of_forall_le s _ fun i hi => (base_deg _).trans (ha i hi)
  by_contra! he
  have hz : testSum s a h = 0 := by
    ext k
    by_cases hk : k ≤ M
    · have eq := X_pow_dvd_iff.mp hc k (by omega)
      simpa [coeff_sub,he k hk] using eq
    · rw [coeff_eq_zero_of_natDegree_lt (hb.trans_lt (by omega)),coeff_zero]
  apply hp
  have h0 := congrArg (eval (1:ℚ)) hz
  simpa [testSum,eval_finsetSum,base_one] using h0

/-- 不预先固定用什么原像表达 G。回推的每项具有真实的实数代价。 -/
theorem observed {κ : Type} (b : Finset κ) (v : κ → R)
    (d : κ → ℕ) (price : κ → ℝ) (L H : ℝ)
    (ha : ∀ i ∈ s, (a i).w + (a i).r ≤ M)
    (hp : (∑ i ∈ s, pureTerm h (a i)) ≠ 0)
    (he : evalSum s a M h = ∑ i ∈ b, v i)
    (hv : ∀ i ∈ b, X^(d i) ∣ v i)
    (hc : ∀ i ∈ b, d i ≤ M → price i ≤ H + L * h) :
    ∃ i ∈ b, v i ≠ 0 ∧ price i ≤ H + L * h := by
  obtain ⟨k,hk,hf⟩ := detect s a ha hp
  rw [he,finsetSum_coeff] at hf
  obtain ⟨i,hi,hn⟩ := exists_ne_zero_of_sum_ne_zero hf
  have hdi : d i ≤ k := by
    by_contra! ht
    exact hn (X_pow_dvd_iff.mp (hv i hi) k ht)
  exact ⟨i,hi,fun h0 => hn (h0 ▸ coeff_zero _),hc i hi (hdi.trans hk)⟩

#print axioms detect
#print axioms observed
end
end E68.Mesh
