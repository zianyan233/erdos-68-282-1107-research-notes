import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Finset
open scoped ArithmeticFunction

/-! BS：把有限区间上的前缀上界变成倒数加权上界，常数不依赖于秩。 -/
namespace Erdos1107.Short
noncomputable section

private theorem extend {x y M C : ℝ} (hx : 0 < x) (hy : x ≤ y) (hC : 0 ≤ C)
    (hM : M ≤ C*x) :
    M/x ≤ M/y + C*(Real.log y - Real.log x) := by
  have yp := hx.trans_le hy
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx yp)
  rw [Real.log_div hx.ne' yp.ne'] at h1
  have h2 : M/x - M/y ≤ C*(1-x/y) := by
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr hy)]
  linarith only [h2, mul_le_mul_of_nonneg_left h1 hC]

theorem partial_sums (S : Finset ℕ) (w : ℕ → ℝ) {a b C : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ C)
    (hS : ∀ x ∈ S, a ≤ (x:ℝ) ∧ (x:ℝ) ≤ b)
    (hf : ∀ x ∈ S, (∑ y ∈ S with y ≤ x, w y) ≤ C*x) :
    (∑ x ∈ S, w x / (x:ℝ)) ≤ (∑ x ∈ S, w x)/b + C*(Real.log b - Real.log a) := by
  induction S using Finset.induction_on_max generalizing b with
  | empty =>
    simpa using mul_nonneg hc (sub_nonneg.mpr (Real.log_le_log ha hab))
  | insert x S hl ih =>
    have h0 := hS x (mem_insert_self _ _)
    have hx := ha.trans_le h0.1
    have hn : x ∉ S := fun h => lt_irrefl _ (hl x h)
    have H := hf x (mem_insert_self _ _)
    rw [filter_eq_self.mpr] at H
    · have hp : ∀ t ∈ S, (∑ y ∈ S with y ≤ t, w y) ≤ C*t := by
        intro t ht
        simpa [filter_insert,not_le.mpr (hl t ht)] using hf t (mem_insert_of_mem ht)
      have hI := ih h0.1 (fun t ht => ⟨(hS t (mem_insert_of_mem ht)).1,
        Nat.cast_le.mpr (hl t ht).le⟩) hp
      have hE := extend hx h0.2 hc H
      rw [sum_insert hn,add_div] at hE
      rw [sum_insert hn,sum_insert hn]
      linarith only [hE,hI]
    · intro y hy
      rcases mem_insert.mp hy with rfl|h
      · exact le_rfl
      · exact (hl y h).le

theorem harmonic (S : Finset ℕ) (w : ℕ → ℝ) {C D : ℝ}
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hS : ∀ x ∈ S, 0 < x)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, Real.log y - Real.log x ≤ D)
    (hf : ∀ x ∈ S, (∑ y ∈ S with y ≤ x, w y) ≤ C*x) :
    (∑ x ∈ S, w x / (x:ℝ)) ≤ C*(1+D) := by
  by_cases ne : S.Nonempty
  · let a := S.min' ne
    let b := S.max' ne
    have hA : a ∈ S := min'_mem S ne
    have hB : b ∈ S := max'_mem S ne
    have ha : (0:ℝ) < a := by exact_mod_cast hS a hA
    have hb : (0:ℝ) < b := by exact_mod_cast hS b hB
    have h0 : ∀ y ∈ S, y ≤ b := fun y hy => le_max' S y hy
    have h1 := partial_sums S w ha (Nat.cast_le.mpr (h0 a hA)) hc
      (fun x hx => ⟨Nat.cast_le.mpr (min'_le S x hx),Nat.cast_le.mpr (h0 x hx)⟩) hf
    have h2 := hf b hB
    rw [filter_eq_self.mpr h0] at h2
    linarith only [h1,(div_le_iff₀ hb).mpr h2,
      mul_le_mul_of_nonneg_left (hdiam a hA b hB) hc]
  · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    exact mul_nonneg hc (by linarith only [hd])

#print axioms partial_sums
#print axioms harmonic
end
end Erdos1107.Short
