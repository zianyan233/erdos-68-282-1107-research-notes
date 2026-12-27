import SlideSystem
import Mathlib.Data.Nat.Choose.Multinomial
namespace E68.Slide
open Finset E68.Coupled
noncomputable section
set_option maxHeartbeats 1500000

theorem multi_bound {α : Type} [Fintype α] (f : α → ℕ) :
    Nat.multinomial univ f ≤ (Fintype.card α)^(∑ i, f i) := by
  classical
  have h := Finset.sum_pow_eq_sum_piAntidiag (univ : Finset α) (fun _ => (1:ℕ)) (∑ i, f i)
  simp only [sum_const,card_univ,smul_eq_mul,mul_one,one_pow,prod_const_one,Nat.cast_id] at h
  rw [h]
  exact single_le_sum (f:=Nat.multinomial univ) (fun _ _ => Nat.zero_le _)
    (mem_piAntidiag.mpr ⟨rfl,fun _ _ => mem_univ _⟩)

theorem split_count {k l t m : ℕ} (hl : l < k) (he : t + l = k*(m+1)) :
    ∃ g : ℕ, g ≤ k^t ∧
      (m.factorial^l * (m+1).factorial^(k-l))*g = t.factorial := by
  let α := Fin l ⊕ Fin (k-l)
  let f : α → ℕ := Sum.elim (fun _ => m) (fun _ => m+1)
  have hs : (∑ i, f i) = t := by
    rw [Fintype.sum_sum_type]
    simp only [f,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    rw [Nat.sub_mul]
    have h1 : l*(m+1) ≤ k*(m+1) := Nat.mul_le_mul_right _ hl.le
    nlinarith [Nat.sub_add_cancel h1]
  have hp : (∏ i, (f i).factorial) = m.factorial^l * (m+1).factorial^(k-l) := by
    rw [Fintype.prod_sum_type]
    simp [f]
  have hc : Fintype.card α = k := by
    simp only [α,Fintype.card_sum,Fintype.card_fin];omega
  refine ⟨Nat.multinomial univ f,?_,?_⟩
  · simpa only [hs,hc] using multi_bound f
  · rw [←hp,Nat.multinomial_spec,hs]

theorem atom_int {k l : ℕ} (hl : l < k) (t : ℕ) :
    ∃ g : ℕ, g ≤ k^t ∧ (t.factorial:ℚ) * atom k l t = g := by
  by_cases h : k ∣ t+l
  · obtain ⟨m,he⟩ := h
    cases m with
    | zero =>
      rw [mul_zero,Nat.add_eq_zero_iff] at he
      obtain ⟨rfl,rfl⟩ := he
      exact ⟨1,by simp,by simp [atom]⟩
    | succ m =>
      obtain ⟨g,hg,hf⟩ := split_count hl he
      refine ⟨g,hg,?_⟩
      rw [atom_plain (by omega) he,←hf]
      have hp : ((m+1).factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      rw [←mul_div_assoc,div_eq_iff (pow_ne_zero _ hp)]
      rw [show ((m+1).factorial:ℚ)^k = ((m+1).factorial:ℚ)^l *
        ((m+1).factorial:ℚ)^(k-l) by rw [←pow_add, Nat.add_sub_of_le hl.le]]
      rw [Nat.factorial_succ]
      push_cast
      rw [mul_pow,mul_pow]
      ring
  · exact ⟨0,Nat.zero_le _,by simp [atom,h]⟩

#print axioms multi_bound
#print axioms atom_int
end
end E68.Slide
