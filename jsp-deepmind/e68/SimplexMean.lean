import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! 抽取 q 个变量设为同一个 X，其余置零。按 q 的多项式插值。 -/
namespace E68.Simplex
open Finset Polynomial
noncomputable section

variable {L : ℕ}
abbrev Slice (L : ℕ) := Finset (Fin L)
abbrev R := Polynomial ℚ

def share (B : Slice L) : R :=
  descPochhammer ℚ B.card * C (L.descFactorial B.card : ℚ)⁻¹

theorem share_bound (B : Slice L) : (share B).natDegree ≤ B.card := by
  refine natDegree_mul_le.trans ?_
  simp [descPochhammer_natDegree]

theorem share_zero (B : Slice L) :
    (share B).coeff 0 = if B = ∅ then 1 else 0 := by
  by_cases h : B = ∅
  · subst B
    simp [share]
  · rw [ite_eq_right h, coeff_zero_eq_eval_zero, share, eval_mul]
    have e := descPochhammer_eval_eq_descFactorial ℚ 0 B.card
    have h0 : 0 < B.card := Finset.card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr h0, Nat.cast_zero] at e
    rw [e,zero_mul]

def group (L q : ℕ) : Finset (Slice L) :=
  powersetCard q univ

theorem share_count (B : Slice L) (q : ℕ) :
    (L.choose q : ℚ) * (share B).eval (q : ℚ) =
    ((group L q).filter (B ⊆ ·)).card := by
  have hB : B.card ≤ L := by simpa using card_le_univ B
  rw [share,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial]
  by_cases h : B.card ≤ q
  · unfold group
    rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) h,card_univ,Fintype.card_fin]
    have hn : (L.descFactorial B.card : ℚ) ≠ 0 := by
      exact_mod_cast (fun e : L.descFactorial B.card = 0 => (not_lt_of_ge hB) (Nat.descFactorial_eq_zero_iff_lt.mp e))
    rw [← mul_assoc, ← div_eq_mul_inv, div_eq_iff hn]
    norm_cast
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
    calc
      _ = (L.choose q * q.choose B.card) * B.card.factorial := by ac_rfl
      _ = _ := by rw [Nat.choose_mul h]; ac_rfl
  · have ee : (group L q).filter (B ⊆ ·) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro A hA
      obtain ⟨ha,hb⟩ := mem_filter.mp hA
      exact h ((card_le_card hb).trans_eq (mem_powersetCard.mp ha).2)
    simp [ee,Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp h)]

theorem interpolate (P : R) (h : P.natDegree ≤ L)
    (hP : ∀ q : ℕ, q ≤ L → (L.choose q : ℚ) * P.eval (q : ℚ) = 0) : P = 0 := by
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    (f := fun i : Fin (L+1) => (i.val:ℚ)) ?_ ?_ ?_
  · intro i j hij
    apply Fin.ext
    change (i.val : ℚ) = (j.val : ℚ) at hij
    exact_mod_cast hij
  · intro i
    have hq : i.val ≤ L := Nat.le_of_lt_succ i.isLt
    have hn : (L.choose i.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hq).ne'
    exact (mul_eq_zero.mp (hP _ hq)).resolve_left hn
  · simpa using Nat.lt_succ_of_le h

#print axioms share_count
#print axioms interpolate
end
end E68.Simplex
