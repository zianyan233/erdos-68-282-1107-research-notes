import Local
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! AG：无条件有限转换。解析计数渐近、局部能量数值都不在文件中假设为公理。 -/
namespace Erdos1107
open Finset

/-- 反射所需的二矩阈值。零项补齐不改变任何一矩或二矩。 -/
lemma support_moment {S : Finset ℕ} {R : ℕ → ℝ} {a b : ℕ}
    (h : (a:ℝ) * (∑ m ∈ S, R m ^ 2) < b * (∑ m ∈ S, R m) ^ 2) :
    a < b * (S.filter fun m => R m ≠ 0).card := by
  classical
  let T := S.filter fun m => R m ≠ 0
  have e : (∑ m ∈ T, R m) = ∑ m ∈ S, R m := sum_filter_ne_zero S
  have e' : (∑ m ∈ T, R m ^ 2) = ∑ m ∈ S, R m ^ 2 := by
    apply sum_filter_of_ne
    intro m _ hne hz
    exact hne (by simp [hz])
  have bound := T.sum_mul_sq_le_sq_mul_sq (fun _ => (1:ℝ)) R
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, e, e'] at bound
  have h' := h.trans_le (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg b))
  rw [← mul_assoc, ← Nat.cast_mul] at h'
  exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right h' (sum_nonneg fun _ _ => sq_nonneg _))

/-- 在 [0,n] 反射：不需要 n 偶、支撑无零或项互异。 -/
lemma reflect_count {n : ℕ} {T : Finset ℕ} (h : T ⊆ range (n+1)) :
    2*T.card ≤ n+1+(T ∩ T.image (fun x => n-x)).card := by
  have hm : ∀ m ∈ T, m ≤ n := fun m hm => Nat.le_of_lt_succ (mem_range.mp (h hm))
  have hc : (T.image fun x => n-x).card = T.card := by
    apply card_image_of_injOn
    intro a ha b hb h'
    have := hm a ha
    have := hm b hb
    dsimp at h'
    omega
  have hu : T ∪ T.image (fun x => n-x) ⊆ range (n+1) := by
    intro a ha
    rcases mem_union.mp ha with h'|h'
    · exact h h'
    obtain ⟨b,_,rfl⟩ := mem_image.mp h'
    exact mem_range.mpr (by omega)
  have hle := card_le_card hu
  rw [card_range] at hle
  have hi := card_union_add_card_inter T (T.image fun x => n-x)
  omega

def FullTriple (m : ℕ) : Prop :=
  ∃ L : List ℕ, L.length = 3 ∧ (∀ x ∈ L, 0 < x ∧ Nat.Full 3 x) ∧ L.sum = m

/-- N 个候选中至少 51% 命中的有限反射结论。仅给出六项，不是原四项。 -/
theorem six_moment {n : ℕ} (R : ℕ → ℝ) (hn : 50 ≤ n)
    (hr : ∀ m ≤ n, R m ≠ 0 → FullTriple m)
    (h : 51 * (n : ℝ) * (∑ m ∈ range (n+1), R m ^ 2) <
         100 * (∑ m ∈ range (n+1), R m) ^ 2) :
    ∃ U : Finset ℕ, 2*n < 100*(U.card+1) ∧ U.Nonempty ∧
      ∀ m ∈ U, ∃ L K : List ℕ, L.length = 3 ∧ K.length = 3 ∧
        (∀ x ∈ L ++ K, 0 < x ∧ Nat.Full 3 x) ∧ L.sum = m ∧ (L ++ K).sum = n := by
  classical
  let T := (range (n+1)).filter fun m => R m ≠ 0
  have hT : 51*n < 100*T.card := by
    apply support_moment (S:=range (n+1)) (R:=R)
    push_cast
    exact h
  let U := T ∩ T.image (fun x => n-x)
  have hu : 2*T.card ≤ n+1+U.card := reflect_count (filter_subset _ _)
  have hu' : 2*n < 100*(U.card+1) := by omega
  refine ⟨U,hu',card_pos.mp (by omega),?_⟩
  intro m hm
  obtain ⟨hm0,him⟩ := mem_inter.mp hm
  obtain ⟨b,hb0,rfl⟩ := mem_image.mp him
  obtain ⟨hb,hbr⟩ := mem_filter.mp hb0
  obtain ⟨_,hmr⟩ := mem_filter.mp hm0
  have hb' := Nat.le_of_lt_succ (mem_range.mp hb)
  obtain ⟨L,hL,fL,sL⟩ := hr (n-b) (Nat.sub_le _ _) hmr
  obtain ⟨K,hK,fK,sK⟩ := hr b hb' hbr
  refine ⟨L,K,hL,hK,?_,sL,?_⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (fL x) (fK x)
  · rw [List.sum_append,sL,sK,Nat.sub_add_cancel hb']

#print axioms support_moment
#print axioms reflect_count
#print axioms six_moment
end Erdos1107
