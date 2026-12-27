import BinCount
import Mathlib.Data.Nat.Choose.Vandermonde

namespace E68.Bins
open Finset
noncomputable section
set_option maxHeartbeats 900000

def moment {T : ℕ} (q : Fin (T+1) → ℤ) (h : ℕ) :=
  ∑ j, q j * (j.val.choose h:ℤ)

theorem nonvanish {T : ℕ} {q : Fin (T+1) → ℤ} (hq : ∃ j, q j ≠ 0) :
    ∃ h ≤ T, moment q h ≠ 0 := by
  let s := univ.filter (fun j => q j ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨j,hj⟩ := hq
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let i := s.max' hs
  have hi : q i ≠ 0 := (mem_filter.mp (s.max'_mem hs)).2
  refine ⟨i.val,by omega,?_⟩
  unfold moment
  rw [sum_eq_single i,Nat.choose_self,Nat.cast_one,mul_one]
  · exact hi
  · intro j _ hji
    by_cases h : q j = 0
    · rw [h,zero_mul]
    · have hj : j ≤ i := le_max' s j (mem_filter.mpr ⟨mem_univ _,h⟩)
      have hlt : j.val < i.val := show j < i from lt_of_le_of_ne hj hji
      rw [Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero,mul_zero]
  · simp

def First {T : ℕ} (q : Fin (T+1) → ℤ) (h : ℕ) : Prop :=
  h ≤ T ∧ moment q h ≠ 0 ∧ ∀ i < h, moment q i = 0

theorem first {T : ℕ} {q : Fin (T+1) → ℤ} (hq : ∃ j, q j ≠ 0) :
    ∃ h, First q h := by
  classical
  have he := nonvanish hq
  refine ⟨Nat.find he,(Nat.find_spec he).1,(Nat.find_spec he).2,?_⟩
  intro i hi
  exact not_not.mp (fun h => Nat.find_min he hi ⟨by have := (Nat.find_spec he).1;omega,h⟩)

/-- 首个非零 Taylor 系数在任意整次幂平移下不变。 -/
theorem translate {T h : ℕ} {q : Fin (T+1) → ℤ} (hf : First q h) (r : ℕ) :
    ∑ j, q j * ((j.val+r).choose h:ℤ) = moment q h := by
  have hc (j : Fin (T+1)) :
      ((j.val+r).choose h:ℤ) = ∑ i ∈ range (h+1),
        (j.val.choose i:ℤ)*r.choose (h-i) := by
    rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    push_cast; rfl
  simp only [hc,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul]
  change ∑ i ∈ range (h+1), moment q i * (r.choose (h-i):ℤ) = _
  rw [sum_range_succ]
  have hz : ∑ i ∈ range h, moment q i * (r.choose (h-i):ℤ) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [hf.2.2 _ (mem_range.mp hi),zero_mul]
  simp [hz]

def conv {T : ℕ} (q : Fin (T+1) → ℤ) (f : ℕ → ℝ) (L t : ℕ) : ℝ :=
  ∑ j, (q j:ℝ)*(if j.val ≤ t ∧ t-j.val ≤ L then f (t-j.val) else 0)

theorem slice {T L h : ℕ} (j : Fin (T+1)) (f : ℕ → ℝ) (c : ℤ) :
    ∑ t ∈ range (T+L+1), (t.choose h:ℝ) *
      ((c:ℝ)*(if j.val ≤ t ∧ t-j.val ≤ L then f (t-j.val) else 0)) =
    ∑ r ∈ range (L+1), ((j.val+r).choose h:ℝ) * ((c:ℝ)*f r) := by
  let F (t : ℕ) := (t.choose h:ℝ) *
    ((c:ℝ)*(if j.val ≤ t ∧ t-j.val ≤ L then f (t-j.val) else 0))
  change ∑ t ∈ range (T+L+1), F t = _
  have he : T+L+1 = j.val + ((L+1)+(T-j.val)) := by omega
  rw [he,sum_range_add,sum_range_add]
  have hz : ∑ t ∈ range j.val, F t = 0 := by
    apply sum_eq_zero
    intro t ht
    have := mem_range.mp ht
    simp [F,show ¬ j.val ≤ t by omega]
  have hz' : ∑ t ∈ range (T-j.val), F (j.val+(L+1+t)) = 0 := by
    apply sum_eq_zero
    intro t _
    unfold F;rw [ite_eq_right (by omega),mul_zero,mul_zero]
  rw [hz,hz',zero_add,add_zero]
  apply sum_congr rfl
  intro r hr
  have := mem_range.mp hr
  unfold F;rw [ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem weighted {T L h : ℕ} {q : Fin (T+1) → ℤ} (hf : First q h) (f : ℕ → ℝ) :
    ∑ t ∈ range (T+L+1), (t.choose h:ℝ)*conv q f L t =
      (moment q h:ℝ) * ∑ r ∈ range (L+1), f r := by
  simp only [conv,mul_sum]
  rw [sum_comm]
  simp only [slice]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [← translate hf r]
  push_cast
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  ring

end
#print axioms first
#print axioms translate
#print axioms weighted
end E68.Bins
