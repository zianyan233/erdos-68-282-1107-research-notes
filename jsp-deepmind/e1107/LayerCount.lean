import LayerGrowth
/-! BB：各切片质量、尾差配对、大小层的总能量。 -/
noncomputable section
namespace Erdos1107.Layer
open Finset
variable {G : Type*} [AddCommGroup G] [Fintype G]

def W (B : Finset G) (w : G → ℝ) (u : G) := ∑ b ∈ B, w (u-b)
def corr (w : G → ℝ) (h : G) := ∑ t, w t * w (t+h)

theorem total (B : Finset G) (w : G → ℝ) :
    ∑ u, W B w u = #B * ∑ t, w t := by
  unfold W
  rw [sum_comm]
  have h (b : G) : (∑ u, w (u-b)) = ∑ t, w t := (Equiv.subRight b).sum_comp w
  simp_rw [h,sum_const,nsmul_eq_mul]

theorem energy (B : Finset G) (w : G → ℝ) :
    ∑ u, (W B w u)^2 = ∑ b ∈ B, ∑ c ∈ B, corr w (b-c) := by
  unfold W
  simp_rw [sq,sum_mul_sum]
  have h (b c : G) : (∑ u, w (u-b) * w (u-c)) = corr w (b-c) := by
    refine Fintype.sum_equiv (Equiv.subRight b) _ _ fun u => ?_
    change _ = w (u-b) * w (u-b+(b-c))
    rw [show u-b+(b-c) = u-c by abel]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun c _ => h b c

theorem flat (B : Finset G) (w : G → ℝ) (D H : ℝ) (d : corr w 0 ≤ D+H)
    (h : ∀ t, t ≠ 0 → corr w t ≤ H) :
    ∑ u, (W B w u)^2 ≤ #B * D + (#B:ℝ)^2 * H := by
  classical
  rw [energy]
  have e (b : G) (hb : b ∈ B) :
      ∑ c ∈ B, corr w (b-c) ≤ D + #B*H := by
    calc
      _ ≤ ∑ c ∈ B, ((if b = c then D else 0) + H) := by
        refine sum_le_sum fun c _ => ?_
        by_cases hc : b = c
        · rw [ite_eq_left hc,hc,sub_self]; exact d
        · rw [ite_eq_right hc,zero_add]; exact h _ (sub_ne_zero.mpr hc)
      _ = _ := by rw [sum_add_distrib]; simp [hb]
  refine (sum_le_sum e).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]; ring

theorem cut (B : Finset G) (w R : G → ℝ) (T a b : ℝ) (hw : ∀ x, 0 ≤ w x)
    (ht : 0 ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : ∀ u, ∑ m, (slice B w R u m)^2 ≤ a*(W B w u)^2)
    (hl : ∀ u, T ≤ W B w u → ∑ m, (slice B w R u m)^2 ≤ b*(W B w u)^2) :
    J B w R ≤ a*T*(#B * ∑ x, w x) + b*∑ u, (W B w u)^2 := by
  rw [← total, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  have hu : 0 ≤ W B w u := sum_nonneg fun _ _ => hw _
  rcases le_total T (W B w u) with h|h
  · exact (hl u h).trans (le_add_of_nonneg_left
      (mul_nonneg (mul_nonneg ha ht) hu))
  · exact (hs u).trans (le_add_of_le_of_nonneg
      (by rw [sq,← mul_assoc]; gcongr) (mul_nonneg hb (sq_nonneg _)))

#print axioms total
#print axioms energy
#print axioms flat
#print axioms cut
end Erdos1107.Layer
