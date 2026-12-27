import PhaseDecode

namespace E68.Phase
open Finset E68.Hyper E68.Differences
noncomputable section
set_option maxHeartbeats 1350000

theorem diagonal {m : ℕ} {B : ℝ} {p q : ℤ} (hm : 2 ≤ m) (hq : 0 < q)
    (hs : (q:ℝ)*(∑' i : ℕ,1 / (((i+2).factorial:ℝ)-1)) = p)
    (hb : (q:ℝ) ≤ B) (ha : 8 * cap m * B^2 ≤ base m) (K : ℕ) :
    lock (x m) (H m:ℝ) B (base m) K q (fun _ => q) p := by
  have h0 : (0:ℝ) < q := by exact_mod_cast hq
  have hB : 0 < B := h0.trans_le hb
  have hA : 0 < base m := by linarith [base_large hm]
  have hC : 0 < cap m := by linarith [cap_one m]
  have he : (q:ℝ)*H m + mix (x m) K (fun _ => q) - p = -(q:ℝ)*y m K := by
    change (q:ℝ)*S = p at hs
    rw [split_x hm K] at hs
    rw [mix,←mul_sum]
    linear_combination hs
  refine ⟨by rwa [abs_of_pos h0],fun _ _ => by rwa [abs_of_pos h0],?_⟩
  rw [he,abs_mul,abs_neg,abs_of_pos h0,abs_of_pos ((y_tape hm).pos _)]
  refine (mul_le_mul hb ((y_tape hm).high K) ((y_tape hm).pos _).le hB.le).trans ?_
  rw [pow_succ]
  field_simp
  linarith only [ha]

theorem rigid {m K : ℕ} {B : ℝ} {p q a z : ℤ} {b : ℕ → ℤ}
    (hm : 2 ≤ m) (hq : 0 < q)
    (hs : (q:ℝ)*(∑' i : ℕ,1 / (((i+2).factorial:ℝ)-1)) = p)
    (hb : (q:ℝ) ≤ B) (ha : 8 * cap m * B^2 ≤ base m)
    (hr : lock (x m) (H m:ℝ) B (base m) K a b z) :
    q*z = a*p ∧ ∀ i < K, b i = a := by
  have hB := le_trans (show (1:ℝ) ≤ q by exact_mod_cast (show (1:ℤ) ≤ q from hq)) hb
  obtain ⟨he,hi⟩ := directed (x_tape hm) hB ha hr (diagonal hm hq hs hb ha K)
  refine ⟨he,?_⟩
  intro i hi'
  exact mul_left_cancel₀ hq.ne' ((hi i hi').trans (mul_comm a q))

end
#print axioms diagonal
#print axioms rigid
end E68.Phase
