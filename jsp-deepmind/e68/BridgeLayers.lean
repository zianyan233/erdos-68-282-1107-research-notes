import TransUnit
import TransSharp
namespace E68.Bridge
open E68.Quad E68.Differences
noncomputable section
set_option maxHeartbeats 1050000

def gap (n k : ℕ) : ℝ :=
  (n.factorial:ℝ)^(k+1)*(resid n k - n.factorial * resid n (k+1))

theorem gap_start {n : ℕ} (hn : 1 ≤ n) :
    gap n 0 = n.factorial * (r 1 n - c n) := by
  rw [gap,c,r_eq (by decide),res_step hn 0]
  simp only [zero_add,pow_one]
  ring

theorem gap_step {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    gap n k = r (k+1) n - r (k+2) n + gap n (k+1)/n.factorial := by
  have h₁ : layer (k+1) n = resid n k - resid n (k+1) := by
    exact eq_sub_of_add_eq (res_step hn k).symm
  have h₂ : layer (k+2) n = resid n (k+1) - resid n (k+2) := by
    exact eq_sub_of_add_eq (res_step hn (k+1)).symm
  rw [r_eq (by omega),r_eq (by omega),h₁,h₂,gap,gap,pow_succ (n.factorial:ℝ) (k+1)]
  field_simp
  ring

theorem scaled_res {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    n.factorial * resid n (k+1) ≤ resid n k ∧ resid n k ≤ 2 * layer (k+1) n := by
  have hx (t : ℕ) : 2 ≤ ((n+(t+1)).factorial:ℝ) := by
    exact_mod_cast (le_trans (by omega : 2 ≤ n+(t+1)) (Nat.self_le_factorial _))
  unfold resid layer
  constructor
  · rw [←tsum_mul_left]
    apply ((res_sum hn (k+1)).mul_left (n.factorial:ℝ)).tsum_le_tsum _ (res_sum hn k)
    intro t
    have he : 0 < ((n+(t+1)).factorial:ℝ)-1 := by linarith [hx t]
    have hg : (n.factorial:ℝ) ≤ (n+(t+1)).factorial := by
      exact_mod_cast Nat.factorial_le (by omega : n ≤ n+(t+1))
    unfold termR
    rw [pow_succ]
    field_simp
    exact hg
  · rw [←tsum_mul_left]
    apply (res_sum hn k).tsum_le_tsum _ ((sum_layer (Nat.succ_pos k) n).mul_left 2)
    intro t
    have he : 0 < ((n+(t+1)).factorial:ℝ)-1 := by linarith [hx t]
    unfold termR
    rw [pow_succ]
    field_simp
    linarith [hx t]

theorem gap_bounds {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    0 ≤ gap n k ∧ gap n k ≤ 4 := by
  obtain ⟨ha,hb⟩ := scaled_res hn k
  rw [gap]
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr ha),?_⟩
  have hh := (res_le hn (k+1)).1
  have hm := (sub_le_self (resid n k)
    (mul_nonneg (Nat.cast_nonneg n.factorial) hh.le)).trans hb
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (n.factorial:ℝ)^(k+1))).trans ?_
  rw [mul_left_comm,←r_eq (Nat.succ_pos k)]
  have hp : 1/((n:ℝ)+1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have ht := (r_bound (Nat.succ_pos k) n).trans (mul_le_mul_of_nonneg_left
    (pow_le_one₀ (by positivity) hp (n:=k.succ)) (by norm_num))
  linarith only [ht]

theorem offset {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ n.factorial * (r 1 n - c n) - (r 1 n - r 2 n) ∧
    n.factorial * (r 1 n - c n) - (r 1 n - r 2 n) ≤ 4/(n.factorial:ℝ) := by
  rw [←gap_start hn,gap_step hn 0,zero_add,show 0+2=2 by rfl,add_sub_cancel_left]
  exact ⟨div_nonneg (gap_bounds hn 1).1 (by positivity),
    div_le_div_of_nonneg_right (gap_bounds hn 1).2 (by positivity)⟩

end
#print axioms gap_start
#print axioms gap_step
#print axioms gap_bounds
#print axioms offset
end E68.Bridge
