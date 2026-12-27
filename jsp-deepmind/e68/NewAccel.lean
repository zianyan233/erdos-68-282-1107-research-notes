import NewCost
namespace E68.Newton
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 750000

def z (s : ℕ) := cost s (basis s)
def bterm (s j : ℕ) := a s*|value (basis s) j| / a j ^ (s+1)
def digit (s : ℕ) := ∑' j, bterm s j
def B (s : ℕ) : ℝ := ∏ j ∈ range s, gap j

theorem Bpos (s : ℕ) : 0 < B s := prod_pos (fun j _ => gap_pos j)
theorem Bstep (s : ℕ) : B (s+1) = B s*gap s := prod_range_succ _ _

theorem start : z 0 = (∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)) := by
  unfold z cost
  apply tsum_congr
  intro j
  simp [w, basis,value, a, gap,node]

theorem z_bounds (s : ℕ) : 0 < z s ∧ z s < 2/gap s := by
  obtain ⟨hp,hq⟩ := cost_basis (le_refl s)
  refine ⟨hp,hq.trans_le ?_⟩
  have hu := (w_main (le_refl s) (le_refl s)).2
  rw [Nat.sub_self, pow_zero,one_mul] at hu
  simpa only [← mul_div_assoc, mul_one] using (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))

theorem combined (s j : ℕ) :
    bterm s j = gap s * w s (basis s) j + w (s+1) (basis (s+1)) j := by
  by_cases hj : j < s
  · rw [w_prev hj, w_prev (show j < s+1 by omega)]
    simp [bterm,value,basis_root hj]
  have he : value (basis (s+1)) j = value (basis s) j * (a j - a s) := by
    unfold value a
    rw [basis_step,eval_mul,eval_sub,eval_X,eval_C]
    push_cast
    rfl
  have ha := a_pos j
  have hg : 0 < a j-1 := gap_pos j
  unfold bterm w
  rw [he,abs_mul, abs_of_nonneg (sub_nonneg.mpr (a_mono.monotone (by omega))),pow_succ]
  unfold gap
  field_simp
  ring

theorem digit_sum (s : ℕ) : HasSum (bterm s) (gap s * z s + z (s+1)) := by
  have h1 := w_sum (P:=basis s) (D:=s) (basis_deg s).le
  have h2 := w_sum (P:=basis (s+1)) (D:=s+1) (basis_deg _).le
  apply ((h1.hasSum.mul_left (gap s)).add h2.hasSum).congr_fun
  exact combined s

theorem acceleration (N : ℕ) :
    (∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)) =
    ∑ j ∈ range N, (-1:ℝ)^j * digit j / B (j+1) + (-1:ℝ)^N * z N / B N := by
  induction N with
  | zero => simp [B,start]
  | succ n ih =>
    have hg := gap_pos n
    have hb := Bpos n
    rw [ih,sum_range_succ]
    unfold digit
    rw [(digit_sum n).tsum_eq,Bstep,pow_succ]
    field_simp
    ring

end
#print axioms digit_sum
#print axioms acceleration
#print axioms z_bounds
end E68.Newton
