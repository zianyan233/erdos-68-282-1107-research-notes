import FrontWindow
import DiffLayers

namespace E68.Front
open E68.Differences
noncomputable section
set_option maxHeartbeats 1450000

/-- 东北角：所有 n' ≥ n，所有 t' ≥ t，来源是 1/(n'!−1) 的几何展开。 -/
def corner (X : ℝ) (n t : ℕ) := X * resid (n-1) (t-1)

theorem layer_hi {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    layer t (n-1) ≤ 2 / (n.factorial:ℝ)^t := by
  have h := r_bound ht (n-1)
  rw [r_eq ht] at h
  rw [le_div_iff₀ (by positivity),mul_comm]
  have he : (n.factorial:ℝ)^t = ((n-1).factorial:ℝ)^t * (↑(n-1:ℕ)+1:ℝ)^t := by
    rw [←mul_pow]
    congr 1
    conv => lhs; rw [←Nat.sub_add_cancel hn,Nat.factorial_succ]
    push_cast
    ring
  rw [he,mul_right_comm]
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (↑(n-1:ℕ)+1:ℝ)^t)).trans ?_
  rw [one_div,inv_pow,mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]

theorem tail_hi {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    resid (n-1) t ≤ 4 / (n.factorial:ℝ)^(t+1) := by
  have hr := (res_le (by omega : 1 ≤ n-1) (t+1)).2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hr
  rw [res_step (by omega : 1 ≤ n-1)]
  refine (add_le_add (layer_hi (by omega : 1 ≤ n) (by omega : 1 ≤ t+1)) hr).trans ?_
  apply le_of_eq
  ring

theorem bound_corner {X : ℝ} {n t : ℕ} (hx : 0 ≤ X) (hn : 2 ≤ n) (ht : 1 ≤ t) :
    |corner X n t - point X n t| ≤
      point X n t * (2 / ((n:ℝ)+1)^t + 4 / (n.factorial:ℝ)) := by
  have he : corner X n t - point X n t = X * (layer t n + resid (n-1) t) := by
    rw [corner,point,res_step (by omega : 1 ≤ n-1) (t-1),Nat.sub_add_cancel ht,
        layer_step ht,Nat.sub_add_cancel (by omega : 1 ≤ n)]
    ring
  rw [he,abs_of_nonneg]
  · have h1 := r_bound ht n
    rw [r_eq ht] at h1
    have h2 := tail_hi hn t
    have hl : layer t n ≤ (1 / (n.factorial:ℝ)^t) * (2 / ((n:ℝ)+1)^t) := by
      rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm,div_eq_mul_inv,←inv_pow]
      simpa only [one_div] using h1
    refine (mul_le_mul_of_nonneg_left (add_le_add hl h2) hx).trans ?_
    rw [point,pow_succ];apply le_of_eq;ring
  · have hp := (res_le (by omega : 1 ≤ n-1) t).1
    have hj : 0 ≤ layer t n := by unfold layer;apply tsum_nonneg;intro i;positivity
    positivity

end
#print axioms bound_corner
end E68.Front
