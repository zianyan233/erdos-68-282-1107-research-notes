import FrameSize

namespace E68.Frame
open E68.Differences E68.Hyper Finset
noncomputable section
set_option maxHeartbeats 1350000

theorem Euler_zero {k : ℕ} (hk : 1 ≤ k) :
    I k 0 - 2 = layer k 1 := by
  have h := tail_I hk 1 0
  have hz : (∑ m ∈ range (1+1), (m:ℝ)^0/(m.factorial:ℝ)^k) = 2 := by
    norm_num [sum_range_succ]
  rw [hz] at h
  rw [←h]
  unfold T layer
  apply tsum_congr
  intro t
  simp [term,atom,W,show t+2=1+(t+1) by omega]

theorem series (K : ℕ) :
    (∑' n : ℕ, 1 / (((n+2).factorial:ℝ)-1)) =
      (∑ i ∈ range K, (I (i+1) 0 - 2)) + resid 1 K := by
  have h : S = resid 1 0 := by
    rw [S,res_init]
    apply tsum_congr
    intro t;rw [show 1+(t+1)=t+2 by omega]
  change S = _
  rw [h,res_split (le_refl 1) K]
  congr 1
  exact sum_congr rfl (fun i _ => (Euler_zero (Nat.succ_pos _)).symm)

theorem narrow {q : ℚ} (hq : (q:ℝ) = ∑' n : ℕ, 1 / (((n+2).factorial:ℝ)-1))
    {k r : ℕ} (hk : 1 ≤ k) {a : Fin k → ℤ} {b z : ℤ} {B : ℝ}
    (hz : ∀ j, |(a j:ℝ)| ≤ B) (he : budget k r (q.den*B))
    (hs : |z*S + linear a b| < 1/(2*q.den*(k.factorial:ℝ)*(cost r (k*r+1):ℝ)^k)) :
    a = 0 ∧ (q.den:ℤ)*b = z*q.num := by
  change (q:ℝ) = S at hq
  let a' := fun j => (q.den:ℤ)*a j
  let b' := (q.den:ℤ)*b - z*q.num
  by_contra hu
  have ha : a' ≠ 0 ∨ b' ≠ 0 := by
    by_contra! hh
    apply hu
    refine ⟨?_,sub_eq_zero.mp hh.2⟩
    funext j
    have h1 : (q.den:ℤ)*a j = 0 := congrFun hh.1 j
    exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast q.den_pos.ne')
  have hg (j) : |(a' j:ℝ)| ≤ q.den*B := by
    simp only [a',Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg q.den : (0:ℝ) ≤ q.den)]
    exact mul_le_mul_of_nonneg_left (hz j) (by positivity)
  have hl := effective hk ha hg he
  have hq' : (q.den:ℝ)*S = q.num := by rw [←hq,E68.Transfer.clear]
  have hv : linear a' b' = (q.den:ℝ)*(z*S+linear a b) := by
    simp only [linear,a',b',Int.cast_mul,Int.cast_natCast,Int.cast_sub,mul_add,mul_sub,mul_sum]
    simp_rw [mul_assoc]
    linear_combination -(z:ℝ)*hq'
  rw [hv,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hl
  have hd : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  have hc := cost_pos r (k*r+1)
  rw [div_le_iff₀ (by positivity)] at hl
  rw [lt_div_iff₀ (by positivity)] at hs
  linarith

#print axioms Euler_zero
#print axioms series
#print axioms narrow
end
end E68.Frame
