import DiffScale
namespace E68.Differences
open Nat Finset E68.Hyper
noncomputable section
set_option maxHeartbeats 900000

def termR (m k t : ℕ) : ℝ :=
  1 / ((((m+(t+1)).factorial:ℝ)^k) * (((m+(t+1)).factorial:ℝ)-1))
def resid (m k : ℕ) : ℝ := ∑' t, termR m k t

theorem below {m : ℕ} (hm : 1 ≤ m) (k t : ℕ) :
    0 < termR m k t ∧
    termR m k t ≤ (1 / (((m+1).factorial:ℝ)^k)) *
      (1 / (((m+(t+1)).factorial:ℝ)-1)) := by
  have h2 : (2:ℝ) ≤ ((m+(t+1)).factorial:ℝ) := by
    exact_mod_cast (le_trans (by omega : 2 ≤ m+(t+1)) (Nat.self_le_factorial _))
  have hp : 0 < ((m+(t+1)).factorial:ℝ)-1 := by linarith
  unfold termR
  constructor
  · positivity
  · rw [one_div_mul_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    apply mul_le_mul_of_nonneg_right _ hp.le
    exact_mod_cast Nat.pow_le_pow_left (Nat.factorial_le (by omega : m+1 ≤ m+(t+1))) _

theorem shifted {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun t : ℕ => 1 / (((m+(t+1)).factorial:ℝ)-1)) := by
  have hs := (hasSum_nat_add_iff' (m-1)).mpr originalSummable.hasSum
  refine hs.summable.congr ?_
  intro t
  rw [show t+(m-1)+2=m+(t+1) by omega]

theorem res_sum {m : ℕ} (hm : 1 ≤ m) (k : ℕ) : Summable (termR m k) :=
  ((shifted hm).mul_left (1 / (((m+1).factorial:ℝ)^k))).of_nonneg_of_le
    (fun t => (below hm k t).1.le) (fun t => (below hm k t).2)

theorem res_init (m : ℕ) :
    resid m 0 = ∑' t : ℕ, 1 / (((m+(t+1)).factorial:ℝ)-1) := by
  simp [resid, termR]

theorem res_le {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    0 < resid m k ∧ resid m k ≤ 1/(((m+1).factorial:ℝ)^k) * 2 := by
  have hs := res_sum hm k
  refine ⟨hs.tsum_pos (fun t => (below hm k t).1.le) 0 (below hm k 0).1, ?_⟩
  have hp := ((shifted hm).hasSum.mul_left (1/(((m+1).factorial:ℝ)^k)))
  apply le_trans (hs.tsum_le_tsum (fun t => (below hm k t).2) hp.summable)
  rw [hp.tsum_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply le_trans ((shifted hm).tsum_le_tsum _ hg.summable)
  · rw [hg.tsum_eq]; norm_num
  · intro t
    rw [div_pow, one_pow]
    apply one_div_le_one_div_of_le (by positivity)
    rw [le_sub_iff_add_le]
    exact_mod_cast (factorialLower t).trans
      (Nat.factorial_le (by omega : t+2 ≤ m+(t+1)))

theorem res_step {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    resid m k = layer (k+1) m + resid m (k+1) := by
  unfold resid layer
  apply HasSum.tsum_eq
  apply ((sum_layer (Nat.succ_pos k) m).hasSum.add (res_sum hm (k+1)).hasSum).congr_fun
  intro t
  have h2 : (2:ℝ) ≤ ((m+(t+1)).factorial:ℝ) := by
    exact_mod_cast (le_trans (by omega : 2 ≤ m+(t+1)) (Nat.self_le_factorial _))
  have hp : 0 < ((m+(t+1)).factorial:ℝ)-1 := by linarith
  unfold termR
  rw [pow_succ]
  field_simp
  ring

theorem res_split {m : ℕ} (hm : 1 ≤ m) (K : ℕ) :
    resid m 0 = (∑ j ∈ range K, layer (j+1) m) + resid m K := by
  induction K with
  | zero => simp
  | succ K ih => rw [ih, res_step hm K, sum_range_succ, add_assoc]

theorem clear_initial {m : ℕ} (hm : 1 ≤ m) (b : ℕ) :
    ∃ z : ℤ, ((b*W m:ℕ):ℝ)*S = z + ((b*W m:ℕ):ℝ)*resid m 0 := by
  let f := fun t : ℕ => 1 / (((t+2).factorial:ℝ)-1)
  have hs : HasSum f S := originalSummable.hasSum
  have he : resid m 0 = S - ∑ t ∈ range (m-1), f t := by
    rw [res_init]
    apply HasSum.tsum_eq
    apply ((hasSum_nat_add_iff' (m-1)).mpr hs).congr_fun
    intro t
    unfold f
    rw [show t+(m-1)+2=m+(t+1) by omega]
  let U := ∑ t ∈ range (m-1), (b*W m)/((t+2).factorial-1)
  have hu : (U:ℝ) = ((b*W m:ℕ):ℝ) * ∑ t ∈ range (m-1), f t := by
    unfold U
    rw [Nat.cast_sum, mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have hd : (t+2).factorial-1 ∣ b*W m := dvd_mul_of_dvd_right
      (paid (by omega) (by have := mem_range.mp ht; omega)) _
    have ht2 := Nat.self_le_factorial (t+2)
    have hne : (↑((t+2).factorial-1:ℕ):ℝ) ≠ 0 := by
      exact_mod_cast (by omega : (t+2).factorial-1 ≠ 0)
    rw [Nat.cast_div hd hne, Nat.cast_sub (by omega), Nat.cast_one]
    unfold f; ring
  refine ⟨U,?_⟩
  rw [Int.cast_natCast, hu, he]
  ring
end
#print axioms clear_initial
#print axioms res_split
#print axioms res_le
end E68.Differences
