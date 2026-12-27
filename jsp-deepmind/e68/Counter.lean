import CounterStep
namespace E68.Counter
open Nat Filter Topology Finset E68.Hyper
noncomputable section

variable (m : ℕ) (P : ℕ → ℕ) (x : ℝ)

def rem : ℕ → ℝ
| 0 => x
| t+1 => rem t - diff (t+m) (P (t+m)) (digit (t+m) (P (t+m)) (rem t))

def chosen (t : ℕ) : ℕ := digit (t+m) (P (t+m)) (rem m P x t)
def drift (t : ℕ) : ℝ := diff (t+m) (P (t+m)) (chosen m P x t)

theorem chosen_le (t : ℕ) : chosen m P x t ≤ cap (t+m) := Nat.findGreatest_le _

variable {m P x}
theorem invariant (hm : 12 ≤ m) (hp : ∀ n ≥ m, P n ≤ n)
    (hP : Monotone P) (h0 : 0 ≤ x) (h1 : x ≤ rad m (P m)) (t : ℕ) :
    0 ≤ rem m P x t ∧ rem m P x t ≤ rad (t+m) (P (t+m)) := by
  induction t with
  | zero => simpa only [rem, zero_add] using And.intro h0 h1
  | succ t ih =>
    rw [rem, show t.succ+m=t+m+1 by omega]
    exact step (by omega : 12 ≤ t+m) (hp _ (by omega))
      (hP (Nat.le_succ _)) ih.1 ih.2

theorem small {n p : ℕ} (hn : 12 ≤ n) (hp : p ≤ n) : rad n p ≤ (n:ℝ)⁻¹ := by
  have hu : p * cap n * n ≤ n.factorial := by
    apply le_trans _ (large hn)
    apply le_trans (Nat.mul_le_mul_right n (Nat.mul_le_mul_right (cap n) hp))
    unfold cap
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
    ring_nf
    omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [rad, ← one_div, div_le_div_iff₀ (by positivity) hn', one_mul, sq]
  exact_mod_cast le_trans hu (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))

theorem sum_drift (hm : 12 ≤ m) (hp : ∀ n ≥ m, P n ≤ n)
    (hP : Monotone P) (h0 : 0 ≤ x) (h1 : x ≤ rad m (P m)) :
    HasSum (drift m P x) x := by
  have inv := invariant hm hp hP h0 h1
  have ht : Tendsto (fun t : ℕ => (↑(t+m):ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat m))
  have hr : Tendsto (rem m P x) atTop (𝓝 0) := squeeze_zero'
    (Eventually.of_forall fun t => (inv t).1)
    (Eventually.of_forall fun t => (inv t).2.trans (small (by omega) (hp _ (by omega)))) ht
  have hs : ∀ t : ℕ, ∑ i ∈ range t, drift m P x i = x - rem m P x t := by
    intro t
    induction t with
    | zero => simp [rem]
    | succ t ih =>
      rw [Finset.sum_range_succ, ih, rem]
      unfold drift chosen
      ring
  have hd : ∀ t : ℕ, 0 ≤ drift m P x t :=
    fun t => diff_nonneg (by omega : 12 ≤ t+m) (hp _ (by omega)) (chosen_le m P x t)
  rw [hasSum_iff_tendsto_nat_of_nonneg hd]
  simp only [hs]
  simpa only [sub_zero] using (tendsto_const_nhds (x:=x)).sub hr

def companion (P J : ℕ → ℕ) (n : ℕ) : ℝ :=
  1 / (((n+2).factorial:ℝ) - 1 - (P (n+2):ℝ)*J (n+2))

theorem cover (hm : 12 ≤ m) (hp : ∀ n ≥ m, P n ≤ n)
    (hP : Monotone P) {y : ℝ} (h0 : S ≤ y) (h1 : y ≤ S + rad m (P m)) :
    ∃ J : ℕ → ℕ, (∀ n < m, J n = 0) ∧ (∀ n, J n ≤ cap n) ∧
      HasSum (companion P J) y := by
  let J : ℕ → ℕ := fun n => if n < m then 0 else chosen m P (y-S) (n-m)
  have hj : ∀ n < m, J n = 0 := fun n hn => by simp [J, hn]
  refine ⟨J, hj, ?_, ?_⟩
  · intro n
    by_cases hn : n < m
    · rw [hj n hn]; exact Nat.zero_le _
    · simp only [J, ite_eq_right hn]
      simpa only [Nat.sub_add_cancel (le_of_not_gt hn)] using chosen_le m P (y-S) (n-m)
  · let f : ℕ → ℝ := fun n => 1 / (((n+2).factorial:ℝ)-1)
    have ho : HasSum f S := originalSummable.hasSum
    have hs := (hasSum_nat_add_iff' (m-2)).mpr ho
    have hd := sum_drift hm hp hP (sub_nonneg.mpr h0) (show y-S ≤ rad m (P m) by linarith)
    have he : ∑ i ∈ range (m-2), companion P J i = ∑ i ∈ range (m-2), f i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [companion, f, hj (i+2) (by have := mem_range.mp hi; omega)]
    apply (hasSum_nat_add_iff' (m-2)).mp
    rw [he, show y - ∑ i ∈ range (m-2), f i =
        S - ∑ i ∈ range (m-2), f i + (y-S) by ring]
    apply (hs.add hd).congr_fun
    intro n
    simp only [companion, f, drift, diff, show n+(m-2)+2=n+m by omega]
    rw [show J (n+m) = chosen m P (y-S) n by simp [J]]
    ring

theorem rational_companion (hm : 12 ≤ m) (hp : ∀ n ≥ m, P n ≤ n)
    (hP : Monotone P) (hmP : 0 < P m) :
    ∃ (q : ℚ) (J : ℕ → ℕ), S < (q:ℝ) ∧ (∀ n < m, J n = 0) ∧
      (∀ n, J n ≤ n^2+1) ∧ HasSum (companion P J) (q:ℝ) := by
  have h : 0 < rad m (P m) := by unfold rad cap; positivity
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show S < S+rad m (P m) by linarith)
  obtain ⟨J,hj,hb,hs⟩ := cover hm hp hP hq.le hq'.le
  exact ⟨q,J,hq,hj,hb,hs⟩
end
#print axioms sum_drift
#print axioms cover
#print axioms rational_companion
end E68.Counter
