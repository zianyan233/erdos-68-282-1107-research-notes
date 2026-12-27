import TelMass

namespace E68.Telescope
open Finset Filter
noncomputable section
set_option maxHeartbeats 1100000

theorem high_col (D : ℕ) : HasSum (fun n => col D (n+D)) (E/D.factorial) := by
  have h := (hasSum_nat_add_iff' D).mpr (col_sum D)
  have hz : ∑ n ∈ range D, col D n = 0 := by
    refine sum_eq_zero fun n hn => ?_
    simp [col,Nat.choose_eq_zero_of_lt (mem_range.mp hn)]
  rwa [hz,sub_zero] at h

theorem height {f : ℕ → ℤ} {B : ℤ} (hf : ∀ n, |f n| ≤ B) {M D : ℕ}
    (hh : (2:ℝ)*B*3^D*(E/D.factorial) < E*M - ∑ n ∈ range D, cost f n) :
    B*3^D < top (coeff f) D M := by
  by_contra! ht
  let p := build (coeff f) D M
  have he : ∑ n ∈ range D, cost p n = ∑ n ∈ range D, cost f n := by
    apply sum_congr rfl
    intro n hn
    rw [cost,cost,show p n = f n from build_eq f (mem_range.mp hn) M]
  have hu := (hasSum_nat_add_iff' D).mpr (build_sum (coeff f) D M)
  change HasSum (fun n => cost p (n+D)) (E*M-∑ n ∈ range D, cost p n) at hu
  rw [he] at hu
  refine not_le.mpr hh (hasSum_le ?_ hu ((high_col D).mul_left ((2:ℝ)*B*3^D)))
  intro n
  have hb := (le_abs_self _).trans (size hf (show D ≤ n+D by omega))
  have hm := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℤ) ((n+D).choose D))
  have hp : p (n+D) ≤ 2*B*3^D*((n+D).choose D:ℤ) := by
    unfold p build;linarith only [hb,hm]
  rw [cost,col,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hp

theorem positive_tail {f : ℕ → ℤ} {B : ℤ} (hf : ∀ n, |f n| ≤ B) {M D : ℕ}
    (hh : (2:ℝ)*B*3^D*(E/D.factorial) < E*M - ∑ n ∈ range D, cost f n)
    {n : ℕ} (hn : D ≤ n) : 0 < build (coeff f) D M n := by
  have ht := height hf hh
  have hp : 0 < (n.choose D:ℤ) := by exact_mod_cast Nat.choose_pos hn
  have h1 := mul_lt_mul_of_pos_right ht hp
  have h2 := (abs_le.mp (size hf hn)).1
  rw [build]
  linarith only [h1,h2]

theorem eventually_high {f : ℕ → ℤ} {B : ℤ} (hf : ∀ n, |f n| ≤ B) {M : ℕ} {y : ℝ}
    (hs : HasSum (cost f) y) (hy : y < E*M) :
    ∀ᶠ D : ℕ in atTop, ∀ n ≥ D, 0 < build (coeff f) D M n := by
  have ha : Tendsto (fun D : ℕ => (2:ℝ)*B*3^D*(E/D.factorial)) atTop (nhds 0) := by
    have he := (Real.summable_pow_div_factorial 3).tendsto_atTop_zero.const_mul ((2:ℝ)*B*E)
    rw [mul_zero] at he
    refine he.congr' (Eventually.of_forall ?_)
    intro D;dsimp;ring
  have hb := (hs.tendsto_sum_nat).const_sub (E*M)
  filter_upwards [ha.eventually_lt_const (show 0 < (E*M-y)/2 by linarith),
    hb.eventually_const_lt (show (E*M-y)/2 < E*M-y by linarith)] with D h1 h2 n hn
  exact positive_tail (M:=M) hf (h1.trans h2) hn

end
#print axioms height
#print axioms positive_tail
#print axioms eventually_high
end E68.Telescope
