import TelError

namespace E68.Telescope
open Filter Finset E68.Hyper
noncomputable section
set_option maxHeartbeats 1100000

def Z (D M : ℕ) (u : ℤ) := top (coeff (data M u)) D M
def B (D M : ℕ) (u : ℤ) : ℤ := ((M:ℤ)+|u|)*3^D
def Gate (D M : ℕ) (u : ℤ) : Prop :=
    2 ≤ D ∧ M+2 ≤ D.factorial ∧ B D M u < Z D M u ∧
    4*(Z D M u+B D M u) ≤ (D.factorial:ℤ)

theorem high_phase {D M : ℕ} (hd : 2 ≤ D) (hm : M+2 ≤ D.factorial) (u : ℤ) :
    HasSum (fun n => cost (build (coeff (data M u)) D M) (n+D)) (phase M-u) := by
  let f := data M u
  let p := build (coeff f) D M
  have hs := (build_sum (coeff f) D M).sub (data_sum M u)
  have hz : ∑ n ∈ range D, (cost p n-cost f n) = 0 := by
    apply sum_eq_zero
    intro n hn
    rw [cost,cost,show p n = f n from build_eq f (mem_range.mp hn) M,sub_self]
  have he : ∀ n ≥ D, cost f n = 0 := by
    intro n hn
    have hl := Nat.factorial_le hn
    obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
    simp [cost,f,data,cut,Nat.div_eq_of_lt (by omega : M < (k+2).factorial-1)]
  have h := (hasSum_nat_add_iff' D).mpr hs
  change HasSum (fun n => cost p (n+D)-cost f (n+D))
    (E*M-(E*M-(phase M-u))-∑ n ∈ range D, (cost p n-cost f n)) at h
  rw [hz,sub_zero,sub_sub_cancel] at h
  exact h.congr_fun fun n => by rw [he _ (by omega),sub_zero]

theorem squeeze {D M : ℕ} (hd : 2 ≤ D) (hm : M+2 ≤ D.factorial) (u : ℤ) :
    (↑(Z D M u-B D M u:ℤ):ℝ)*(E/D.factorial) ≤ phase M-u ∧
    phase M-u ≤ (↑(Z D M u+B D M u:ℤ):ℝ)*(E/D.factorial) := by
  have hs := high_phase hd hm u
  have hl := (high_col D).mul_left (↑(Z D M u-B D M u:ℤ):ℝ)
  have hu := (high_col D).mul_left (↑(Z D M u+B D M u:ℤ):ℝ)
  constructor
  · apply hasSum_le _ hl hs
    intro n
    rw [col,cost,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hh := (abs_le.mp (size (data_bound M u) (by omega : D ≤ n+D))).1
    have he : (Z D M u-B D M u)*((n+D).choose D:ℤ) ≤ build (coeff (data M u)) D M (n+D) := by
      unfold Z B build;linarith only [hh]
    exact_mod_cast he
  · apply hasSum_le _ hs hu
    intro n
    rw [col,cost,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hh := (abs_le.mp (size (data_bound M u) (by omega : D ≤ n+D))).2
    have he : build (coeff (data M u)) D M (n+D) ≤ (Z D M u+B D M u)*((n+D).choose D:ℤ) := by
      unfold Z B build;linarith only [hh]
    exact_mod_cast he

theorem gate_sound {D M : ℕ} {u : ℤ} (hg : Gate D M u) :
    0 < (M:ℝ)*S-u ∧ (M:ℝ)*S-u < 1 := by
  obtain ⟨h1,h2,h3,h4⟩ := hg
  obtain ⟨hl,hu⟩ := squeeze h1 h2 u
  have h5 : 0 < (↑(Z D M u-B D M u:ℤ):ℝ) := by exact_mod_cast sub_pos.mpr h3
  have h6 : (↑(Z D M u+B D M u:ℤ):ℝ) ≤ D.factorial/4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4),mul_comm]
    exact_mod_cast h4
  have hp : 0 < E/D.factorial := div_pos E_pos (by positivity)
  have h7 : (D.factorial:ℝ)/4 * (E/D.factorial) = E/4 := by field_simp
  have ha := (mul_pos h5 hp).trans_le hl
  have hb := hu.trans ((mul_le_mul_of_nonneg_right h6 hp.le).trans_eq h7)
  constructor <;> linarith [phase_bound M,E_bounds.2]

theorem gate_eventually {M : ℕ} {u : ℤ} (ha : 1/4 < (M:ℝ)*S-u) (hb : (M:ℝ)*S-u < 3/8) :
    ∀ᶠ D : ℕ in atTop, Gate D M u := by
  have ht : Tendsto (fun D => (B D M u:ℝ)*(E/D.factorial)) atTop (nhds 0) := by
    have he := (Real.summable_pow_div_factorial 3).tendsto_atTop_zero.const_mul
      ((↑((M:ℤ)+|u|):ℝ)*E)
    rw [mul_zero] at he
    refine he.congr' (Eventually.of_forall ?_)
    intro D
    dsimp [B]
    rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat];ring
  obtain ⟨hc,hd⟩ := phase_bound M
  have hm : 0 < phase M-u := by linarith
  filter_upwards [ht.eventually_lt_const (by linarith : (0:ℝ) < (phase M-u)/2),
    ht.eventually_lt_const (by norm_num : (0:ℝ)<1/16),
    eventually_ge_atTop 2, factorial_tendsto_atTop.eventually (eventually_ge_atTop (M+2))]
    with D h1 h2 h3 h4
  obtain ⟨hl,hu⟩ := squeeze h3 h4 u
  rw [Int.cast_sub] at hl
  rw [Int.cast_add] at hu
  have hp : 0 < E/D.factorial := div_pos E_pos (by positivity)
  refine ⟨h3,h4,?_,?_⟩
  · have hh : (B D M u:ℝ) < Z D M u := by
      apply lt_of_mul_lt_mul_right _ hp.le
      linarith only [hu,h1]
    exact_mod_cast hh
  · have hh : (4:ℝ)*(Z D M u+B D M u:ℝ) ≤ D.factorial := by
      apply le_of_mul_le_mul_right _ hp
      rw [show (D.factorial:ℝ)*(E/D.factorial) = E by field_simp]
      linarith only [E_bounds.1,hl,hb,hc,h2]
    exact_mod_cast hh

end
#print axioms squeeze
#print axioms gate_sound
#print axioms gate_eventually
end E68.Telescope
