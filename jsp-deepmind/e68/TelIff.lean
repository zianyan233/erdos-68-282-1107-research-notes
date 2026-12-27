import TelGate
import Mathlib.NumberTheory.DiophantineApproximation.Basic

namespace E68.Telescope
open E68.Hyper Filter
noncomputable section
set_option maxHeartbeats 830000

theorem interval_mul {x c : ℝ} (hp : 0 < x) (hx : x < 1/8) (hc : 0 < c) :
    ∃ k : ℕ, 0 < k ∧ c < k*x ∧ k*x < c+1/8 := by
  let j := ⌊c/x⌋₊
  have hl : (j:ℝ)*x ≤ c := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hh : c < ((j:ℝ)+1)*x := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  refine ⟨j+1,by omega,?_⟩
  rw [Nat.cast_add,Nat.cast_one]
  constructor <;> linarith

theorem middle {x : ℝ} (hi : Irrational x) :
    ∃ a : ℕ, 0 < a ∧ ∃ u : ℤ, 1/4 < (a:ℝ)*x-u ∧ (a:ℝ)*x-u < 3/8 := by
  obtain ⟨k,hk,_,hh⟩ := Real.exists_nat_abs_mul_sub_round_le x (by decide : 0 < 9)
  let v := round ((k:ℝ)*x)
  have h : |(k:ℝ)*x-v| < 1/8 := hh.trans_lt (by norm_num)
  have he : (k:ℝ)*x ≠ v := (hi.natCast_mul hk.ne').ne_int _
  rw [abs_lt] at h
  rcases lt_or_gt_of_ne he with hn|hn
  · obtain ⟨a,ha,h1,h2⟩ := interval_mul (sub_pos.mpr hn) (by linarith) (by norm_num : (0:ℝ) < 5/8)
    refine ⟨a*k,by positivity,a*v-1,?_⟩
    push_cast
    constructor <;> linarith
  · obtain ⟨a,ha,h1,h2⟩ := interval_mul (sub_pos.mpr hn) h.2 (by norm_num : (0:ℝ) < 1/4)
    refine ⟨a*k,by positivity,a*v,?_⟩
    push_cast
    constructor <;> linarith

theorem erdos68_iff_gate :
    Irrational (∑' n : ℕ, 1 / ((n+2).factorial - 1 : ℝ)) ↔
    ∀ q : ℕ, 0 < q → ∃ M D : ℕ, q ∣ M ∧ ∃ u : ℤ, Gate D M u := by
  change Irrational S ↔ _
  constructor
  · intro hi q hq
    obtain ⟨a,_,u,h1,h2⟩ := middle (hi.natCast_mul hq.ne')
    rw [← mul_assoc,← Nat.cast_mul] at h1 h2
    obtain ⟨D,hD⟩ := (gate_eventually h1 h2).exists
    exact ⟨a*q,D,dvd_mul_left _ _,u,hD⟩
  · rintro h ⟨q,hq⟩
    obtain ⟨M,D,⟨k,hk⟩,u,hg⟩ := h _ q.den_pos
    obtain ⟨hl,hu⟩ := gate_sound hg
    have hh : (M:ℝ)*S = (↑(q.num*k:ℤ):ℝ) := by
      have hp : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
      rw [hk,← hq,Rat.cast_def]
      push_cast;field_simp
    rw [hh] at hl hu
    have hl' : (0:ℤ) < q.num*k-u := by exact_mod_cast hl
    have hu' : q.num*k-u < 1 := by exact_mod_cast hu
    omega

end
#print axioms middle
#print axioms erdos68_iff_gate
end E68.Telescope
