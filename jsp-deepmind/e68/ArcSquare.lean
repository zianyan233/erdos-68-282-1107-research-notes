import ArcIter
namespace E68.Arc
open Finset
noncomputable section
set_option maxHeartbeats 1500000

theorem square {P H k d B R : ℕ} {s : Finset ℕ} {a e : ℝ}
    (ha : 0 ≤ a) (hd : 0 < d) (hH : 4*rate d k ≤ H) (hp : H ≤ P)
    (hk : k*H ≤ P) (hr : 0 < R) (he : 2^k*e < 1)
    (hu : a * ((H*(2+k):ℕ):ℝ)^k / (P:ℝ)^(2+k) + 2^k*e < B)
    (hl : 2*(2^k*e) < R * a / (↑(3*P:ℕ):ℝ)^(3+k))
    (hb : rate d k * (B*R) ≤ P)
    (hs : s ⊆ range P) (hn : ∀ x ∈ s, Near (a / ((x:ℝ)+P)^2) e) :
    d*s.card ≤ P := by
  have hp' : 0 < P := by have := above d k;omega
  apply iter (f:=tide P a) hd hH hp hs (by simpa only [tide_eq] using hn)
  intro u hv l hw hL hT
  have ht : l.length * H ≤ P := hw ▸ hk
  apply le_trans _ hb
  apply Nat.mul_le_mul_left
  apply cells (f:=step l (tide P a)) hr he _ _ hT
  · intro x hx
    obtain ⟨h0,h1⟩ := tideTop ha hp' (mem_range.mp (hv hx)) hL ht
    rw [hw] at h1
    exact ⟨h0,lt_of_le_of_lt (add_le_add_left h1 _) hu⟩
  intro x _ y hy hxy hR
  have hh := tideGap ha hp' hxy (mem_range.mp (hv hy)) hL ht
  rw [hw] at hh
  exact lt_of_lt_of_le hl (le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hR) ha) (by positivity)) hh)

theorem jump {P J a x : ℕ} (hp : 0 < P)
    (hm : ∃ z : ℕ, a ≤ (x+P)^2*z ∧ (x+P)^2*z ≤ a+P*J) :
    Near ((a:ℝ) / ((x:ℝ)+P)^2) ((J:ℝ)/P) := by
  obtain ⟨z,h1,h2⟩ := hm
  have h1' : (a:ℝ) ≤ ((x:ℝ)+P)^2*z := by exact_mod_cast h1
  have h2' : ((x:ℝ)+P)^2*z ≤ a+(P:ℝ)*J := by exact_mod_cast h2
  have h3 : (P:ℝ)*P ≤ ((x:ℝ)+P)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) x]
  refine ⟨z,?_⟩
  push_cast
  constructor
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α:=ℝ) J),
      mul_le_mul_of_nonneg_right h2' (Nat.cast_nonneg (α:=ℝ) P)]
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact h1'

#print axioms square
#print axioms jump
end
end E68.Arc
