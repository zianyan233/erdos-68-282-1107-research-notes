import QuadRate
namespace E68.Quad
open E68.Differences E68.Hyper Filter Finset
noncomputable section
set_option maxHeartbeats 1050000

theorem c_original {i : ℕ} (hi : 1 ≤ i) :
    c i = ((i.factorial:ℝ)-1)*
      ((∑' j : ℕ, 1 / ((j+2).factorial - 1 : ℝ)) -
        ∑ j ∈ range (i-1), 1 / ((j+2).factorial - 1 : ℝ)) := by
  unfold c
  rw [res_init]
  congr 1
  apply HasSum.tsum_eq
  apply ((hasSum_nat_add_iff' (i-1)).mpr originalSummable.hasSum).congr_fun
  intro t
  rw [show t+(i-1)+2=i+(t+1) by omega]

theorem positive {i h : ℕ} (hi : 70 ≤ i+1) (hh : 64*h ≤ (i+1)*(i+1)) :
    0 < Δ h c i := by
  have ht : 4*h ≤ (i+1)*(i+1) := by omega
  have hn : 1 ≤ i+1 := by omega
  have hi' : (69:ℝ) ≤ i := by exact_mod_cast (show 69 ≤ i by omega)
  have hf : F (i+1) h ≤ f (i+1) := by
    apply cone_le (u:=f)
    intro j hj p hp
    exact (F_bound (by omega : 1 ≤ j) ((show 4*p ≤ (i+1)*(i+1) by omega).trans
      (Nat.mul_le_mul hj hj))).1.le
  have hu : Δ h J i ≤ 2*f (i+1) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (i:ℝ)+1)
    have h1 := J_upper (by omega : 10 ≤ i+1) ht
    have h2 : (i:ℝ)+4 ≤ 2*((i:ℝ)+1) := by linarith
    nlinarith only [h1, mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (i:ℝ)+4),
                    mul_le_mul_of_nonneg_right h2 (by unfold f; positivity : 0 ≤ f (i+1))]
  have hs := scale_gap hi hh
  rw [sq, Nat.factorial_succ i,Nat.cast_mul,← mul_assoc] at hs
  have hc : 2*((i:ℝ)+h+2)^(i+1) < (↑i.factorial:ℝ)*(i+1).factorial := by
    rw [Nat.factorial_succ i,Nat.cast_mul]
    push_cast at hs ⊢
    rw [show (i:ℝ)+1+h+1=i+h+2 by ring] at hs
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (i:ℝ)+1)
    linarith only [hs]
  have hr : 2 * f (i+1) < R i h := by
    unfold f
    rw [←mul_div_assoc,mul_one,div_lt_iff₀ (by positivity)]
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ ((i:ℝ)+h+2)^(i+1))
    nlinarith only [hc,mul_le_mul_of_nonneg_right (R_lower i h)
      (Nat.cast_nonneg (α:=ℝ) (i+1).factorial)]
  rw [J_sub] at hu
  unfold R at hr
  linarith

theorem negative {i h : ℕ} (hi : 10 ≤ i+1) (hh : 4*h ≤ (i+1)*(i+1))
    (hg : 4*(h:ℝ)*((i+1).factorial:ℝ)^2 < (3/5:ℝ)^(i+1) * (h:ℝ)^(i+1)) :
    Δ h c i < 0 := by
  have hp : 0 < h := by
    by_contra! hn
    rw [show h=0 by omega] at hg
    simp at hg
  have hu := R_upper i h
  have hf := F_rate (by omega : 1 ≤ i+1) hh
  have he : (i.factorial:ℝ) ≤ (i+1).factorial := by
    exact_mod_cast Nat.factorial_le (show i ≤ i+1 by omega)
  have hl : 2*R i h < F (i+1) h := by
    apply lt_of_mul_lt_mul_left _ (by positivity :
      0 ≤ (h:ℝ)^(i+1) * (i+1).factorial)
    have hb : (h:ℝ)^i * R i h ≤ 2*(i+1).factorial := by linarith
    have ht := mul_le_mul_of_nonneg_right hb
      (by positivity : (0:ℝ) ≤ 2*h*(i+1).factorial)
    have hx := mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ (h:ℝ)^(i+1))
    rw [pow_succ (h:ℝ)] at hg hx ⊢
    nlinarith only [hg,ht,hx]
  have hi' : (9:ℝ) ≤ i := by exact_mod_cast (show 9 ≤ i by omega)
  have hq : F (i+1) h ≤ 2*Δ h J i := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (i:ℝ)+1)
    have h1 := J_lower (by omega : 1 ≤ i) hh
    have h2 : (i:ℝ)+1 ≤ 2*(i-1) := by linarith
    nlinarith only [h1, mul_le_mul_of_nonneg_right h2 (F_bound (by omega : 1 ≤ i+1) hh).1.le]
  rw [J_sub] at hq
  unfold R at hl
  linarith

theorem quadratic :
    ∀ᶠ i : ℕ in atTop,
      (∀ h, 64*h ≤ (i+1)*(i+1) → 0 < Δ h c i) ∧
      Δ ((i+1)*(i+1)/4) c i < 0 ∧
      (∀ h t, h < t → 4*t ≤ (i+1)*(i+1) → Δ h c i ≤ 0 → Δ t c i < 0) := by
  filter_upwards [eventually_ge_atTop 70, (tendsto_add_atTop_nat 1).eventually scale_top]
    with i hi ht
  have hs : 100 ≤ (i+1)*(i+1) := by nlinarith
  refine ⟨fun h hh => positive (by omega) hh,negative (by omega) (by omega)
    (ht _ (by omega) (by omega)),?_⟩
  intro h t hlt hh hc
  induction t, hlt using Nat.le_induction with
  | base => exact switch (by omega) (by omega) hc
  | succ t _ ih => exact switch (by omega) (by omega) (ih (by omega)).le

end
#print axioms c_original
#print axioms positive
#print axioms negative
#print axioms quadratic
end E68.Quad
