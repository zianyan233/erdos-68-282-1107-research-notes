import DiffTail
namespace E68.Differences
open Nat

/-- i 是差分里最小的下标，纸面使用 s=i+h。 -/
def B (k : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i.factorial^k
  | h+1, i => B k h (i+1) - B k h i

theorem B_le (k h i : ℕ) : B k h i ≤ (i+h).factorial^k := by
  induction h generalizing i with
  | zero => exact le_rfl
  | succ h ih =>
    rw [B, show i+(h+1)=i+1+h by omega]
    exact (Nat.sub_le _ _).trans (ih (i+1))

theorem B_loss (k h i : ℕ) :
    (i+h+1).factorial^k ≤ B k (h+1) i + (h+1)*(i+h).factorial^k := by
  induction h generalizing i with
  | zero =>
    simp only [B]
    simp only [zero_add, add_zero, one_mul]
    omega
  | succ h ih =>
    have hp := ih (i+1)
    rw [show i+1+h=i+h+1 by omega] at hp
    have hu := B_le k (h+1) i
    rw [show i+(h+1)=i+h+1 by omega] at hu
    rw [B, show i+(h+1)=i+h+1 by omega,
      Nat.add_mul (h+1) 1, one_mul]
    omega

theorem rate {k : ℕ} (hk : 1 ≤ k) (h i : ℕ) :
    (i+h+1) * (i+h).factorial^k ≤ (i+h+1).factorial^k := by
  rw [Nat.factorial_succ, mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)

theorem B_strict {k : ℕ} (hk : 1 ≤ k) (h i : ℕ) (hi0 : 1 ≤ i) :
    B k h i < B k h (i+1) := by
  have hp := rate hk h i
  have hu := B_le k h i
  have hn : 0 < (i+h).factorial^k := Nat.pow_pos (factorial_pos _)
  cases h with
  | zero =>
    simp only [B]
    have h : i.factorial^k < (i+1).factorial^k := by
      simp only [add_zero] at hn
      rw [Nat.factorial_succ, mul_pow]
      have he : 2 ≤ (i+1)^k := le_trans (by omega) (Nat.le_self_pow (by omega) _)
      have hg := Nat.mul_le_mul_right (i.factorial^k) he
      omega
    exact h
  | succ h =>
    have hb := B_loss k h (i+1)
    rw [show i+1+h=i+(h+1) by omega] at hb
    rw [show (i+(h+1)+1)*(i+(h+1)).factorial^k=(h+1)*(i+(h+1)).factorial^k+ (i+1)*(i+(h+1)).factorial^k by ring] at hp
    have hi := Nat.mul_le_mul_right ((i+(h+1)).factorial^k) (by omega : 2 ≤ i+1)
    omega

theorem B_low {k : ℕ} (hk : 1 ≤ k) {h i : ℕ} (hi : h ≤ i) :
    (i+h).factorial^k ≤ 2*B k h i := by
  cases h with
  | zero => rw [B,add_zero]; omega
  | succ h =>
    have hu := B_loss k h i
    have hl := rate hk h i
    have ht : 2*(h+1) ≤ i+h+1 := by omega
    have hs := (Nat.mul_le_mul_right ((i+h).factorial^k) ht).trans hl
    rw [Nat.mul_assoc] at hs
    rw [show i+(h+1)=i+h+1 by omega]
    omega

theorem B_positive {k : ℕ} (hk : 1 ≤ k) {h i : ℕ} (hi : h ≤ i) : 0 < B k h i := by
  have h₁ := B_low hk hi
  have h₂ : 0 < (i+h).factorial^k := Nat.pow_pos (factorial_pos _)
  omega

theorem layer_step {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    layer k i = 1/(((i+1).factorial:ℝ)^k) + layer k (i+1) := by
  unfold layer
  rw [(sum_layer hk i).tsum_eq_zero_add]
  congr 1
  apply tsum_congr
  intro j
  rw [show i+(j+1+1)=i+1+(j+1) by omega]

theorem integer_cut {k m i : ℕ} (hk : 1 ≤ k) (hi : m ≤ i) :
    ∃ z : ℤ, (i.factorial:ℝ)^k * layer k m = z + r k i := by
  induction i, hi using Nat.le_induction with
  | base => exact ⟨0,by simp [r_eq hk]⟩
  | succ i _ ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨(↑(i+1:ℕ):ℤ)^k * z + 1,?_⟩
    rw [r_eq hk, layer_step hk i] at hz
    rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, mul_assoc, hz]
    rw [r_eq hk, Nat.factorial_succ, Nat.cast_mul, mul_pow]
    push_cast
    have hpos : 0 < (i:ℝ)+1 := by positivity
    field_simp
    ring

theorem signed_cut {k m i : ℕ} (hk : 1 ≤ k) (hi : m ≤ i) (hi0 : 1 ≤ i) (h : ℕ) :
    ∃ z : ℤ, (B k h i:ℝ)*layer k m = z + (-1:ℝ)^h * Δ h (r k) i := by
  induction h generalizing i with
  | zero =>
    obtain ⟨z,hz⟩ := integer_cut hk hi
    exact ⟨z,by simpa [B, Δ] using hz⟩
  | succ h ih =>
    obtain ⟨z,hz⟩ := ih hi hi0
    obtain ⟨w,hw⟩ := ih (show m ≤ i+1 by omega) (by omega)
    refine ⟨w-z,?_⟩
    rw [B, Nat.cast_sub (B_strict hk h i hi0).le, sub_mul, hw, hz,
      Int.cast_sub, Δsucc, pow_succ]
    ring

theorem pos_cut {k m i h : ℕ} (hk : 1 ≤ k) (hi : m ≤ i) (hi0 : 1 ≤ i)
    (hh : Even h) :
    ∃ z : ℤ, (B k h i:ℝ)*layer k m = z + Δ h (r k) i ∧
      0 < Δ h (r k) i := by
  obtain ⟨z,hz⟩ := signed_cut hk hi hi0 h
  rw [hh.neg_one_pow, one_mul] at hz
  exact ⟨z,hz,r_posdif hk _ _⟩

#print axioms B_strict
#print axioms B_low
#print axioms pos_cut
end E68.Differences
