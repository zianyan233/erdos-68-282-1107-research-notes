import VertBounds
namespace E68.Vert
open Finset PowerSeries
noncomputable section
set_option maxHeartbeats 1300000
variable {b i j : ℕ} {y : ℝ} {U : ℤ} {B c : Row}

theorem force {a : ℤ} (ha : |(a:ℝ)| < 1) : a = 0 := by
  have h : |a| < 1 := by exact_mod_cast ha
  rw [abs_lt] at h;omega

theorem shift_le (B : Row) (hi : i ≤ b) :
    |re (raise B) i| ≤ ht b (re B) := by
  cases i with
  | zero => simpa [re,raise] using ht_nn b (re B)
  | succ i => exact ht_le (re B) (i:=i) (by omega)

theorem det (h : 2*ht b (V U c B y)*ht b (re B) < 1) (hi : i ≤ b) (hj : j ≤ b) :
    J U c B i * raise B j = J U c B j * raise B i := by
  apply sub_eq_zero.mp; apply force
  have he : (↑(J U c B i * raise B j - J U c B j * raise B i):ℝ) =
      V U c B y i * re (raise B) j - V U c B y j * re (raise B) i := by
    simp only [V,re,Int.cast_sub,Int.cast_mul]
    ring
  rw [he]
  apply lt_of_le_of_lt (abs_sub _ _)
  rw [abs_mul,abs_mul]
  have h1 := mul_le_mul (ht_le (V U c B y) hi) (shift_le B hj)
    (abs_nonneg _) (ht_nn _ _)
  have h2 := mul_le_mul (ht_le (V U c B y) hj) (shift_le B hi)
    (abs_nonneg _) (ht_nn _ _)
  linarith only [h1,h2,h]

def Factor (b : ℕ) (U : ℤ) (c B : Row) (p q : ℤ) : Prop :=
  ∀ i ≤ b, q*J U c B i + p*raise B i = 0

theorem factor (h : 2*ht b (V U c B y)*ht b (re B) < 1)
    (hB : ∃ i < b, B i ≠ 0) : ∃ p q : ℤ, q ≠ 0 ∧ Factor b U c B p q := by
  obtain ⟨i,hi,hne⟩ := hB
  refine ⟨-J U c B (i+1),raise B (i+1),hne,?_⟩
  intro j hj
  rw [neg_mul,mul_comm (raise B (i+1)),det h hj hi,add_neg_cancel]

theorem rational (p q : ℤ)
    (h : |(q:ℝ)| *ht b (V U c B y)+|(p:ℝ)-q*y| *ht b (re B) < 1) :
    Factor b U c B p q := by
  intro i hi
  apply force
  rw [show (↑(q*J U c B i+p*raise B i):ℝ) =
      q*V U c B y i + ((p:ℝ)-q*y)*re (raise B) i by
    simp only [V,re,Int.cast_add,Int.cast_mul];ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,abs_mul]
  exact lt_of_le_of_lt (add_le_add
    (mul_le_mul_of_nonneg_left (ht_le _ hi) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (shift_le _ hi) (abs_nonneg _))) h

#print axioms det
#print axioms factor
#print axioms rational
end
end E68.Vert
