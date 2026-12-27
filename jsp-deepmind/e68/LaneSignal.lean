import LaneDet
namespace E68.Lane
open Finset PowerSeries E68.Vert
noncomputable section
set_option maxHeartbeats 1550000
variable {ι : Type} [Fintype ι] {F Z : Ser}

structure Deck (ι : Type) where
  j : ι → ℕ
  k : ι → ℕ

def matrix (F Z : Ser) (D : ℝ) (A : Deck ι) (n : ℕ) (i : ι) :=
  coeff n (X^(A.k i)*atS Z (block F D (A.j i)))

def signal (F : Ser) (D : ℝ) (A : Deck ι) (z : Row) (a : ι → ℤ) : Ser :=
  atS F (mk (re z)) + ∑ i, C (a i:ℝ) * (F^(A.k i) * block F D (A.j i))

theorem decode (hu : Undo F Z) (D : ℝ) (A : Deck ι) (z : Row) (a : ι → ℤ) (n : ℕ) :
    coeff n (atS Z (signal F D A z a)) = (z n:ℝ) + ∑ i, a i * matrix F Z D A n i := by
  have he : atS Z (atS F (mk (re z))) = mk (re z) := by
    rw [compose hu.low hu.low',hu.out];exact X_subst _
  have hF : sub hu.low' F = X := (ins hu.low' _).symm.trans hu.out
  rw [signal,ins hu.low',map_add,←ins hu.low' (atS F _),he,map_add,coeff_mk,map_sum,map_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [map_mul,toC,coeff_C_mul,map_mul,map_pow,hF,matrix,ins hu.low']

def expense (Z : Ser) (n : ℕ) := ∑ k ∈ range (n+1), |coeff n (Z^k)|

theorem AF3 (hu : Undo F Z) (G : Ser) (n : ℕ) :
    |coeff n (atS Z G)| ≤ mass n G * expense Z n := by
  rw [section_at hu.low',expense,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k hk
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (pick _ (by have := mem_range.mp hk;omega))
    (abs_nonneg _)

theorem lower [LinearOrder ι] (hu : Undo F Z) (D : ℝ) (A : Deck ι)
    {time : ι → ℕ} {H : ι → ℕ} {a : ι → ℤ}
    (hl : Lanes H (matrix F Z D A) time) (ha : Small H a) (z : Row) :
    ∃ i, a i ≠ 0 ∧ (∀ j, a j ≠ 0 → j ≤ i) ∧
      |matrix F Z D A (time i) i| ≤ 2 * (mass (time i) (signal F D A z a) * expense Z (time i)) := by
  obtain ⟨i,hi,ht,he⟩ := detect hl ha z
  rw [← decode hu] at he
  exact ⟨i,hi,ht,he.trans (mul_le_mul_of_nonneg_left (AF3 hu _ _) (by norm_num))⟩

#print axioms decode
#print axioms AF3
#print axioms lower
end
end E68.Lane
