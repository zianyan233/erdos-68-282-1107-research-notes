import SimplexMean
import Mathlib.Algebra.Ring.GeomSum

/-!
望远镜取样。字母下标从 0 开始，低代价 w 是这些下标之和，
高代价 w+r 是全部下标加 1 后的和。j 是 Y 的幂。
-/
namespace E68.Mesh
open Polynomial Finset
noncomputable section
abbrev R := Polynomial ℚ

structure Tm where
  c : ℚ
  j : ℕ
  r : ℕ
  w : ℕ
  hw : r = 0 → w = 0

variable {M h : ℕ}

def edge (i : ℕ) : R := X^i * (1-X)

theorem sum_edge (M : ℕ) :
    ∑ i ∈ range (M+1), edge i = 1 - X^(M+1) := by
  unfold edge
  rw [← sum_mul,geom_sum_mul_neg]

def base (h : ℕ) (u : Tm) : R :=
  if u.j+u.r=h then C u.c * X^u.w * (1-X)^u.r else 0

def full (M h : ℕ) (u : Tm) : R :=
  base h u * (∑ i ∈ range (M+1), edge i)^u.j

def pureTerm (h : ℕ) (u : Tm) : ℚ :=
  if u.j = h ∧ u.r = 0 then u.c else 0

theorem full_congr (u : Tm) : (X:R)^(M+1) ∣ base h u - full M h u := by
  unfold full
  rw [sum_edge] 
  have hd : (X:R)^(M+1) ∣ 1^u.j - (1-X^(M+1))^u.j := by
    apply dvd_trans _ (sub_dvd_pow_sub_pow _ _ _)
    rw [sub_sub_cancel]
  simpa [mul_sub] using dvd_mul_of_dvd_right hd (base h u)

theorem base_deg (u : Tm) : (base h u).natDegree ≤ u.w + u.r := by
  unfold base
  split
  · refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      simp
    · rw [natDegree_pow]
      exact (Nat.mul_le_mul_left u.r (show natDegree (1 - X : R) ≤ 1 from
        natDegree_sub_le _ _ |>.trans (by simp))).trans (by simp)
  · simp

theorem base_one (u : Tm) : (base h u).eval 1 = pureTerm h u := by
  by_cases e : u.r = 0
  · simp [base, pureTerm, e, u.hw e]; split <;> simp
  · simp [base,pureTerm,e]; split <;> simp [zero_pow e]

theorem full_low (u : Tm) : (X:R)^u.w ∣ full M h u := by
  unfold full
  refine dvd_mul_of_dvd_left ?_ _
  unfold base
  split
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · exact dvd_zero _

#print axioms sum_edge
#print axioms full_congr
#print axioms base_deg
#print axioms base_one
#print axioms full_low
end
end E68.Mesh
