import BinOriginal
import Mathlib.RingTheory.PowerSeries.Basic
namespace E68.Vert
open Finset PowerSeries
noncomputable section
set_option maxHeartbeats 1100000

abbrev Ser := PowerSeries ℝ
def mass (N : ℕ) (f : Ser) := ∑ i ∈ range (N+1), |coeff i f|
variable {N i : ℕ}

theorem nn (N : ℕ) (f : Ser) : 0 ≤ mass N f :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem pick (f : Ser) (hi : i ≤ N) : |coeff i f| ≤ mass N f :=
  single_le_sum (f:= fun j => |coeff j f|) (fun j _ => abs_nonneg _) (mem_range.mpr (by omega))

theorem tri (N : ℕ) (f g : Ser) : mass N (f+g) ≤ mass N f + mass N g := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum;intro i _;rw [map_add];exact abs_add_le _ _

theorem dif (N : ℕ) (f g : Ser) : mass N (f-g) ≤ mass N f + mass N g := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum;intro i _;rw [map_sub];exact abs_sub _ _

theorem scale (N : ℕ) (f : Ser) (u : ℝ) : mass N (C u*f) = |u| * mass N f := by
  simp [mass,coeff_C_mul,abs_mul,mul_sum]

theorem prod (N : ℕ) (f g : Ser) : mass N (f*g) ≤ mass N f * mass N g := by
  have hd : Set.PairwiseDisjoint (↑(range (N+1))) (fun i : ℕ => antidiagonal i) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hp hq
    exact hij ((mem_antidiagonal.mp hp).symm.trans (mem_antidiagonal.mp hq))
  have hs : (range (N+1)).biUnion (fun i => antidiagonal i) ⊆
      (range (N+1)) ×ˢ (range (N+1)) := by
    rintro ⟨i,j⟩ h
    obtain ⟨k,hk,he⟩ := mem_biUnion.mp h
    simp only [mem_product,mem_range,mem_antidiagonal] at *
    omega
  unfold mass
  simp_rw [coeff_mul]
  calc
    _ ≤ ∑ k ∈ range (N+1), ∑ p ∈ antidiagonal k, |coeff p.1 f * coeff p.2 g| :=
      sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ p ∈ range (N+1) ×ˢ range (N+1), |coeff p.1 f * coeff p.2 g| := by
      rw [← sum_biUnion hd]
      exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)
    _ = _ := by simp [sum_product,sum_mul_sum,abs_mul]

theorem zero (N : ℕ) : mass N 0 = 0 := by simp [mass]
theorem unit (N : ℕ) : mass N 1 = 1 := by simp [mass,coeff_one,apply_ite abs]

theorem pow_small {f : Ser} (hf : mass N f ≤ 1) (i : ℕ) : mass N (f^i) ≤ 1 := by
  induction i with
  | zero => rw [pow_zero,unit]
  | succ i ih =>
    rw [pow_succ]
    exact (prod _ _ _).trans (by simpa using mul_le_mul ih hf (nn _ _) zero_le_one)

theorem pow_err {f g : Ser} (hf : mass N f ≤ 1) (hg : mass N g ≤ 1) (i : ℕ) :
    mass N (f^i-g^i) ≤ i * mass N (f-g) := by
  induction i with
  | zero => simp [zero]
  | succ i ih =>
    rw [show f^(i+1)-g^(i+1) = (f^i-g^i)*f + g^i*(f-g) by ring]
    apply (tri _ _ _).trans
    apply (add_le_add (prod _ _ _) (prod _ _ _)).trans
    have h1 := mul_le_mul ih hf (nn _ _) (mul_nonneg (Nat.cast_nonneg _) (nn _ _))
    have h2 := mul_le_mul_of_nonneg_right (pow_small hg i) (nn N (f-g))
    apply (add_le_add h1 h2).trans
    push_cast;exact le_of_eq (by ring)

#print axioms prod
#print axioms pow_err
end
end E68.Vert
