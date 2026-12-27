import VertNorm
namespace E68.Vert
open Finset PowerSeries
noncomputable section
set_option maxHeartbeats 1300000

def ht (b : ℕ) (T : ℕ → ℝ) := ∑ i ∈ range (b+1), |T i|
def put (b : ℕ) (T : ℕ → ℝ) (f : Ser) := ∑ i ∈ range (b+1), C (T i)*f^i
def lin (u : ℝ) : Ser := C u*X

variable {N b i : ℕ} {u : ℝ} {f g : Ser}

theorem ht_nn (b : ℕ) (T : ℕ → ℝ) : 0 ≤ ht b T :=
  sum_nonneg fun _ _ => abs_nonneg _
theorem ht_le (T : ℕ → ℝ) (hi : i ≤ b) : |T i| ≤ ht b T :=
  single_le_sum (f:=fun j => |T j|) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega))

theorem collect (N : ℕ) (p : ℕ → Ser) (s : Finset ℕ) :
    mass N (∑ i ∈ s,p i) ≤ ∑ i ∈ s,mass N (p i) := by
  unfold mass
  rw [sum_comm (s:=s)]
  apply sum_le_sum
  intro i _
  rw [map_sum]
  exact abs_sum_le_sum_abs _ _

theorem put_le (b : ℕ) (T : ℕ → ℝ) (hf : mass N f ≤ 1) :
    mass N (put b T f) ≤ ht b T := by
  apply (collect _ _ _).trans
  apply sum_le_sum;intro i _
  rw [scale]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_small hf _)

theorem put_err (b : ℕ) (T : ℕ → ℝ) (hf : mass N f ≤ 1) (hg : mass N g ≤ 1) :
    mass N (put b T f - put b T g) ≤ (b:ℝ)*mass N (f-g)*ht b T := by
  unfold put ht
  simp only [← sum_sub_distrib,← mul_sub,mul_sum]
  apply (collect _ _ _).trans
  apply sum_le_sum
  intro i hi
  rw [scale,mul_comm]
  have h : i ≤ b := by have := mem_range.mp hi;omega
  exact mul_le_mul_of_nonneg_right
    ((pow_err hf hg i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (nn _ _)))
    (abs_nonneg _)

theorem diag (b i : ℕ) (T : ℕ → ℝ) (u : ℝ) :
    coeff i (put b T (lin u)) = if i ≤ b then T i*u^i else 0 := by
  simp only [put,lin,map_sum,mul_pow,←map_pow,←mul_assoc,←map_mul,coeff_C_mul_X_pow]
  simp

theorem lin_le (N : ℕ) (hu : 0 ≤ u) (hu' : u ≤ 1) : mass N (lin u) ≤ 1 := by
  unfold lin
  rw [scale,abs_of_nonneg hu]
  have hx : mass N (X : Ser) ≤ 1 := by
    rw [← pow_one (X : Ser)]
    simp only [mass,coeff_X_pow,apply_ite abs];simp;split <;> simp
  exact (mul_le_of_le_one_right hu hx).trans hu'

theorem diag_le (hb : b ≤ N) (T : ℕ → ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u^b*ht b T ≤ mass N (put b T (lin u)) := by
  unfold ht mass;rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hb))
    (fun _ _ _ => abs_nonneg _))
  apply sum_le_sum
  intro i hi
  have h : i ≤ b := by have := mem_range.mp hi;omega
  rw [diag,ite_eq_left h,abs_mul,abs_of_nonneg (pow_nonneg hu _),mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu hu' h) (abs_nonneg _)

def margin (N b : ℕ) (f : Ser) (u : ℝ) := u^b-b*mass N (f-lin u)
theorem recover (hb : b ≤ N) (T : ℕ → ℝ) (hf : mass N f ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    margin N b f u * ht b T ≤ mass N (put b T f) := by
  have he := put_err b T hf (lin_le N hu hu')
  have hh := dif N (put b T f) (put b T f - put b T (lin u))
  rw [sub_sub_cancel] at hh
  unfold margin
  linarith only [he,hh,diag_le hb T hu hu']

#print axioms put_err
#print axioms diag
#print axioms recover
end
end E68.Vert
