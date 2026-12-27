import GroupAverage
namespace E68.Grouped
open Finset HahnSeries
noncomputable section
set_option maxHeartbeats 1450000

open scoped Classical in
def piece (a : ℕ → ℤ) (d b : ℕ → ℕ) (m i l : ℕ) (x : ℝ) : ℤ :=
  if d i ∣ b m+l ∧ x*(i.factorial:ℝ)^((b m+l)/d i) = m then a m else 0

def rowCount (J v : Finset ℕ) (d b : ℕ → ℕ) (a : ℕ → ℤ) (l : ℕ) (x : ℝ) : ℤ :=
  ∑ i ∈ J, ∑ m ∈ v, piece a d b m i l x

theorem log_atom {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 0 < m) (i h : ℕ) :
    -Real.log x = -Real.log (m:ℝ) + (h:ℝ)*Real.log (i.factorial:ℝ) ↔
      x*(i.factorial:ℝ)^h = m := by
  have hf : 0 < (i.factorial:ℝ)^h := by positivity
  rw [← Real.log_pow]
  have he := Real.log_mul hx.ne' hf.ne'
  constructor
  · intro e
    have h1 : Real.log (x*(i.factorial:ℝ)^h) = Real.log (m:ℝ) := by linarith
    apply_fun Real.exp at h1
    rwa [Real.exp_log (by positivity),Real.exp_log (by positivity)] at h1
  · intro e
    rw [e] at he
    linarith

theorem coord {x : ℝ} (hx : 0 < x) {J v : Finset ℕ} {d : ℕ → ℕ} (b : ℕ → ℕ)
    (a : ℕ → ℤ) (k : ℕ) (hd : ∀ i ∈ J, 0 < d i) (hv : ∀ m ∈ v, 0 < m) :
    (moment (nodes d J) (node d) (unitW d) (blend v (coin a) b) k).coeff (-Real.log x) =
    (rowCount J v d b a (k+1) x:ℂ) := by
  rw [row_rearrange,rowCount]
  simp only [HahnSeries.coeff_sum,Int.cast_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro m hm
  rw [avg_node (hd i hi),piece]
  by_cases h : d i ∣ b m + (k+1)
  · rw [ite_eq_left h,coin,single_mul_single,HahnSeries.coeff_single,log_atom hx (hv m hm)]
    simp [h]
  simp [h]

theorem count_of_bound {J v : Finset ℕ} {d : ℕ → ℕ} (b : ℕ → ℕ) (a : ℕ → ℤ)
    {k : ℕ} (hd : ∀ i ∈ J, 0 < d i) (hv : ∀ m ∈ v, 0 < m)
    {T : ℝ} (ht : 0 < T) (h : T ≤ sizeH.w
      (moment (nodes d J) (node d) (unitW d) (blend v (coin a) b) k)) :
    ∃ x : ℝ, T ≤ x ∧ rowCount J v d b a (k+1) x ≠ 0 := by
  let f := moment (nodes d J) (node d) (unitW d) (blend v (coin a) b) k
  have hf : f ≠ 0 := sizeH.pre (ht.trans_le h)
  change T ≤ topMass f at h
  rw [tm hf] at h
  refine ⟨_,h,?_⟩
  intro he
  have hh := coord (ht.trans_le h) b a k hd hv
  rw [he,Int.cast_zero,Real.log_exp,neg_neg] at hh
  exact hf (HahnSeries.coeff_order_eq_zero.mp hh)

#print axioms coord
#print axioms count_of_bound
end
end E68.Grouped
