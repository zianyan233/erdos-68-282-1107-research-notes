import GroupBound
namespace E68.Grouped
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 1250000
variable {K : Type*} [Field K]

def blend (v : Finset ℕ) (a : ℕ → K) (d : ℕ → ℕ) (x : K) :=
  ∑ m ∈ v, a m*x^(d m)

def lowP (v : Finset ℕ) (a : ℕ → K) (d : ℕ → ℕ) (r : ℕ) : K[X] :=
  ∑ m ∈ v.filter (fun m => d m < r), C (a m)*X^(d m)

variable {s : Size K} {v : Finset ℕ} {a : ℕ → K} {d : ℕ → ℕ} {M r : ℕ}

theorem low_deg (v : Finset ℕ) (a : ℕ → K) (d : ℕ → ℕ) (r : ℕ) :
    (lowP v a d r).degree < r := by
  apply lt_of_le_of_lt (degree_sum_le _ _)
  apply (Finset.sup_lt_iff (by simp)).mpr
  intro m hm
  exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.mpr (mem_filter.mp hm).2)

theorem low_big (hm : 0 < M) (hv : M ∈ v) (hd : d M < r)
    (ht : ∀ m ∈ v, m ≤ M) (ha : ∀ m ∈ v, s.w (a m) = m) :
    s.w ((lowP v a d r).coeff (d M)) = M := by
  have hu : M ∈ v.filter (fun m => d m < r) := mem_filter.mpr ⟨hv,hd⟩
  rw [lowP,finsetSum_coeff,← add_sum_erase _ _ hu,coeff_C_mul_X_pow,ite_eq_left rfl]
  apply Eq.trans _ (ha M hv)
  apply s.dominant (by rw [ha M hv];positivity)
  intro m hm'
  obtain ⟨hne,hmem⟩ := mem_erase.mp hm'
  have hmv := (mem_filter.mp hmem).1
  rw [coeff_C_mul_X_pow,ha M hv]
  split
  · rw [ha m hmv]
    exact_mod_cast lt_of_le_of_ne (ht _ hmv) hne
  rw [s.zero];positivity

theorem low_rest (ht : ∀ m ∈ v, m ≤ M) (ha : ∀ m ∈ v, s.w (a m) = m)
    (x : K) (hx : s.w x < 1) :
    s.w (blend v a d x - (lowP v a d r).eval x) ≤ M * s.w x ^ r := by
  rw [blend,lowP,eval_finsetSum]
  simp only [eval_mul,eval_C,eval_pow,eval_X]
  rw [← sum_filter_add_sum_filter_not v (fun m => d m < r), add_sub_cancel_left]
  apply s.sum_le (mul_nonneg (by positivity) (pow_nonneg (s.nonneg x) _))
  intro m hm
  obtain ⟨hmv,hge⟩ := mem_filter.mp hm
  rw [s.mul,ha m hmv,s.pow]
  apply mul_le_mul (by exact_mod_cast ht m hmv) _ (pow_nonneg (s.nonneg _) _) (by positivity)
  exact pow_le_pow_of_le_one (s.nonneg _) hx.le (not_lt.mp hge)

def makeCut (hm : 0 < M) (hv : M ∈ v) (hd : d M < r)
    (ht : ∀ m ∈ v, m ≤ M) (ha : ∀ m ∈ v, s.w (a m) = m) :
    Cut s (blend v a d) M r where
  low := lowP v a d r
  deg := low_deg _ _ _ _
  big := ⟨d M,(low_big hm hv hd ht ha).ge⟩
  rest := low_rest ht ha

#print axioms makeCut
end
end E68.Grouped
