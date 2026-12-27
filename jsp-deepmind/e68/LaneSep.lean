import LaneProject
namespace E68.Lane
open Finset E68.Vert E68.Differences Polynomial
noncomputable section
set_option maxHeartbeats 1500000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m x D b : ℕ} {z : Row} {a : ι → ℤ}

def Sep (b m x D : ℕ) (A : Deck ι) (z : Row) (a : ι → ℤ) :=
  ∃ i, a i ≠ 0 ∧ |(front b z).coeff (A.k i+1)| +
    ∑ t ∈ univ.erase i, |(oneLane m x D (A.j t) (A.k t) (a t)).coeff (A.k i+1)| <
        (D:ℤ)^(A.j i)

theorem nonzero {A : Deck ι} (hs : Sep b m x D A z a) :
    projected b m x D A z a ≠ 0 := by
  obtain ⟨i,hi,hg⟩ := hs
  intro he
  let k := A.k i + 1
  let w (t : ι) := (oneLane m x D (A.j t) (A.k t) (a t)).coeff k
  have h1 : w i = a i * (D:ℤ)^(A.j i) := by
    simp [w,k,oneLane,coeff_monomial]
  have he' := congrArg (fun P : Polynomial ℤ => P.coeff k) he
  simp only [projected,coeff_add,finsetSum_coeff,coeff_zero] at he'
  change (front b z).coeff k + ∑ t, w t = 0 at he'
  rw [←sum_erase_add _ _ (mem_univ i),←add_assoc,add_eq_zero_iff_eq_neg] at he'
  have hu : (D:ℤ)^(A.j i) ≤ |w i| := by
    rw [h1,abs_mul,abs_of_nonneg (show (0:ℤ) ≤ (D:ℤ)^(A.j i) by positivity)]
    exact le_mul_of_one_le_left (by positivity) (Int.one_le_abs hi)
  apply not_lt_of_ge _ hg
  apply hu.trans
  rw [←abs_neg,←he']
  exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))

#print axioms nonzero
end
end E68.Lane
