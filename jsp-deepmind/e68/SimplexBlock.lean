import SimplexLift
import FiberBlock
namespace E68.Simplex
open Finset Polynomial Fiber
noncomputable section

variable {L h n D : ℕ} {ι : Type}

def supp (e : Exp L) : Slice L := univ.filter fun i => e i ≠ 0

theorem supp_bound (e : Exp L) : (supp e).card ≤ mass e := by
  calc
    _ = ∑ _ ∈ supp e, 1 := by simp
    _ ≤ ∑ i ∈ supp e, e i := sum_le_sum fun i hi =>
      Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

theorem supp_null (e : Exp L) : supp e = ∅ ↔ e = 0 := by
  simp [supp,funext_iff,Finset.filter_eq_empty_iff]

def mark (v : ℤ) (j : ℕ) (e : Exp L) : Term L :=
  ⟨v,j,mass e,supp e,supp_bound e,fun h => by simp [(supp_null _).mp h,mass]⟩

theorem force {s : Finset ι} {e : ι → Exp L} {j : ι → ℕ} {v : ι → ℤ}
    (hh : h ≤ L) (hmiss : ¬ n.factorial^(L-h+1) ∣ D)
    (hpay : ∀ i ∈ s, wt n (e i) ∣ D)
    (hcore : (∑ i ∈ s, if j i=h ∧ e i=0 then v i else 0) ≠ 0) :
    ∃ A k, k ≤ L ∧ (raw s (fun i => mark (v i) (j i) (e i)) A).coeff k ≠ 0 := by
  apply raw_detect (h := h)
  · intro i hi
    change mass (e i) + h ≤ L
    by_contra he
    have ht : n.factorial ^ mass (e i) ∣ wt n (e i) :=
      wt_dvd (mem.mpr rfl) _
    exact hmiss ((pow_dvd_pow _ (by omega : L-h+1 ≤ mass (e i))).trans (ht.trans (hpay i hi)))
  · simp only [core,mark,supp_null]
    exact_mod_cast hcore

#print axioms supp_null
#print axioms force
end
end E68.Simplex
