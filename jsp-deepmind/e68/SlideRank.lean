import SlideUndo
namespace E68.Slide
open E68.Coupled Finset Polynomial
noncomputable section
set_option maxHeartbeats 1550000

variable {K r L n : ℕ} {u : ℕ → ℕ} {P : Row (Key K)}

theorem independent (hu : Fits u K n) (hn : P ≠ 0) :
    jet (cutG u) P ≠ 0 := by
  intro he
  let Q := resize u n P
  let R : Poly := ∑ a, Q a * front u a
  have hJ : jet G Q = (R:Series) := by
    have hw := unwind hu P
    rw [he,mul_zero,eq_comm,sub_eq_zero] at hw
    exact hw
  let m := univ.sup fun a => (Q a).natDegree
  have hm (a) : (Q a).natDegree ≤ m := le_sup (f:=fun i => (Q i).natDegree) (mem_univ a)
  by_cases hl : (live Q m).Nonempty
  · obtain ⟨j,hj,hj'⟩ := jet_many hm hl R.natDegree
    exact hj' (by rw [hJ,coeff_coe,coeff_eq_zero_of_natDegree_lt hj])
  · have hrest : R = 0 := by
      apply sum_eq_zero
      intro a _
      by_cases h : Q a = 0
      · rw [h,zero_mul]
      rw [front,ite_eq_left (empty_level hm hl a h),mul_zero]
    have hQ : Q ≠ 0 := by
      intro hz
      exact hn (funext fun a => (resize_zero u n P a).mp (congrFun hz a))
    exact (jet_ne hm hQ) (by rw [hJ,hrest,Polynomial.coe_zero])

theorem rank (hu : Fits u K n) (hd : ∀ a, (P a).natDegree ≤ r) (hn : P ≠ 0)
    (h : quiet (jet (cutG u) P) L) (hl : cost r (dim K - 1) < L)
    {v : Key K → ℚ} (hv : v ≠ 0) :
    ∃ m < dim K + (cost r (dim K) - L), test v (tower (sys u K) P m) ≠ 0 := by
  have hf := multiplicity (slide_solves u K) hd (independent hu hn) h hl
  rw [Nat.sub_add_cancel (dim_pos K)] at hf
  by_contra! he
  exact hv (span_test rfl (slide_solves u K) (root K) (root_cutG u K) hd h hf he)

#print axioms independent
#print axioms rank
end
end E68.Slide
