import CoupledClear
namespace E68.Coupled
open Matrix Finset Polynomial
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type} [Fintype ι]

structure Sys (ι : Type) where
  wt : ι → ℕ
  A : ι → ι → ℚ

def flow (S : Sys ι) (Q : Row ι) : Row ι := fun j =>
  X * derivative (Q j) + X * (∑ i, Q i * C (S.A i j)) - C (S.wt j : ℚ)*Q j

theorem flow_sum (S : Sys ι) {α : Type} (s : Finset α) (Q : α → Row ι) :
    flow S (∑ i ∈ s, Q i) = ∑ i ∈ s, flow S (Q i) := by
  funext j
  simp only [flow,Finset.sum_apply,map_sum,Finset.sum_mul]
  rw [sum_comm (s := univ) (t := s)]
  simp only [mul_sum,sum_add_distrib,sum_sub_distrib]

theorem flow_scale (S : Sys ι) (Q : Row ι) (d : Poly) :
    flow S (d • Q) = (X * derivative d) • Q + d • flow S Q := by
  funext j
  simp only [flow,Pi.add_apply,Pi.smul_apply,smul_eq_mul,derivative_mul]
  have he : (∑ i, d * Q i * C (S.A i j)) = d * ∑ i, Q i * C (S.A i j) := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro i _
    rw [mul_assoc]
  rw [he];ring

theorem flow_deg (S : Sys ι) {Q : Row ι} {N : ℕ} (h : ∀ i, (Q i).natDegree ≤ N)
    (j : ι) : (flow S Q j).natDegree ≤ N+1 := by
  have hd : (derivative (Q j)).natDegree ≤ N := (natDegree_derivative_le _).trans
    ((Nat.sub_le _ _).trans (h _))
  have ha : (∑ i, Q i * C (S.A i j)).natDegree ≤ N := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_mul_le).trans (by rw [natDegree_C,add_zero];exact h _)
  unfold flow
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
  · exact natDegree_mul_le.trans (by rw [natDegree_X];omega)
  · exact natDegree_mul_le.trans (by rw [natDegree_X];omega)
  · exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact (h _).trans (by omega))

theorem flow_zero (S : Sys ι) (Q : Row ι) (j : ι) :
    (flow S Q j).coeff 0 = -(S.wt j:ℚ)*(Q j).coeff 0 := by
  simp [flow]

theorem good.flow_closed {r : ℕ} {U : Fin r → Row ι} {J : Fin r → ι} {Q : Row ι}
    {S : Sys ι} (h : good U J Q) (he : (cut U J).det ≠ 0)
    (hf : ∀ i, good U J (flow S (U i))) : good U J (flow S Q) := by
  obtain ⟨c,hc⟩ := h.clear
  have hk := congrArg (flow S) hc
  rw [flow_scale,flow_sum] at hk
  have ha : good U J (∑ i, flow S (c i • U i)) := by
    refine good.sigma univ ?_
    intro i
    rw [flow_scale]
    exact ((old U J i).scale _).add ((hf i).scale _)
  rw [←hk] at ha
  have h1 := ha.sub (h.scale (X * derivative (cut U J).det))
  rw [add_sub_cancel_left] at h1
  exact (good.scale_iff he).mp h1

#print axioms flow_deg
#print axioms good.flow_closed
end
end E68.Coupled
