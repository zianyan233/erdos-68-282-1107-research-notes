import CoupledFlow
namespace E68.Coupled
open Matrix Finset Polynomial
noncomputable section
set_option maxHeartbeats 1600000
variable {ι : Type} [Fintype ι] {r : ℕ}

def tower (S : Sys ι) (P : Row ι) : ℕ → Row ι
  | 0 => P
  | n+1 => flow S (tower S P n)

def basis (S : Sys ι) (P : Row ι) (r : ℕ) (i : Fin r) :=
  tower S P (r-(i.val+1))

def full (S : Sys ι) (P : Row ι) (r : ℕ) :=
  ∃ J : Fin r → ι, (cut (basis S P r) J).det ≠ 0

def cost (N r : ℕ) := ∑ i : Fin r, (N + (r-(i.val+1)))

theorem cost_rec (N r : ℕ) : cost N (r+1) = (N+r) + cost N r := by
  rw [cost,Fin.sum_univ_succ,cost]
  simp only [Fin.val_zero,Fin.val_succ,Nat.add_sub_add_right,Nat.sub_zero]

theorem double_cost (N r : ℕ) : 2 * cost N r = 2*r*N + r*(r-1) := by
  induction r with
  | zero => simp [cost]
  | succ r ih =>
    rw [cost_rec,mul_add,ih,Nat.add_sub_cancel]
    cases r with
    | zero => simp
    | succ r => rw [Nat.add_sub_cancel];ring

theorem cost_mono (N : ℕ) : Monotone (cost N) :=
  monotone_nat_of_le_succ (fun r => by rw [cost_rec];omega)

theorem tower_deg (S : Sys ι) {P : Row ι} {N : ℕ}
    (hp : ∀ j, (P j).natDegree ≤ N) (t : ℕ) (i : ι) :
    (tower S P t i).natDegree ≤ N+t := by
  induction t generalizing i with
  | zero => exact hp _
  | succ t ih => exact flow_deg S ih i

theorem det_deg (S : Sys ι) {P : Row ι} {N : ℕ}
    (hp : ∀ j, (P j).natDegree ≤ N) (J : Fin r → ι) :
    (cut (basis S P r) J).det.natDegree ≤ cost N r := by
  rw [←Matrix.det_transpose,det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast,zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  apply sum_le_sum
  intro i _
  simp only [Matrix.transpose_apply,cut,Matrix.of_apply,basis]
  exact tower_deg S hp _ _

theorem basis_more (S : Sys ι) (P : Row ι) (r : ℕ) :
    basis S P (r+1) = Fin.cons (tower S P r) (basis S P r) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [basis]

theorem old_or_next {S : Sys ι} {P : Row ι} (J : Fin r → ι)
    (h : ¬full S P (r+1)) {t : ℕ} (ht : t ≤ r) :
    good (basis S P r) J (tower S P t) := by
  rcases ht.eq_or_lt with he | hl
  · subst t
    intro a
    by_contra hd
    apply h
    refine ⟨Fin.cons a J,?_⟩
    rw [basis_more]
    exact hd
  · let i : Fin r := ⟨r-t-1,by omega⟩
    have hi : r-(i.val+1) = t := by unfold i;simp;omega
    have hx := old (basis S P r) J i
    unfold basis at hx ⊢
    rwa [hi] at hx

theorem full_zero (S : Sys ι) (P : Row ι) : full S P 0 := by
  refine ⟨Fin.elim0,?_⟩
  simp

#print axioms double_cost
#print axioms det_deg
#print axioms old_or_next
end
end E68.Coupled
