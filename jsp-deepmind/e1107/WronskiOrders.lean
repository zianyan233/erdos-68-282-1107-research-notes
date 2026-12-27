import WronskiBase
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! BR：在一个根处同时收取所有重数时的准确损失，及无穷远的同一损失。 -/
namespace Erdos1107.Wronski
noncomputable section
open Polynomial Matrix Finset
variable {K : Type*} [Field K] {k : ℕ}

def debit (k : ℕ) := ∑ i : Fin k, i.val

theorem debit_pos (hk : 2 ≤ k) : 0 < debit k :=
  lt_of_lt_of_le (by decide : 0 < 1)
    (single_le_sum (f:=fun i : Fin k => i.val) (fun _ _ => Nat.zero_le _)
      (mem_univ (⟨1,hk⟩ : Fin k)))

theorem prod_degrees (f : Fin k → K[X]) (σ : Equiv.Perm (Fin k))
    (hp : ∏ i, jet f (σ i) i ≠ 0) :
    (∏ i, jet f (σ i) i).natDegree + debit k ≤ ∑ i, (f i).natDegree := by
  have h : ∑ i, ((jet f (σ i) i).natDegree+(σ i).val) ≤ ∑ i,(f i).natDegree := by
    apply sum_le_sum
    intro i hi
    have hn := prod_ne_zero_iff.mp hp i hi
    have ha : (σ i).val ≤ (f i).natDegree := le_of_not_gt (fun he =>
      hn (iterate_derivative_eq_zero he))
    exact le_trans (Nat.add_le_add_right (natDegree_iterate_derivative (f i) (σ i).val) _)
      (Nat.sub_add_cancel ha).le
  rw [sum_add_distrib,Equiv.sum_comp σ Fin.val] at h
  exact le_trans (Nat.add_le_add_right (natDegree_prod_le _ _) _) h

theorem det_degrees (f : Fin k → K[X]) (hn : (jet f).det ≠ 0) :
    (jet f).det.natDegree + debit k ≤ ∑ i, (f i).natDegree := by
  obtain ⟨σ,hσ⟩ : ∃ σ : Equiv.Perm (Fin k), ∏ i, jet f (σ i) i ≠ 0 := by
    by_contra! ha
    rw [det_apply] at hn
    simp [ha] at hn
  have hh := prod_degrees f σ hσ
  rw [det_apply]
  have hu : (∑ τ : Equiv.Perm (Fin k), Equiv.Perm.sign τ • ∏ i,jet f (τ i) i).natDegree ≤
      (∑ i,(f i).natDegree) - debit k := by
    apply natDegree_sum_le_of_forall_le
    intro τ _
    by_cases hz : ∏ i, jet f (τ i) i = 0
    · simp [hz]
    apply le_trans (natDegree_smul_le _ _)
    have hk := prod_degrees f τ hz
    omega
  omega

lemma deriv_iter_sum (f : Fin k → K[X]) (l : ℕ) :
    derivative^[l] (∑ i,f i) = ∑ i,derivative^[l] (f i) := by
  induction l with
  | zero => simp
  | succ l ih => simp only [Function.iterate_succ_apply',ih,derivative_sum]

theorem det_replaced (f : Fin k → K[X]) (j : Fin k) :
    (jet (Function.update f j (∑ i,f i))).det = (jet f).det := by
  have hu : jet (Function.update f j (∑ i,f i)) =
      (jet f).updateCol j (fun a => ∑ i,(1:K[X]) • jet f a i) := by
    ext a b : 1
    by_cases he : b=j
    · subst b
      simp [jet,deriv_iter_sum]
    · simp [jet,he]
  rw [hu, det_updateCol_sum (jet f) j (fun _ => (1:K[X])), one_smul]

theorem top_degree (f : Fin k → K[X]) (hn : (jet f).det ≠ 0)
    (h : (∑ i,f i).natDegree=0) (j : Fin k) :
    (jet f).det.natDegree + debit k + (f j).natDegree ≤ ∑ i,(f i).natDegree := by
  have hh := det_degrees (Function.update f j (∑ i,f i)) (by rwa [det_replaced])
  rw [det_replaced,← sum_erase_add _ _ (mem_univ j), Function.update_self,h,add_zero] at hh
  calc
    _ ≤ (∑ i ∈ univ.erase j, (Function.update f j (∑ i,f i) i).natDegree)
        + (f j).natDegree := Nat.add_le_add_right hh _
    _ = (∑ i ∈ univ.erase j, (f i).natDegree)+(f j).natDegree := by
      congr 1
      exact sum_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
    _ = _ := sum_erase_add _ _ (mem_univ j)

theorem det_root (f : Fin k → K[X]) (hn : (jet f).det ≠ 0)
    (t : K) (u : ℕ)
    (h : ∀ σ : Equiv.Perm (Fin k), u ≤ ∑ i, ((f i).rootMultiplicity t - (σ i).val)) :
    u ≤ (jet f).det.rootMultiplicity t := by
  rw [le_rootMultiplicity_iff hn,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  apply dvd_trans (pow_dvd_pow (X-C t) (h σ))
  rw [← prod_pow_eq_pow_sum]
  apply prod_dvd_prod_of_dvd
  intro i _
  exact pow_sub_dvd_iterate_derivative_of_pow_dvd _ ((f i).pow_rootMultiplicity_dvd t)

theorem det_exception (f : Fin k → K[X]) (hn : (jet f).det ≠ 0) (t : K) :
    (∑ i,(f i).rootMultiplicity t) ≤ (jet f).det.rootMultiplicity t + debit k := by
  apply Nat.sub_le_iff_le_add.mp
  apply det_root f hn
  intro σ
  apply Nat.sub_le_iff_le_add.mpr
  unfold debit
  rw [← Equiv.sum_comp σ Fin.val, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  omega

theorem det_high (f : Fin k → K[X]) (hn : (jet f).det ≠ 0) (t : K) :
    (∑ i,((f i).rootMultiplicity t - (k-1))) ≤ (jet f).det.rootMultiplicity t := by
  apply det_root f hn
  intro σ
  exact sum_le_sum fun i _ => Nat.sub_le_sub_left (by omega) _

#print axioms det_degrees
#print axioms det_replaced
#print axioms top_degree
#print axioms det_exception
#print axioms det_high
end
end Erdos1107.Wronski
