import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 一个域的多次命中只按一次乘入频率。联合矩中总的组合代价。 -/
namespace Erdos1107.Hit
open Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι] {k : ℕ}

def useSet (t : Fin k → ι) := univ.image t
def bill (p : ι → ℝ) (t : Fin k → ι) := ∏ x ∈ useSet t, p x

lemma size (t : Fin k → ι) : (useSet t).card ≤ k :=
  card_image_le.trans (by simp)

lemma nonneg {p : ι → ℝ} (h : ∀ i, 0≤p i) (t : Fin k → ι) : 0≤bill p t :=
  prod_nonneg (fun i _ => h i)

lemma newSet (x : ι) (t : Fin k → ι) :
    useSet (Fin.cons (α:=fun _ => ι) x t) = insert x (useSet t) := by
  ext i
  simp only [useSet,mem_image,mem_univ,true_and,mem_insert]
  constructor
  · rintro ⟨j,rfl⟩
    cases j using Fin.cases with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr ⟨j,by simp⟩
  rintro (rfl|⟨j,rfl⟩)
  · exact ⟨0,rfl⟩
  · exact ⟨j.succ,by simp⟩

lemma update (p : ι → ℝ) (x : ι) (t : Fin k → ι) :
    bill p (Fin.cons (α:=fun _ => ι) x t) =
      (if x ∈ useSet t then 1 else p x)*bill p t := by
  unfold bill
  rw [newSet]
  by_cases h : x ∈ useSet t
  · rw [ite_eq_left h,insert_eq_of_mem h,one_mul]
  rw [ite_eq_right h,prod_insert h]

variable [Fintype ι]

lemma one_step {p : ι → ℝ} {u : ℝ} (h : ∀ i, 0≤p i) (hu : ∑ i, p i ≤ u)
    (t : Fin k → ι) :
    ∑ x, bill p (Fin.cons (α:=fun _ => ι) x t) ≤ (u+k)*bill p t := by
  simp only [update,←sum_mul]
  apply mul_le_mul_of_nonneg_right _ (nonneg h t)
  calc
    _ ≤ ∑ x, (p x + if x∈useSet t then (1:ℝ) else 0) := by
      refine sum_le_sum (fun i _ => ?_)
      split <;> simp [h i]
    _ = (∑ i,p i)+((useSet t).card:ℝ) := by
      rw [sum_add_distrib,sum_boole];simp
    _ ≤ _ := add_le_add hu (by exact_mod_cast size t)

theorem cost {p : ι → ℝ} {u : ℝ} (h : ∀ i, 0≤p i) (hu : ∑ i, p i ≤ u)
    (k : ℕ) : ∑ t : Fin k → ι, bill p t ≤ (u+k)^k := by
  have he : 0≤u := le_trans (sum_nonneg (fun i _ => h i)) hu
  induction k with
  | zero => simp [bill,useSet]
  | succ k ih =>
    let ψ := Fin.consEquiv (n:=k) (fun _ => ι)
    rw [←ψ.sum_comp (bill p),Fintype.sum_prod_type,sum_comm]
    calc
      _ ≤ ∑ t : Fin k → ι, (u+k)*bill p t := sum_le_sum (fun t _ => one_step h hu t)
      _ ≤ (u+k)*(u+k)^k := by rw [←mul_sum];gcongr
      _ = (u+k)^(k+1) := (pow_succ' ..).symm
      _ ≤ _ := by push_cast;gcongr;linarith

#print axioms update
#print axioms one_step
#print axioms cost
end
end Erdos1107.Hit
