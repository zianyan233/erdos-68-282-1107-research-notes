import SieveCell
namespace E68.Sieve
open Finset Real
noncomputable section
set_option maxHeartbeats 1200000

theorem scalar {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => exp (-c*(n:ℝ)^2)) := by
  have hs : Summable (fun n : ℕ => exp (-c*(n:ℝ)^2)) := by
    have h := summable_geometric_of_lt_one (exp_pos (-c)).le (exp_lt_one_iff.mpr (by linarith))
    apply Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) _ h
    intro n
    rw [←Real.exp_nat_mul]
    apply exp_le_exp.mpr
    have hw : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2≠0) n
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  simpa [neg_sq] using And.intro hs hs

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem summable_many {w : ι → ℤ → ℝ} (hp : ∀ i n, 0 ≤ w i n)
    (hs : ∀ i, Summable (w i)) :
    Summable (fun x : Point ι => ∏ i, w i (x i)) := by
  apply summable_of_sum_le (c:=∏ i, ∑' a, w i a) (fun _ => prod_nonneg (fun i _ => hp i _))
  intro u
  let s := fun i : ι => u.image (fun x => x i)
  have hu : u ⊆ Fintype.piFinset s :=
    fun x hx => Fintype.mem_piFinset.mpr (fun i => mem_image_of_mem _ hx)
  apply le_trans (sum_le_sum_of_subset_of_nonneg hu (fun x _ _ => prod_nonneg (fun i _ => hp i _)))
  rw [←prod_univ_sum s w]
  exact prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => hp i _)
    (fun i _ => (hs i).sum_le_tsum _ (fun j _ => hp i j))

def norm (h : ι → ℝ) (x : Point ι) := ∑ i, h i*(x i:ℝ)^2

theorem summable_norm {h : ι → ℝ} (hh : ∀ i, 0 < h i) {c : ℝ} (hc : 0 < c) :
    Summable (fun x : Point ι => exp (-c*norm h x)) := by
  have ht := summable_many (w:=fun i k => exp (-(c*h i)*(k:ℝ)^2))
    (fun _ _ => (exp_pos _).le) (fun i => scalar (mul_pos hc (hh i)))
  apply ht.congr
  intro x
  simp only [norm,mul_sum,Real.exp_sum,neg_mul,mul_assoc]

#print axioms scalar
#print axioms summable_norm
end
end E68.Sieve
