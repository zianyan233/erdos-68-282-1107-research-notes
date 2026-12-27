import HashPair

/-! AL：素数模下，不良种子外仍有满张成超平面的充分条件。 -/
noncomputable section
namespace Erdos1107.Frame
open Finset
variable {F I Z J : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]
    [Fintype Z] [Fintype J]

def error (x : Z → I → F) (v : Z → J → ℝ) (s : (I → F) × F) :=
   size (form v (fun z => ctr (affine s (x z))))

omit [DecidableEq I] in
lemma error_pos (x : Z → I → F) (v : Z → J → ℝ) (s : (I → F) × F) :
    0 ≤ error x v s := by
  unfold error size sq
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))

theorem hash_variance {x : Z → I → F} (hx : Function.Injective x) (v : Z → J → ℝ) :
    ∑ s, error x v s = (Fintype.card ((I → F) × F) : ℝ) *
         (Fintype.card F - (1:ℝ)) * ∑ z, (sq (v z))^2 := by
  classical
  unfold error
  rw [variance, mul_sum]
  apply sum_congr rfl
  intro z _
  rw [sum_eq_single_of_mem z (mem_univ z)]
  · simp only [← pow_two, square_hash]
    simp [sq,inner,pow_two]
  · intro y _ hy
    rw [pair_hash (hx.ne (Ne.symm hy)),zero_mul]

theorem sample {x : Z → I → F} (hx : Function.Injective x)
    {v : Z → J → ℝ} (hv : tight v) (good : Finset ((I → F) × F))
    (cover : (Fintype.card ((I → F) × F) : ℝ) * (Fintype.card F - (1:ℝ)) *
         (∑ z, (sq (v z))^2) < good.card) :
    ∃ s ∈ good, ∀ u : J → ℝ, (∀ z, affine s (x z) = 0 → inner (v z) u=0) → u=0 := by
  have hlt : ∑ s∈good, error x v s < ∑ _s∈good, (1:ℝ) := by
    have le : ∑ s∈good, error x v s ≤ ∑ s, error x v s :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun s _ _ => error_pos x v s)
    refine lt_of_le_of_lt le ?_
    simpa only [hash_variance hx, sum_const,nsmul_eq_mul,mul_one] using
      (show ∑ s, error x v s < good.card by rwa [hash_variance hx])
  obtain ⟨s,hs,her⟩ := exists_lt_of_sum_lt hlt
  refine ⟨s,hs,fun u hu => ?_⟩
  refine no_kernel hv (w:=fun z => if affine s (x z)=0 then (Fintype.card F:ℝ) else 0)
        her u (fun z hz => hu z ?_)
  by_contra hn
  simp [hn] at hz

#print axioms hash_variance
#print axioms sample
end Erdos1107.Frame
