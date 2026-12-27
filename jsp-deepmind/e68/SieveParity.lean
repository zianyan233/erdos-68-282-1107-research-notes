import SieveCell
namespace E68.Sieve
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1400000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def frame (g h : Point ι → ℝ) (s : Finset (Point ι)) :=
  ∑ p ∈ matched s, g p.1 * h p.2

theorem cs (g h : Point ι → ℝ) (s : Finset (Point ι)) :
    frame g h s ^ 2 ≤ frame g g s * frame h h s := by
  simp only [frame,sum_square]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq univ
    (fun z => ∑ a ∈ s with strip a=z, g a)
    (fun z => ∑ b ∈ s with strip b=z, h b)

omit [DecidableEq ι] in
theorem embed (g h : Point ι → ℝ) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (s : Finset (Point ι)) :
    ∃ u, ∑ p ∈ s ×ˢ s, g (turn p).1 * h (turn p).2 ≤ frame g h u := by
  let v := (s ×ˢ s).image turn
  let u := v.image Prod.fst ∪ v.image Prod.snd
  have hv : v ⊆ matched u := by
    intro p hp
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_union_left _ (mem_image_of_mem _ hp),
      mem_union_right _ (mem_image_of_mem _ hp)⟩,?_⟩
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact turn_ok _
  have hs := sum_le_sum_of_subset_of_nonneg hv (f:=fun p => g p.1*h p.2)
    (fun p _ _ => mul_nonneg (hg _) (hh _))
  rw [show v = (s ×ˢ s).image turn from rfl,sum_image inj.injOn] at hs
  exact ⟨u,hs⟩

omit [DecidableEq ι] in
theorem diagonal_sum {g f h : Point ι → ℝ} (hf : 0 ≤ f) (hh : 0 ≤ h)
    (sf : Summable f) (sh : Summable h)
    (he : ∀ a b, f a*h b = g (a+b)*g (a-b))
    (s : Finset (Point ι)) :
    frame g g s ≤ (∑' a, f a) * (∑' b, h b) := by
  let v := (matched s).image back
  have hi : Set.InjOn back (matched s : Set (Point ι × Point ι)) := by
    intro a ha b hb ht
    simpa only [turn_back (mem_filter.mp ha).2,turn_back (mem_filter.mp hb).2] using congrArg turn ht
  have hv : frame g g s = ∑ p ∈ v, f p.1*h p.2 := by
    rw [frame,show v = (matched s).image back from rfl,sum_image hi]
    apply sum_congr rfl
    intro p hp
    rw [he]
    change _ = g (turn (back p)).1*g (turn (back p)).2
    rw [turn_back (mem_filter.mp hp).2]
  rw [hv]
  let u := v.image Prod.fst
  let w := v.image Prod.snd
  have hsub : v ⊆ u ×ˢ w := fun p hp => mem_product.mpr
    ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => mul_nonneg (hf p.1) (hh p.2)))
  rw [sum_product]
  simp_rw [←mul_sum,←sum_mul]
  exact mul_le_mul (sf.sum_le_tsum _ (fun i _ => hf i)) (sh.sum_le_tsum _ (fun i _ => hh i))
    (sum_nonneg fun i _ => hh i) (tsum_nonneg hf)

theorem quadruple {f g : ℝ → Point ι → ℝ} (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    (hs : ∀ a, Summable (f a))
    (he : ∀ a b x y, f a x*f b y = g (a+b) (x+y)*g (a-b) (x-y)) (a : ℝ) :
    (∑' x, f a x)^4 ≤ (∑' x,f (2*a) x)*(∑' x,f 0 x)^3 := by
  apply le_of_tendsto ((hs a).hasSum.pow 4)
  filter_upwards with s
  obtain ⟨u,hu⟩ := embed _ _ (hg (2*a)) (hg 0) s
  have hv : (∑ x ∈ s, f a x)^2 ≤ frame (g (2*a)) (g 0) u := by
    rw [sq,sum_mul_sum]
    simpa only [sum_product,he,sub_self,←two_mul,turn] using hu
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul]
  apply le_trans (pow_le_pow_left₀ (sq_nonneg _) hv 2)
  apply le_trans (cs _ _ _)
  have h1 := diagonal_sum (g:=g (2*a)) (hf (2*a)) (hf 0) (hs _) (hs _)
    (by intro x y;simpa using he (2*a) 0 x y) u
  have h2 := diagonal_sum (g:=g 0) (hf 0) (hf 0) (hs _) (hs _)
    (by intro x y;simpa using he 0 0 x y) u
  apply le_trans (mul_le_mul h1 h2 (sum_nonneg fun p _ => mul_nonneg (hg 0 _) (hg 0 _))
    (mul_nonneg (tsum_nonneg (hf _)) (tsum_nonneg (hf _))))
  exact le_of_eq (by ring)

#print axioms diagonal_sum
#print axioms quadruple
end
end E68.Sieve
