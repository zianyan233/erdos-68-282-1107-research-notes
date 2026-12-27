import ScalarIteration
/-! AV：模 p^r 的热门乘子数；明确参数，不引用外部组合定理。 -/
namespace Erdos1107.Scalar
open Finset
open scoped Pointwise
variable {R : Type*} [CommRing R] [DecidableEq R] {W : Finset R} {K : ℕ}

lemma image_double {s : R} :
    (W.image (s*·)+W.image (s*·)).card ≤ (W+W).card := by
  apply le_trans _ (card_image_le (s:=W+W) (f:=(s*·)))
  apply card_le_card
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨_,mem_add.mpr ⟨u,hu,v,hv,rfl⟩,mul_add s u v⟩

lemma popular_good (hw : W.Nonempty) (h : (W+W).card ≤ K * W.card) {t : R}
    (ho : W.card ≤ K*(W ∩ W.image (t*·)).card) :
    good W (K^3) t := by
  let U := W.image (t*·)
  let B := W ∩ U
  have h1 : (U+B).card ≤ K*W.card := by
    apply le_trans _ ((image_double (s:=t)).trans h)
    exact card_le_card (add_subset_add (Subset.refl _) inter_subset_right)
  have h2 : (B+W).card ≤ K*W.card := by
    apply le_trans _ h
    exact card_le_card (add_subset_add inter_subset_left (Subset.refl _))
  unfold good
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hw)
  calc
    (U+W).card*W.card ≤ (U+W).card*(K*B.card) := Nat.mul_le_mul_left _ ho
    _ = K*((U+W).card*B.card) := by ring
    _ ≤ K*((K*W.card)*(K*W.card)) := Nat.mul_le_mul_left _
      ((ruzsa_triangle_inequality_add_add_add U B W).trans (Nat.mul_le_mul h1 h2))
    _ = K^3*W.card*W.card := by ring

lemma nonunit {p r : ℕ} (hp : p.Prime) (hr : 2≤r) :
    ∃ z : ZMod (p^r), z ≠ 0 ∧ ¬ IsUnit z := by
  have hp' : 0<r := by omega
  refine ⟨(p:ZMod (p^r)),?_,ZMod.prime_natCast_not_isUnit_pow hp hp'⟩
  rw [Ne,ZMod.natCast_eq_zero_iff]
  intro he
  have hl := Nat.pow_lt_pow_right hp.one_lt (show 1<r from hr)
  rw [pow_one] at hl
  exact (not_le.mpr hl) (Nat.le_of_dvd hp.pos he)

def popular [Fintype R] (W : Finset R) (K : ℕ) : Finset R :=
  univ.filter (fun s => W.card ≤ K*(W ∩ W.image (s*·)).card)

/-- 符合条件的所有标量同时计数，不要求先选一个标量生成集合。 -/
theorem few {p r : ℕ} [Fact p.Prime] (hr : 2≤r)
    {V W : Finset (ZMod (p^r))} (hw : W.Nonempty)
    (hv : separated V) (hvW : V ⊆ W)
    (hk : 0<K) (h : (W+W).card ≤ K * W.card) (n : ℕ)
    (hsmall : (K^3)^(8^(4*n+1))*W.card < V.card^2) :
    (popular W K).card ^ (2^n) ≤ p^r := by
  have hK : K≤K^3 := by simpa using Nat.pow_le_pow_right hk (show 1≤3 by decide)
  apply bounded hw hv hvW (nonunit Fact.out hr) (by positivity)
    (h.trans (Nat.mul_le_mul_right _ hK)) _ n hsmall
  intro t ht
  exact popular_good hw h (mem_filter.mp ht).2

#print axioms image_double
#print axioms popular_good
#print axioms nonunit
#print axioms few
end Erdos1107.Scalar
