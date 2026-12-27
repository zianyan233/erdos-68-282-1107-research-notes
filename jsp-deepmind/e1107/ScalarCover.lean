import UnitPivot
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-! AV：小倍增集允许的标量由有限步四则运算放大（无需做除法）。 -/
namespace Erdos1107.Scalar
open Finset
open scoped Pointwise
variable {R : Type*} [CommRing R] [DecidableEq R] {W : Finset R} {K : ℕ}

def good (W : Finset R) (K : ℕ) (t : R) : Prop :=
  (W.image (t*·) + W).card ≤ K * W.card

lemma cover (hw : W.Nonempty) {s : R} (h : good W K s) :
    ∃ A : Finset R, A.card ≤ K ∧ ∀ x ∈ W, ∃ a∈A, ∃ u∈W, ∃ v∈W, s*x=a+(u-v) := by
  unfold good at h
  obtain ⟨A,_,hc,hs⟩ := ruzsa_covering_add (K:=(K:ℝ)) (A:=W.image (s*·)) hw (by exact_mod_cast h)
  refine ⟨A,by exact_mod_cast hc,?_⟩
  intro x hx
  obtain ⟨a,ha,b,hb,e⟩ := mem_add.mp (hs (mem_image_of_mem (s*·) hx))
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hb
  exact ⟨a,ha,u,hu,v,hv,e.symm⟩

lemma norm5 (hw : W.Nonempty) (h : (W+W).card ≤ K * W.card) :
    ((W+W+W)-(W+W)).card ≤ K^5 * W.card := by
  have hp := (show (0:ℚ≥0) < W.card by exact_mod_cast card_pos.mpr hw)
  have hl : ((W+W).card : ℚ≥0) / W.card ≤ K := by
    rw [div_le_iff₀ hp]; exact_mod_cast h
  have hU := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hw W 3 2
  change (((3:ℕ) • W - (2:ℕ) • W).card : ℚ≥0) ≤
    ((W + W).card / (W.card:ℚ≥0)) ^ 5 * W.card at hU
  have he : (3:ℕ) • W = W+W+W := by rw [show 3=2+1 by rfl,add_smul,one_smul,two_smul]
  rw [he,two_smul] at hU
  have hh := hU.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hl 5) hp.le)
  exact_mod_cast hh

lemma cover_fin {s : R} {A : Finset R} (hw : W.Nonempty) (h : (W+W).card ≤ K * W.card)
    (hA : A.card ≤ K^3)
    (hs : ∀ x ∈ W, ∃ a∈A, ∃ u∈W, ∃ v∈W, ∃ w∈W, ∃ z∈W, s*x=a+(u-v)+(w-z)) :
    good W (K^8) s := by
  have hb : W.image (s*·) + W ⊆ A+((W+W+W)-(W+W)) := by
    intro y hy
    obtain ⟨b,hb,t,ht,rfl⟩ := mem_add.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    obtain ⟨a,ha,u,hu,v,hv,w,hw',z,hz,he⟩ := hs x hx
    exact mem_add.mpr ⟨a,ha,(u+w+t)-(v+z), mem_sub.mpr
      ⟨_,mem_add.mpr ⟨_,mem_add.mpr ⟨u,hu,w,hw',rfl⟩,t,ht,rfl⟩,
        _,mem_add.mpr ⟨v,hv,z,hz,rfl⟩,rfl⟩,by rw [he]; ring⟩
  unfold good
  apply (card_le_card hb).trans
  apply card_add_le.trans
  exact (Nat.mul_le_mul hA (norm5 hw h)).trans_eq (by ring)

lemma grow_good (hw : W.Nonempty) (hk : 0 < K) (h : (W+W).card ≤ K * W.card)
    {T : Finset R} (ht : ∀ t∈T, good W K t) :
    ∀ t∈grow T, good W (K^8) t := by
  have hl := (Nat.pow_le_pow_right hk (show 2≤3 by decide))
  have hs : K*K ≤ K^3 := by simpa only [pow_two] using hl
  intro t hmem
  simp only [grow,mem_union,mem_add,mem_sub,mem_mul] at hmem
  rcases hmem with ((h0|⟨s,h1,b,h2,rfl⟩)|⟨s,h1,b,h2,rfl⟩)|⟨s,h1,b,h2,rfl⟩
  · have hK : K ≤ K^8 := by simpa using Nat.pow_le_pow_right hk (show 1≤8 by decide)
    exact (ht t h0).trans (Nat.mul_le_mul_right _ hK)
  · obtain ⟨A,hA,ha⟩ := cover hw (ht _ h1)
    obtain ⟨B,hB,hb⟩ := cover hw (ht _ h2)
    apply cover_fin (A:=A+B) hw h (card_add_le.trans ((Nat.mul_le_mul hA hB).trans hs))
    intro x hx
    obtain ⟨a,ai,u,hu,v,hv,eu⟩ := ha x hx
    obtain ⟨b',bi,w,hw',z,hz,ew⟩ := hb x hx
    exact ⟨_,mem_add.mpr ⟨a,ai,b',bi,rfl⟩, u,hu,v,hv,w,hw',z,hz,by rw [add_mul,eu,ew]; ring⟩
  · obtain ⟨A,hA,ha⟩ := cover hw (ht _ h1)
    obtain ⟨B,hB,hb⟩ := cover hw (ht _ h2)
    apply cover_fin (A:=A-B) hw h (card_sub_le.trans ((Nat.mul_le_mul hA hB).trans hs))
    intro x hx
    obtain ⟨a,ai,u,hu,v,hv,eu⟩ := ha x hx
    obtain ⟨b',bi,w,hw',z,hz,ew⟩ := hb x hx
    exact ⟨_,mem_sub.mpr ⟨a,ai,b',bi,rfl⟩, u,hu,v,hv,z,hz,w,hw',by rw [sub_mul,eu,ew]; ring⟩
  · obtain ⟨A,hA,ha⟩ := cover hw (ht _ h1)
    obtain ⟨B,hB,hb⟩ := cover hw (ht _ h2)
    apply cover_fin (A:=B.image (s*·)+(A-A)) hw h
    · apply card_add_le.trans
      exact (Nat.mul_le_mul (card_image_le.trans hB) (card_sub_le.trans
         (Nat.mul_le_mul hA hA))).trans_eq (by ring)
    intro x hx
    obtain ⟨b',bi,u,hu,v,hv,ev⟩ := hb x hx
    obtain ⟨a,ai,w,hw',z,hz,ew⟩ := ha u hu
    obtain ⟨c,ci,y,hy,d,hd,ey⟩ := ha v hv
    exact ⟨_,mem_add.mpr ⟨_,mem_image_of_mem (s*·) bi,_,mem_sub.mpr ⟨a,ai,c,ci,rfl⟩,rfl⟩,
      w,hw',z,hz,d,hd,y,hy,by rw [mul_assoc,ev,mul_add,mul_sub,ew,ey]; ring⟩

#print axioms cover
#print axioms norm5
#print axioms grow_good
end Erdos1107.Scalar
