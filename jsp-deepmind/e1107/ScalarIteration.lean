import ScalarCover
/-! AV：非单位步长使基底的不同余类两两注入；迭代枢轴的定量界。 -/
namespace Erdos1107.Scalar
open Finset
open scoped Pointwise
variable {R : Type*} [CommRing R] [DecidableEq R] {W V : Finset R} {K : ℕ}

def separated (V : Finset R) := ∀ x∈V, ∀ y∈V, x≠y → IsUnit (x-y)

lemma two_digits (hv : separated V) (hvW : V ⊆ W) {t : R}
    (ht : t ≠ 0) (hnu : ¬ IsUnit t) :
    V.card ^ 2 ≤ (W.image (t*·) + W).card := by
  rw [pow_two,←card_product]
  apply card_le_card_of_injOn (fun x : R×R => t*x.1 + x.2)
  · rintro ⟨x,y⟩ hx
    obtain ⟨hx',hy⟩ := mem_product.mp hx
    exact mem_add.mpr ⟨_,mem_image_of_mem (t*·) (hvW hx'),y,hvW hy,rfl⟩
  · rintro ⟨x,y⟩ hx ⟨u,v⟩ hu h
    obtain ⟨hx',hy⟩ := mem_product.mp hx
    obtain ⟨hu',hv'⟩ := mem_product.mp hu
    change t*x+y=t*u+v at h
    have e : t*(x-u)=v-y := by
      rw [mul_sub,sub_eq_sub_iff_add_eq_add]; exact h.trans (add_comm _ _)
    by_cases h0 : v=y
    · subst v
      rw [sub_self] at e
      by_cases h1 : x=u
      · exact Prod.ext h1 rfl
      exact False.elim (ht ((hv x hx' u hu' h1).mul_left_inj.mp (e.trans (zero_mul _).symm)))
    · have hvy := hv v hv' y hy h0
      rw [←e] at hvy
      exact False.elim (hnu (IsUnit.mul_iff.mp hvy).1)

lemma step_cost {T : Finset R} (hw : W.Nonempty) (hk : 0 < K)
    (h : (W+W).card ≤ K * W.card) (ht : ∀ t∈T, good W K t) (n : ℕ) :
    (W+W).card ≤ K^(8^n)*W.card ∧ ∀ t∈grow^[n] T, good W (K^(8^n)) t := by
  induction n with
  | zero => simpa using And.intro h ht
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ, pow_mul]
    refine ⟨ih.1.trans (Nat.mul_le_mul_right _ ?_),grow_good hw (by positivity) ih.1 ih.2⟩
    simpa only [pow_one] using Nat.pow_le_pow_right
       (show 0<K^(8^n) by positivity) (show 1≤8 by decide)

variable {q : ℕ} [NeZero q]

theorem bounded {T W V : Finset (ZMod q)} (hw : W.Nonempty)
    (hv : separated V) (hvW : V ⊆ W)
    (hproper : ∃ z : ZMod q, z ≠ 0 ∧ ¬ IsUnit z)
    (hk : 0<K) (h : (W+W).card ≤ K * W.card)
    (ht : ∀ t∈T, good W K t) (n : ℕ)
    (hsmall : K^(8^(4*n+1))*W.card < V.card^2) :
    T.card ^ (2^n) ≤ q := by
  induction n generalizing K T with
  | zero => simpa only [pow_zero,pow_one,ZMod.card] using (card_le_univ T)
  | succ n ih =>
    have hsep : separated T := by
      intro x hx y hy ne
      by_contra hn
      have h0 := two_digits hv hvW (sub_ne_zero.mpr ne) hn
      have h1 := ((step_cost hw hk h ht 1).2 (x-y) (sub hx hy))
      apply (Nat.not_le_of_lt hsmall)
      refine (h0.trans h1).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk ?_))
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hh := step_cost hw hk h ht 4
    have h' : (K^(8^4))^(8^(4*n+1))*W.card < V.card^2 := by
      rw [←pow_mul,←pow_add, show 4 + (4*n+1) = 4*(n+1)+1 by omega]
      exact hsmall
    have hfour : grow^[4] T = four T := rfl
    rw [hfour] at hh
    have e := ih (K:=K^(8^4)) (T:=four T) (by positivity) hh.1 hh.2 h'
    rw [pow_succ',pow_mul]
    exact (Nat.pow_le_pow_left (square hproper hsep) _).trans e

#print axioms two_digits
#print axioms step_cost
#print axioms bounded
end Erdos1107.Scalar
