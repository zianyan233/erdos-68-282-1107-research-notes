import PivotMissing

/-! AJ：像集与碰撞矩。 -/
namespace Erdos1107.Pivot
open Finset
variable {ι R : Type*} [DecidableEq R]

def energy (s : Finset ι) (f : ι → R) : ℕ :=
  ∑ x ∈ s, ∑ y ∈ s, if f y=f x then 1 else 0

lemma energy_mono {s t : Finset ι} (h : s⊆t) (f : ι → R) : energy s f ≤ energy t f := by
  unfold energy
  apply le_trans _ (Finset.sum_le_sum_of_subset h)
  apply Finset.sum_le_sum
  exact fun _ _ => Finset.sum_le_sum_of_subset h

lemma energy_eq {s : Finset ι} {f : ι → R} {t : Finset R}
    (h : ∀ i ∈ s, f i ∈ t) :
    energy s f = ∑ y∈t, ((s.filter fun i => f i=y).card)^2 := by
  let c := fun y => (s.filter fun i => f i=y).card
  have e (x : ι) : (∑ y ∈ s, if f y=f x then (1:ℕ) else 0) = c (f x) := by
    rw [sum_boole]; rfl
  unfold energy
  simp_rw [e]
  rw [← Finset.sum_fiberwise_of_maps_to h (fun x => c (f x))]
  refine sum_congr rfl fun y _ => ?_
  calc
    _ = ∑ _x∈s.filter (fun i => f i=y), c y := by
      refine sum_congr rfl fun x hx => ?_
      rw [(mem_filter.mp hx).2]
    _ = _ := by rw [sum_const,smul_eq_mul,pow_two]

theorem size_energy {s : Finset ι} {f : ι → R} {t : Finset R}
    (h : ∀ i ∈ s, f i ∈ t) :
    s.card^2 ≤ t.card * energy s f := by
  let c := fun y => (s.filter fun i => f i=y).card
  have eq : s.card = ∑ y∈t, c y :=
    Finset.card_eq_sum_card_fiberwise (f:=f) (show Set.MapsTo f (↑s) (↑t) from h)
  rw [eq, energy_eq h]
  simpa only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] using
    (sum_mul_sq_le_sq_mul_sq t (fun _ => (1:ℕ)) c)

variable {q : ℕ}

theorem scaled_image {S B W : Finset (ZMod q)} {t d : ZMod q}
    (hd : IsUnit d) (hm : ∀ s∈S, ∀ y∈B, d*s+d*t*y∈W) :
    (S.card * B.card)^2 ≤ W.card * energy (S ×ˢ B) (fun z=>z.1+t*z.2) := by
  let f := fun z : ZMod q × ZMod q => z.1+t*z.2
  have hr : ∀ z∈ S ×ˢ B, d*f z ∈ W := by
    rintro ⟨x,y⟩ h
    change d*(x+t*y)∈W
    rw [mul_add,←mul_assoc]
    exact hm x (mem_product.mp h).1 y (mem_product.mp h).2
  rw [←card_product]
  have hh := size_energy (f:=fun z => d*f z) hr
  simp only [energy,hd.mul_right_inj] at hh
  exact hh

#print axioms energy_mono
#print axioms energy_eq
#print axioms size_energy
#print axioms scaled_image
end Erdos1107.Pivot
